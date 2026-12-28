/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtract
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Hensel-Lifted Prime-Power Negacyclic CRT and SIMD Slot Batching

Extends `negacyclicCRTEquiv` (`CslibFrontier/Crypto/Computational/RLWE/CRT.lean`) and the
`2 × (2 ^ m / 2)` SIMD slot layout (`CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean`)
from prime plaintext moduli to prime-power plaintext moduli `ZMod (p ^ k)` (`p` odd prime,
`2 * 2 ^ m ∣ p - 1`), together with explicit coefficient/slot linear maps and BFV/BGV homomorphic
slotwise compatibility (background: [GentryHaleviSmart2012], [SmartVercauteren2014],
[ChenHan2018]):

1. **General commutative-ring negacyclic CRT (`negacyclicInvEvalRing`, `negacyclicCRTEquivRing`):**
   for any `[CommRing R]`, `ζ : R` with `ζ ^ (2 ^ m) = -1`, and explicit inverse `dInv : R` with
   `(2 ^ m : R) * dInv = 1`, constructs a computable ring isomorphism
   `Negacyclic R (2 ^ m) ≃+* (Fin (2 ^ m) → R)` using `Cslib.dft (ζ ^ 2)` over a `Vector`-backed
   input buffer, hoisted `ζInv = -ζ ^ (2 ^ m - 1)` and `ζSq = ζ ^ 2`, and `materializePoly` on the
   output (no field, finiteness, or classical choice assumptions), commuting with ring homomorphisms
   and odd Galois automorphisms.
2. **Closed-form Hensel / Teichmüller root lift (`henselLiftRoot`, `twoPowInvMod`,
   `exists_primePower_negacyclic_root`):** defines
   `henselLiftRoot p k ζ₀ := (ζ₀.val : ZMod (p ^ k)) ^ (p ^ (k - 1))` and proves
   `(henselLiftRoot p k ζ₀) ^ (2 ^ m) = -1` for any odd `p` and `k : ℕ`, reduction to `ζ₀` modulo
   `p` for any prime `p` (no `Odd p` required) and `1 ≤ k`, and projective tower compatibility from
   `p ^ k₂` to `p ^ k₁` for any prime `p`, `k₁ ≤ k₂`, and all `ζ₀ : ZMod p` (including `ζ₀ = 0`).
3. **Prime-power CRT, `2 × (2 ^ m / 2)` SIMD batching, and slotwise Hensel digit lifting
   (`primePowerCRTEquiv`, `primePowerBatchEquiv`, `primePowerBatchEquiv_aeval`,
   `primePowerBatchEquiv_aeval_lift`):** reuses `SlotBatching.slotIndex`,
   `SlotBatching.slotIndexEquiv`, `SlotBatching.rotCol`, `SlotBatching.slotPerm_five_pow`, and
   `SlotBatching.slotPerm_swap`; proves tower compatibility across `k₁ ≤ k₂`, agreement at `k = 1`
   with `negacyclicCRTEquiv` and `SlotBatching.batchEquiv`, Galois column rotation and row swap,
   and slotwise evaluation of integer polynomials (including congruence-preserving lift polynomials
   such as `BFV.digitLiftPoly`).
4. **Explicit `negacyclicEvalMat` / `negacyclicInvEvalMat`, `SlotToCoeff` / `CoeffToSlot` maps,
   and BFV/BGV slotwise ops (`primePowerSlotToCoeff`, `primePowerCoeffToSlot`):** matches the
   CKKS convention (`CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean`): `primePowerSlotToCoeff` maps a
   polynomial whose slots hold `c` to one whose coefficients are `c` (one materialized forward NTT),
   and `primePowerCoeffToSlot` maps a polynomial whose coefficients are `c` to one whose slots hold
   `c` (one materialized inverse NTT), plus BFV and BGV slotwise multiplication, column rotation,
   and row swap over `ZMod (p ^ k)`.

## Scope

* All definitions in this module are computable (`0` `noncomputable` definitions) and all results
  are deterministic algebraic and worst-case `ℓ_∞` noise-bound theorems. No probabilistic noise
  model, security reduction, packed bootstrapping pipeline, or asymptotic runtime claim is proved.
* Prime-power splitting assumes `p` is an odd prime with `ζ₀ ^ (2 ^ m) = -1` in `ZMod p` (existing
  whenever `2 * 2 ^ m ∣ p - 1`). Partial splitting into degree-`> 1` factors and `p = 2` are out
  of scope. The `2 × (2 ^ m / 2)` layout requires `1 ≤ m` so two rows exist; at `m = 0`,
  `primePowerCRTEquiv` applies directly.
* `primePowerCRTEquiv` and `primePowerBatchEquiv` hold for all `k : ℕ` (at `k = 0`, `ZMod 1` is a
  subsingleton). The `1 ≤ k` hypothesis appears only on `henselLiftRoot_castHom_prime` and
  `exists_primePower_negacyclic_root`, where `p ∣ p ^ k` types `ZMod.castHom`. In Section 5,
  `[NeZero q]` and `[Fact p.Prime]` are omitted and derived from `hdec` and `Odd p` respectively.
* `primePowerBatchEquiv_aeval_lift` states the pointwise algebraic slotwise congruence for any
  integer polynomial `f` satisfying `f.eval v ≡ y [ZMOD p ^ (e + r)]` (covering both
  `BFV.digitLiftPoly` in `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean` and
  `Cslib.ForMathlib.Polynomial.chenHanLiftPoly` in
  `CslibFrontier/Foundations/Data/Polynomial/ChenHan.lean`). Concrete witnesses check
  `m = 2, p = 17, k = 2` (`p ^ k = 289`, concrete slot value, tower reduction from `p ^ 3 = 4913`
  and to `p = 17`, `SlotToCoeff`/`CoeffToSlot` round-trip, matrix inverse, and
  `BFV.digitLiftPoly 17 2` slotwise lift), minimal boundaries `m = 1, p = 5, k = 2` (`p ^ k = 25`,
  `k = 1` agreement, `k = 0`, `ζ₀ = 0`), and active BFV/BGV `automorphKeySwitch` rotations over
  `ZMod (17 ^ 2) = ZMod 289` at `q = 2 ^ 24`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.negacyclicInvEvalRing`: explicit materialized twisted inverse NTT over any
  commutative ring given `ζ` and `dInv`.
* `Cslib.Crypto.RLWE.negacyclicCRTEquivRing`: computable ring isomorphism
  `Negacyclic R (2 ^ m) ≃+* (Fin (2 ^ m) → R)`.
* `Cslib.Crypto.RLWE.henselLiftRoot`: closed-form Teichmüller / Hensel root lift
  `(ζ₀.val : ZMod (p ^ k)) ^ (p ^ (k - 1))`.
* `Cslib.Crypto.RLWE.twoPowInvMod`: computable inverse `(2 ^ m : ZMod (p ^ k))⁻¹`.
* `Cslib.Crypto.RLWE.primePowerCRTEquiv`: computable ring isomorphism
  `Negacyclic (ZMod (p ^ k)) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod (p ^ k))`.
* `Cslib.Crypto.RLWE.primePowerBatchEquiv`: computable `2 × (2 ^ m / 2)` SIMD slot isomorphism over
  `ZMod (p ^ k)`.
* `Cslib.Crypto.RLWE.primePowerDiagPoly`: pre-rotated BSGS diagonal over `ZMod (p ^ k)` via
  `primePowerBatchEquiv`.
* `Cslib.Crypto.RLWE.negacyclicEvalMat`, `Cslib.Crypto.RLWE.negacyclicInvEvalMat`: explicit
  mutual-inverse Vandermonde evaluation and inverse-evaluation matrices over any commutative ring.
* `Cslib.Crypto.RLWE.primePowerSlotToCoeff`, `Cslib.Crypto.RLWE.primePowerCoeffToSlot`:
  computable single-NTT `SlotToCoeff` and `CoeffToSlot` maps over `ZMod (p ^ k)`.

## Main results

* `Cslib.Crypto.RLWE.negacyclicInvEvalRing_negacyclicEval`,
  `Cslib.Crypto.RLWE.negacyclicEval_negacyclicInvEvalRing`: two-sided inverse identities for
  `negacyclicInvEvalRing` and `negacyclicEval`.
* `Cslib.Crypto.RLWE.negacyclicCRTEquivRing_mapPoly`,
  `Cslib.Crypto.RLWE.negacyclicCRTEquivRing_galoisAutomorph`: ring-homomorphism naturality and
  Galois slot permutation for `negacyclicCRTEquivRing`.
* `Cslib.Crypto.RLWE.henselLiftRoot_pow_eq_neg_one`,
  `Cslib.Crypto.RLWE.henselLiftRoot_castHom_prime`,
  `Cslib.Crypto.RLWE.henselLiftRoot_castHom`,
  `Cslib.Crypto.RLWE.exists_primePower_negacyclic_root`,
  `Cslib.Crypto.RLWE.two_pow_mul_twoPowInvMod`: Hensel lift root equation, prime reduction,
  projective tower compatibility, existence, and `2 ^ m` invertibility.
* `Cslib.Crypto.RLWE.primePowerCRTEquiv_mapPoly_castHom`,
  `Cslib.Crypto.RLWE.primePowerCRTEquiv_one_eq`,
  `Cslib.Crypto.RLWE.primePowerBatchEquiv_mapPoly_castHom`,
  `Cslib.Crypto.RLWE.primePowerBatchEquiv_one_eq`: tower compatibility and agreement at `k = 1`
  with `negacyclicCRTEquiv` and `SlotBatching.batchEquiv`.
* `Cslib.Crypto.RLWE.primePowerBatchEquiv_galois_five_pow`,
  `Cslib.Crypto.RLWE.primePowerBatchEquiv_galois_swap`,
  `Cslib.Crypto.RLWE.primePowerBatchEquiv_aeval`,
  `Cslib.Crypto.RLWE.primePowerBatchEquiv_aeval_lift`: Galois slot actions, slotwise integer
  polynomial evaluation, and Hensel digit lifting.
* `Cslib.Crypto.RLWE.mul_p_eq_of_castHom_eq`: congruence modulo `p ^ k` lifts to equality after
  multiplying by `p` modulo `p ^ (k + 1)`.
* `Cslib.Crypto.RLWE.negacyclicEvalMat_mulVec`,
  `Cslib.Crypto.RLWE.negacyclicInvEvalMat_mulVec`,
  `Cslib.Crypto.RLWE.negacyclicInvEvalMat_mul_evalMat`,
  `Cslib.Crypto.RLWE.negacyclicEvalMat_mul_invEvalMat`,
  `Cslib.Crypto.RLWE.primePowerCoeffToSlot_primePowerSlotToCoeff`,
  `Cslib.Crypto.RLWE.primePowerSlotToCoeff_primePowerCoeffToSlot`,
  `Cslib.Crypto.RLWE.primePowerCRTEquiv_slotToCoeff`,
  `Cslib.Crypto.RLWE.primePowerCRTEquiv_coeffToSlot`: matrix actions, mutual inverses, and CRT
  identities for `SlotToCoeff` and `CoeffToSlot`.
* `Cslib.Crypto.RLWE.bfv_primePowerBatchEquiv_decrypt_mul`,
  `Cslib.Crypto.RLWE.bfv_primePowerBatchEquiv_decrypt_automorphKeySwitch_five_pow`,
  `Cslib.Crypto.RLWE.bfv_primePowerBatchEquiv_decrypt_automorphKeySwitch_swap`,
  `Cslib.Crypto.RLWE.bgv_primePowerBatchEquiv_decrypt_mul`,
  `Cslib.Crypto.RLWE.bgv_primePowerBatchEquiv_decrypt_automorphKeySwitch_five_pow`,
  `Cslib.Crypto.RLWE.bgv_primePowerBatchEquiv_decrypt_automorphKeySwitch_swap`:
  BFV and BGV homomorphic slotwise multiplication, rotation, and swap over `ZMod (p ^ k)`.

## References

Background references only.

* [Hao Chen and Kyoohyung Han, *Homomorphic Lower Digits Removal and Improved FHE Bootstrapping*,
  Advances in Cryptology – EUROCRYPT 2018, LNCS 10820, pp. 315–337, Springer, 2018][ChenHan2018].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*, Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, pp. 465–482, Springer,
  2012][GentryHaleviSmart2012].
* [Nigel P. Smart and Frederik Vercauteren, *Fully Homomorphic SIMD Operations*, Designs, Codes
  and Cryptography 71(1), pp. 57–81, 2014][SmartVercauteren2014].
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto.RLWE.SlotBatching

/-! ### 1. General Commutative-Ring Negacyclic CRT -/

/-- Explicit materialized twisted inverse NTT over any commutative ring `R` given `ζ : R` and an
inverse `dInv` of `(2 ^ m : R)`, hoisting `-ζ ^ (2 ^ m - 1)` and `ζ ^ 2` and buffering `y`. -/
@[expose] def negacyclicInvEvalRing {R : Type*} [CommRing R] {m : ℕ} (ζ dInv : R)
    (y : Fin (2 ^ m) → R) : Negacyclic R (2 ^ m) :=
  let ζInv := -ζ ^ (2 ^ m - 1)
  let ζSq := ζ ^ 2
  let yv := (Vector.ofFn y).get
  materializePoly (Negacyclic.ofCoeffs fun i => dInv * ζInv ^ i.val * Cslib.dft ζSq yv (-i))

private theorem neg_pow_sub_one_mul_eq_one {R : Type*} [CommRing R] {m : ℕ} {ζ : R}
    (hζ : ζ ^ (2 ^ m) = -1) : (-ζ ^ (2 ^ m - 1)) * ζ = 1 := by
  rw [neg_mul, ← pow_succ, Nat.sub_add_cancel (Nat.two_pow_pos m), hζ, neg_neg]

private theorem coeffs_negacyclicInvEvalRing {R : Type*} [CommRing R] {m : ℕ} (ζ dInv : R)
    (y : Fin (2 ^ m) → R) (i : Fin (2 ^ m)) :
    (negacyclicInvEvalRing ζ dInv y).coeffs i =
      dInv * (-ζ ^ (2 ^ m - 1)) ^ i.val * Cslib.dft (ζ ^ 2) y (-i) := by
  have hy : (Vector.ofFn y).get = y := funext fun j => Vector.getElem_ofFn j.isLt
  simp only [negacyclicInvEvalRing, materializePoly_eq, hy, Negacyclic.coeffs_ofCoeffs]

/-- Left inverse identity for `negacyclicInvEvalRing` and `negacyclicEval` over any commutative
ring. -/
theorem negacyclicInvEvalRing_negacyclicEval {R : Type*} [CommRing R] {m : ℕ}
    {ζ dInv : R} (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1)
    (a : Negacyclic R (2 ^ m)) :
    negacyclicInvEvalRing ζ dInv (negacyclicEval ζ hζ a) = a := by
  have hprinc := isPrincipalRoot_sq_two_pow hζ
  have hinv := neg_pow_sub_one_mul_eq_one hζ
  have hmul : dInv * (2 ^ m : R) = 1 := by rw [mul_comm, hd]
  ext i
  simp only [coeffs_negacyclicInvEvalRing, negacyclicEval_eq_dft, Cslib.dft_dft_neg hprinc,
    Nat.cast_pow, Nat.cast_ofNat]
  calc dInv * (-ζ ^ (2 ^ m - 1)) ^ i.val * ((2 : R) ^ m * (a.coeffs i * ζ ^ i.val))
      = (dInv * (2 : R) ^ m) * ((-ζ ^ (2 ^ m - 1)) * ζ) ^ i.val * a.coeffs i := by
          rw [mul_pow]
          ring
    _ = a.coeffs i := by rw [hmul, hinv, one_pow, one_mul, one_mul]

/-- Right inverse identity for `negacyclicEval` and `negacyclicInvEvalRing` over any commutative
ring. -/
theorem negacyclicEval_negacyclicInvEvalRing {R : Type*} [CommRing R] {m : ℕ}
    {ζ dInv : R} (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1)
    (y : Fin (2 ^ m) → R) :
    negacyclicEval ζ hζ (negacyclicInvEvalRing ζ dInv y) = y := by
  have hprinc := isPrincipalRoot_sq_two_pow hζ
  have hinv := neg_pow_sub_one_mul_eq_one hζ
  have hmul : dInv * (2 ^ m : R) = 1 := by rw [mul_comm, hd]
  ext j
  rw [negacyclicEval_eq_dft]
  have hvec : (fun i : Fin (2 ^ m) =>
      (negacyclicInvEvalRing ζ dInv y).coeffs i * ζ ^ i.val) =
      fun i => dInv * Cslib.dft (ζ ^ 2) y (-i) := funext fun i => by
    rw [coeffs_negacyclicInvEvalRing]
    calc dInv * (-ζ ^ (2 ^ m - 1)) ^ i.val * Cslib.dft (ζ ^ 2) y (-i) * ζ ^ i.val
        = dInv * ((-ζ ^ (2 ^ m - 1)) * ζ) ^ i.val * Cslib.dft (ζ ^ 2) y (-i) := by
            rw [mul_pow]
            ring
      _ = dInv * Cslib.dft (ζ ^ 2) y (-i) := by rw [hinv, one_pow, mul_one]
  rw [hvec]
  calc Cslib.dft (ζ ^ 2) (fun i => dInv * Cslib.dft (ζ ^ 2) y (-i)) j
      = dInv * Cslib.dft (ζ ^ 2) (fun i => Cslib.dft (ζ ^ 2) y (-i)) j := by
          rw [Cslib.dft, Cslib.dft, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = dInv * ((2 ^ m : R) * y j) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using
            congrArg (dInv * ·) (Cslib.dft_dft_comp_neg hprinc y j)
    _ = y j := by rw [← mul_assoc, hmul, one_mul]

/-- Computable negacyclic CRT ring isomorphism `Negacyclic R (2 ^ m) ≃+* (Fin (2 ^ m) → R)` over
any commutative ring `R` given `ζ ^ (2 ^ m) = -1` and `(2 ^ m : R) * dInv = 1`. -/
def negacyclicCRTEquivRing {R : Type*} [CommRing R] {m : ℕ} (ζ dInv : R)
    (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1) :
    Negacyclic R (2 ^ m) ≃+* (Fin (2 ^ m) → R) where
  toFun := negacyclicEval ζ hζ
  invFun := negacyclicInvEvalRing ζ dInv
  left_inv := negacyclicInvEvalRing_negacyclicEval hζ hd
  right_inv := negacyclicEval_negacyclicInvEvalRing hζ hd
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] theorem negacyclicCRTEquivRing_apply {R : Type*} [CommRing R] {m : ℕ} (ζ dInv : R)
    (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1)
    (a : Negacyclic R (2 ^ m)) (j : Fin (2 ^ m)) :
    negacyclicCRTEquivRing ζ dInv hζ hd a j =
      ∑ i : Fin (2 ^ m), a.coeffs i * (ζ ^ (2 * j.val + 1)) ^ i.val := by
  unfold negacyclicCRTEquivRing
  rfl

@[simp] theorem negacyclicCRTEquivRing_symm_apply {R : Type*} [CommRing R] {m : ℕ} (ζ dInv : R)
    (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1) (y : Fin (2 ^ m) → R) :
    (negacyclicCRTEquivRing ζ dInv hζ hd).symm y = negacyclicInvEvalRing ζ dInv y := by
  unfold negacyclicCRTEquivRing
  rfl

/-- Naturality of `negacyclicCRTEquivRing` under any ring homomorphism `φ : R →+* S`. -/
theorem negacyclicCRTEquivRing_mapPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (ζ dInv : R) (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1)
    (a : Negacyclic R (2 ^ m)) (j : Fin (2 ^ m)) :
    negacyclicCRTEquivRing (φ ζ) (φ dInv)
        (by rw [← map_pow, hζ, map_neg, map_one])
        (by simpa only [map_mul, map_pow, map_ofNat, map_one] using congrArg φ hd)
        (mapPoly φ a) j =
      φ (negacyclicCRTEquivRing ζ dInv hζ hd a j) := by
  simp only [negacyclicCRTEquivRing_apply, coeffs_mapPoly, map_sum, map_mul, map_pow]

/-- Galois automorphisms permute the slots of `negacyclicCRTEquivRing` via `slotPerm`. -/
theorem negacyclicCRTEquivRing_galoisAutomorph {R : Type*} [CommRing R] {m : ℕ}
    (ζ dInv : R) (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1)
    (r : ℕ) (hr : Odd r) (a : Negacyclic R (2 ^ m)) (j : Fin (2 ^ m)) :
    negacyclicCRTEquivRing ζ dInv hζ hd (galoisAutomorph r hr a) j =
      negacyclicCRTEquivRing ζ dInv hζ hd a (slotPerm (2 ^ m) r j) :=
  galoisAutomorph_crt_permute ζ hζ r hr a j

/-! ### 2. Closed-Form Hensel / Teichmüller Root Lift over `ZMod (p ^ k)` -/

/-- Closed-form Teichmüller / Hensel root lift `(ζ₀.val : ZMod (p ^ k)) ^ (p ^ (k - 1))` from
`ZMod p` to `ZMod (p ^ k)`. -/
@[expose] def henselLiftRoot (p k : ℕ) (ζ₀ : ZMod p) : ZMod (p ^ k) :=
  (ζ₀.val : ZMod (p ^ k)) ^ (p ^ (k - 1))

/-- Computable inverse `(2 ^ m : ZMod (p ^ k))⁻¹` (exact when `p` is odd). -/
@[expose] def twoPowInvMod (m p k : ℕ) : ZMod (p ^ k) :=
  (2 ^ m : ZMod (p ^ k))⁻¹

/-- Invertibility of `(2 ^ m : ZMod (p ^ k))` for odd `p` (all `k : ℕ`). -/
theorem two_pow_mul_twoPowInvMod {m p k : ℕ} (hp : Odd p) :
    (2 ^ m : ZMod (p ^ k)) * twoPowInvMod m p k = 1 := by
  have hcop : Nat.Coprime (2 ^ m) (p ^ k) := (Nat.coprime_two_left.mpr hp).pow m k
  simpa only [twoPowInvMod, Nat.cast_pow, Nat.cast_ofNat] using
    ZMod.coe_mul_inv_eq_one (2 ^ m) hcop

private theorem hensel_neg_one_step {p j : ℕ} (hp : Odd p) (hj : 1 ≤ j) (c : ℤ) :
    ∃ c' : ℤ, (-1 + c * (p : ℤ) ^ j) ^ p = -1 + c' * (p : ℤ) ^ (j + 1) := by
  have hsum : (c * (p : ℤ) ^ j + (-1)) ^ p =
      -1 + ∑ i ∈ Finset.Ico 1 (p + 1),
        (c * (p : ℤ) ^ j) ^ i * (-1) ^ (p - i) * (p.choose i : ℤ) := by
    rw [add_pow, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos p))]
    have h0 : (c * (p : ℤ) ^ j) ^ 0 * (-1) ^ (p - 0) * (p.choose 0 : ℤ) = -1 := by
      simp [hp.neg_one_pow]
    rw [h0]
    congr 1
    have hs : (Finset.range (p + 1)).erase 0 = Finset.Ico 1 (p + 1) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    exact Finset.sum_congr hs fun _ _ => rfl
  have hdvd : (p : ℤ) ^ (j + 1) ∣ ∑ i ∈ Finset.Ico 1 (p + 1),
      (c * (p : ℤ) ^ j) ^ i * (-1) ^ (p - i) * (p.choose i : ℤ) := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    by_cases h1 : i = 1
    · subst h1
      rw [pow_one, Nat.choose_one_right, pow_succ]
      exact ⟨c * (-1) ^ (p - 1), by ring⟩
    · have hle : j + 1 ≤ j * i := by
        have h2 : 2 ≤ i := by omega
        have hmul : j * 2 ≤ j * i := Nat.mul_le_mul_left j h2
        omega
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
  obtain ⟨c', hc'⟩ := hdvd
  exact ⟨c', by rw [add_comm (-1 : ℤ), hsum, hc', mul_comm]⟩

private theorem henselLiftRoot_pow_int {m p k : ℕ} (hp : Odd p) (hk : 1 ≤ k)
    {ζ₀ : ZMod p} (hζ₀ : ζ₀ ^ (2 ^ m) = -1) :
    ∃ c : ℤ, ((ζ₀.val : ℤ) ^ (p ^ (k - 1))) ^ (2 ^ m) = -1 + c * (p : ℤ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
      have hmod : (((ζ₀.val : ℤ) ^ (2 ^ m) + 1 : ℤ) : ZMod p) = 0 := by
        have : NeZero p := ⟨hp.pos.ne'⟩
        push_cast
        rw [ZMod.natCast_zmod_val, hζ₀, neg_add_cancel]
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
      refine ⟨c, ?_⟩
      simp only [Nat.sub_self, pow_zero, pow_one]
      rw [mul_comm] at hc
      omega
  | succ k hk ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := hensel_neg_one_step hp hk c
      refine ⟨c', ?_⟩
      have hexp : ((ζ₀.val : ℤ) ^ (p ^ (k + 1 - 1))) ^ (2 ^ m) =
          (((ζ₀.val : ℤ) ^ (p ^ (k - 1))) ^ (2 ^ m)) ^ p := by
        rw [Nat.add_sub_cancel, show p ^ k = p ^ (k - 1) * p by
          rw [← pow_succ, Nat.sub_add_cancel hk], pow_mul, ← pow_mul, mul_comm p, pow_mul]
      rw [hexp, hc, hc']

/-- For any odd `p`, any `k : ℕ` (trivial in `ZMod 1` at `k = 0`), and `ζ₀ ^ (2 ^ m) = -1` in
`ZMod p`, `henselLiftRoot p k ζ₀` satisfies `ζ ^ (2 ^ m) = -1` in `ZMod (p ^ k)`. -/
theorem henselLiftRoot_pow_eq_neg_one {m p k : ℕ} (hp : Odd p)
    {ζ₀ : ZMod p} (hζ₀ : ζ₀ ^ (2 ^ m) = -1) :
    (henselLiftRoot p k ζ₀) ^ (2 ^ m) = -1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact @Subsingleton.elim (ZMod (p ^ 0)) (by rw [pow_zero]; infer_instance) _ _
  · obtain ⟨c, hc⟩ := henselLiftRoot_pow_int hp hk hζ₀
    have hcast := congrArg (Int.cast (R := ZMod (p ^ k))) hc
    simpa only [henselLiftRoot, Int.cast_pow, Int.cast_natCast, Int.cast_add, Int.cast_neg,
      Int.cast_one, Int.cast_mul, ← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero] using hcast

/-- Projective tower compatibility of `henselLiftRoot`: for any prime `p`, `k₁ ≤ k₂`, and every
`ζ₀ : ZMod p` (including `ζ₀ = 0`), reducing from `p ^ k₂` to `p ^ k₁` recovers
`henselLiftRoot p k₁ ζ₀`. -/
theorem henselLiftRoot_castHom {p k₁ k₂ : ℕ} [Fact p.Prime] (hle : k₁ ≤ k₂) (ζ₀ : ZMod p) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (henselLiftRoot p k₂ ζ₀) =
      henselLiftRoot p k₁ ζ₀ := by
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · exact @Subsingleton.elim (ZMod (p ^ 0)) (by rw [pow_zero]; infer_instance) _ _
  · have hp_prime : p.Prime := Fact.out
    by_cases h0 : ζ₀ = 0
    · subst h0
      have hne1 : p ^ (k₁ - 1) ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
      have hne2 : p ^ (k₂ - 1) ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
      simp [henselLiftRoot, zero_pow hne1, zero_pow hne2]
    · have hcop_p : Nat.Coprime ζ₀.val p :=
        (hp_prime.coprime_iff_not_dvd.mpr fun hdvd =>
          h0 (by rw [← ZMod.natCast_zmod_val ζ₀, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd])).symm
      have hcop_pk : Nat.Coprime ζ₀.val (p ^ k₁) := hcop_p.pow_right k₁
      have hstep : ∀ n : ℕ,
          (ζ₀.val : ZMod (p ^ k₁)) ^ (p ^ (k₁ - 1 + n)) =
            (ζ₀.val : ZMod (p ^ k₁)) ^ (p ^ (k₁ - 1)) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
            have htot : (ζ₀.val : ZMod (p ^ k₁)) ^ Nat.totient (p ^ k₁) = 1 := by
              simpa only [Nat.cast_pow, Nat.cast_one] using
                (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop_pk)
            have hdvd_tot : Nat.totient (p ^ k₁) ∣ p ^ (k₁ - 1 + n) * (p - 1) := by
              rw [Nat.totient_prime_pow hp_prime hk₁]
              exact Nat.mul_dvd_mul_right (pow_dvd_pow p (Nat.le_add_right _ _)) (p - 1)
            obtain ⟨q, hq⟩ := hdvd_tot
            have hexp : p ^ (k₁ - 1 + (n + 1)) = p ^ (k₁ - 1 + n) + p ^ (k₁ - 1 + n) * (p - 1) := by
              rw [Nat.add_succ, pow_succ]
              have hp1 : 1 ≤ p := hp_prime.one_le
              zify [hp1]
              ring
            rw [hexp, pow_add, hq, pow_mul, htot, one_pow, mul_one, ih]
      simp only [henselLiftRoot, map_pow, map_natCast]
      simpa only [show k₁ - 1 + (k₂ - k₁) = k₂ - 1 by omega] using hstep (k₂ - k₁)

/-- Reducing `henselLiftRoot p k ζ₀` modulo `p` recovers `ζ₀` for any prime `p`, `1 ≤ k`, and
every `ζ₀ : ZMod p` (no `Odd p` required). -/
theorem henselLiftRoot_castHom_prime {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (ζ₀ : ZMod p) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (henselLiftRoot p k ζ₀) = ζ₀ := by
  have h1 := henselLiftRoot_castHom hk ζ₀
  have hcast : ∀ x : ZMod (p ^ k),
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x =
        ZMod.castHom (pow_one p).symm.dvd (ZMod p)
          (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1)) x) := fun x => by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hcast, h1]
  simp [henselLiftRoot]

/-- Existence of a Hensel-lifted negacyclic root `ζ : ZMod (p ^ k)` satisfying `ζ ^ (2 ^ m) = -1`
and reducing to a primitive `2 * 2 ^ m`-th root in `ZMod p` whenever `1 ≤ k` and
`2 * 2 ^ m ∣ p - 1`. -/
theorem exists_primePower_negacyclic_root {m p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hdvd : 2 * 2 ^ m ∣ p - 1) :
    ∃ ζ : ZMod (p ^ k), ζ ^ (2 ^ m) = -1 ∧
      IsPrimitiveRoot (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) ζ) (2 * 2 ^ m) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := by
    refine hp_prime.odd_of_ne_two fun h2 => ?_
    subst h2
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hle := Nat.le_of_dvd (by decide : 0 < 2 - 1) hdvd
    omega
  obtain ⟨ζ₀, hprim, hζ₀⟩ := exists_negacyclic_root hdvd
  exact ⟨henselLiftRoot p k ζ₀, henselLiftRoot_pow_eq_neg_one hp_odd hζ₀, by
    rw [henselLiftRoot_castHom_prime hk ζ₀]
    exact hprim⟩

/-! ### 3. Prime-Power CRT, `2 × (2 ^ m / 2)` SIMD Batching, and Hensel Digit Lifting -/

/-- Computable prime-power negacyclic CRT ring isomorphism
`Negacyclic (ZMod (p ^ k)) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod (p ^ k))` (valid for all `k : ℕ`). -/
def primePowerCRTEquiv {m p k : ℕ} (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) :
    Negacyclic (ZMod (p ^ k)) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod (p ^ k)) :=
  negacyclicCRTEquivRing (henselLiftRoot p k ζ₀) (twoPowInvMod m p k)
    (henselLiftRoot_pow_eq_neg_one hp hζ₀) (two_pow_mul_twoPowInvMod hp)

@[simp] theorem primePowerCRTEquiv_apply {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) (j : Fin (2 ^ m)) :
    primePowerCRTEquiv hp ζ₀ hζ₀ a j =
      ∑ i : Fin (2 ^ m), a.coeffs i * ((henselLiftRoot p k ζ₀) ^ (2 * j.val + 1)) ^ i.val := by
  unfold primePowerCRTEquiv
  exact negacyclicCRTEquivRing_apply _ _ _ _ a j

@[simp] theorem primePowerCRTEquiv_symm_apply {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (y : Fin (2 ^ m) → ZMod (p ^ k)) :
    (primePowerCRTEquiv hp ζ₀ hζ₀).symm y =
      negacyclicInvEvalRing (henselLiftRoot p k ζ₀) (twoPowInvMod m p k) y := by
  unfold primePowerCRTEquiv
  exact negacyclicCRTEquivRing_symm_apply _ _ _ _ y

private theorem henselLiftRoot_castHom_of_pow_eq_neg_one {m p k₁ k₂ : ℕ} (hp : Odd p)
    (hle : k₁ ≤ k₂) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (henselLiftRoot p k₂ ζ₀) =
      henselLiftRoot p k₁ ζ₀ := by
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · exact @Subsingleton.elim (ZMod (p ^ 0)) (by rw [pow_zero]; infer_instance) _ _
  have hmod_factor : ∀ q ∈ p.primeFactorsList, q ≡ 1 [MOD 2 * 2 ^ m] := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hq_dvd : q ∣ p := Nat.dvd_of_mem_primeFactorsList hq
    have : Fact q.Prime := ⟨hq_prime⟩
    have hq_ne2 : q ≠ 2 := fun h2 => by
      subst h2
      obtain ⟨t, ht⟩ := hp
      have : 2 ∣ 2 * t + 1 := ht ▸ hq_dvd
      omega
    have hζq : (ZMod.castHom hq_dvd (ZMod q) ζ₀) ^ (2 ^ m) = -1 := by
      simpa only [map_pow, map_neg, map_one] using congrArg (ZMod.castHom hq_dvd (ZMod q)) hζ₀
    have hprim := negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one hq_ne2 hζq
    have hne : ZMod.castHom hq_dvd (ZMod q) ζ₀ ≠ 0 := hprim.ne_zero (by positivity)
    have hdvd : 2 * 2 ^ m ∣ q - 1 :=
      hprim.dvd_of_pow_eq_one (q - 1) (ZMod.pow_card_sub_one_eq_one hne)
    exact ((Nat.modEq_iff_dvd' hq_prime.one_le).mpr hdvd).symm
  have hlist_prod : ∀ l : List ℕ, (∀ q ∈ l, q ≡ 1 [MOD 2 * 2 ^ m]) →
      l.prod ≡ 1 [MOD 2 * 2 ^ m] := fun l hl => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simpa only [List.prod_cons, one_mul] using
        (hl a List.mem_cons_self).mul (ih fun q hq => hl q (List.mem_cons_of_mem a hq))
  have hp_mod : p ≡ 1 [MOD 2 * 2 ^ m] := by
    rw [← Nat.prod_primeFactorsList hp.pos.ne']
    exact hlist_prod _ hmod_factor
  have hpow_mod : p ^ (k₂ - k₁) ≡ 1 [MOD 2 * 2 ^ m] := by
    simpa only [one_pow] using hp_mod.pow (k₂ - k₁)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp hpow_mod.symm
  have hexp : p ^ (k₂ - k₁) = 1 + (2 * 2 ^ m) * t := by
    have := Nat.one_le_pow (k₂ - k₁) p hp.pos
    omega
  have hζ₁_sq : (henselLiftRoot p k₁ ζ₀) ^ (2 * 2 ^ m) = 1 := by
    rw [mul_comm 2 (2 ^ m), pow_mul, henselLiftRoot_pow_eq_neg_one hp hζ₀, neg_one_sq]
  simp only [henselLiftRoot, map_pow, map_natCast]
  rw [show k₂ - 1 = (k₁ - 1) + (k₂ - k₁) by omega, pow_add, pow_mul]
  change (henselLiftRoot p k₁ ζ₀) ^ (p ^ (k₂ - k₁)) = henselLiftRoot p k₁ ζ₀
  rw [hexp, pow_add, pow_one, pow_mul, hζ₁_sq, one_pow, mul_one]

/-- Projective tower compatibility for `primePowerCRTEquiv`: coefficient reduction
`ZMod (p ^ k₂) → ZMod (p ^ k₁)` commutes identically with slotwise reduction for all `k₁ ≤ k₂`. -/
theorem primePowerCRTEquiv_mapPoly_castHom {m p k₁ k₂ : ℕ} (hp : Odd p)
    (hle : k₁ ≤ k₂) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (a : Negacyclic (ZMod (p ^ k₂)) (2 ^ m)) (j : Fin (2 ^ m)) :
    primePowerCRTEquiv hp ζ₀ hζ₀
        (mapPoly (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))) a) j =
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))
        (primePowerCRTEquiv hp ζ₀ hζ₀ a j) := by
  simp only [primePowerCRTEquiv_apply, coeffs_mapPoly, map_sum, map_mul, map_pow,
    henselLiftRoot_castHom_of_pow_eq_neg_one hp hle ζ₀ hζ₀]

/-- At `k = 1`, `primePowerCRTEquiv` agrees with `negacyclicCRTEquiv` modulo `ZMod.castHom`. -/
theorem primePowerCRTEquiv_one_eq {m p : ℕ} [Fact p.Prime] (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (a : Negacyclic (ZMod (p ^ 1)) (2 ^ m)) (j : Fin (2 ^ m)) :
    ZMod.castHom (pow_one p).symm.dvd (ZMod p) (primePowerCRTEquiv hp ζ₀ hζ₀ a j) =
      negacyclicCRTEquiv ζ₀
        (negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one
          (fun h2 => (by decide : ¬ Odd 2) (h2 ▸ hp)) hζ₀)
        (mapPoly (ZMod.castHom (pow_one p).symm.dvd (ZMod p)) a) j := by
  simp only [primePowerCRTEquiv_apply, negacyclicCRTEquiv_apply, coeffs_mapPoly, map_sum, map_mul,
    map_pow, henselLiftRoot, Nat.sub_self, pow_zero, pow_one, map_natCast, ZMod.natCast_zmod_val]

/-- Computable `2 × (2 ^ m / 2)` SIMD slot isomorphism over `ZMod (p ^ k)`, reusing
`SlotBatching.slotIndexEquiv` (valid for all `k : ℕ`). -/
def primePowerBatchEquiv {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) :
    Negacyclic (ZMod (p ^ k)) (2 ^ m) ≃+* (Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k)) where
  toFun a row col := primePowerCRTEquiv hp ζ₀ hζ₀ a (slotIndexEquiv hm (row, col))
  invFun u := (primePowerCRTEquiv hp ζ₀ hζ₀).symm fun j =>
    let q := (slotIndexEquiv hm).symm j
    u q.1 q.2
  left_inv a := by
    have hfun : (fun j => primePowerCRTEquiv hp ζ₀ hζ₀ a
        (slotIndexEquiv hm ((slotIndexEquiv hm).symm j))) =
        primePowerCRTEquiv hp ζ₀ hζ₀ a :=
      funext fun j => congrArg _ ((slotIndexEquiv hm).apply_symm_apply j)
    simpa only [hfun] using (primePowerCRTEquiv hp ζ₀ hζ₀).symm_apply_apply a
  right_inv u := by
    funext row col
    simp only [RingEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  map_mul' a b := by
    funext row col
    simp only [map_mul, Pi.mul_apply]
  map_add' a b := by
    funext row col
    simp only [map_add, Pi.add_apply]

@[simp] theorem primePowerBatchEquiv_apply {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀ a row col =
      primePowerCRTEquiv hp ζ₀ hζ₀ a (slotIndex m row col) := by
  unfold primePowerBatchEquiv
  exact congrArg (primePowerCRTEquiv hp ζ₀ hζ₀ a) (slotIndexEquiv_apply hm (row, col))

@[simp] theorem primePowerBatchEquiv_symm_apply {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k)) :
    (primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u =
      negacyclicInvEvalRing (henselLiftRoot p k ζ₀) (twoPowInvMod m p k) (fun j =>
        let q := (slotIndexEquiv hm).symm j
        u q.1 q.2) := by
  unfold primePowerBatchEquiv
  exact primePowerCRTEquiv_symm_apply hp ζ₀ hζ₀ _

/-- Projective tower compatibility for `primePowerBatchEquiv` across all `k₁ ≤ k₂`. -/
theorem primePowerBatchEquiv_mapPoly_castHom {m p k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hp : Odd p) (hle : k₁ ≤ k₂) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (a : Negacyclic (ZMod (p ^ k₂)) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (mapPoly (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))) a) row col =
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))
        (primePowerBatchEquiv hm hp ζ₀ hζ₀ a row col) := by
  simp only [primePowerBatchEquiv_apply]
  exact primePowerCRTEquiv_mapPoly_castHom hp hle ζ₀ hζ₀ a (slotIndex m row col)

/-- At `k = 1`, `primePowerBatchEquiv` agrees with `SlotBatching.batchEquiv` modulo
`ZMod.castHom`. -/
theorem primePowerBatchEquiv_one_eq {m p : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (a : Negacyclic (ZMod (p ^ 1)) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    ZMod.castHom (pow_one p).symm.dvd (ZMod p)
        (primePowerBatchEquiv hm hp ζ₀ hζ₀ a row col) =
      batchEquiv hm ζ₀
        (negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one
          (fun h2 => (by decide : ¬ Odd 2) (h2 ▸ hp)) hζ₀)
        (mapPoly (ZMod.castHom (pow_one p).symm.dvd (ZMod p)) a) row col := by
  simp only [primePowerBatchEquiv_apply, batchEquiv_apply, primePowerCRTEquiv_one_eq]

/-- Under `τ_{5 ^ r}`, slot `(row, col)` of `primePowerBatchEquiv` receives slot
`(row, rotCol r col)` of the input. -/
theorem primePowerBatchEquiv_galois_five_pow {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (r : ℕ)
    (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (galoisAutomorph (5 ^ r) (Odd.pow odd_five) a) row col =
      primePowerBatchEquiv hm hp ζ₀ hζ₀ a row (rotCol r col) := by
  simp only [primePowerBatchEquiv_apply, primePowerCRTEquiv,
    negacyclicCRTEquivRing_galoisAutomorph, slotPerm_five_pow]

/-- Under `τ_{2 * 2 ^ m - 1}`, slot `(row, col)` of `primePowerBatchEquiv` receives slot
`(row.rev, col)` of the input. -/
theorem primePowerBatchEquiv_galois_swap {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) a) row col =
      primePowerBatchEquiv hm hp ζ₀ hζ₀ a row.rev col := by
  simp only [primePowerBatchEquiv_apply, primePowerCRTEquiv,
    negacyclicCRTEquivRing_galoisAutomorph, slotPerm_swap]

/-- Slotwise evaluation of any univariate integer polynomial `f : Polynomial ℤ` under
`primePowerBatchEquiv`. -/
theorem primePowerBatchEquiv_aeval {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (f : Polynomial ℤ)
    (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀ (Polynomial.aeval a f) row col =
      Polynomial.eval₂ (Int.castRingHom (ZMod (p ^ k)))
        (primePowerBatchEquiv hm hp ζ₀ hζ₀ a row col) f := by
  let φ : Negacyclic (ZMod (p ^ k)) (2 ^ m) →+* ZMod (p ^ k) :=
    (Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
      (primePowerBatchEquiv hm hp ζ₀ hζ₀).toRingHom)
  change φ (Polynomial.aeval a f) = Polynomial.eval₂ (Int.castRingHom (ZMod (p ^ k))) (φ a) f
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Subsingleton.elim
    (φ.comp (algebraMap ℤ _)) (Int.castRingHom (ZMod (p ^ k)))]

/-- Slotwise Hensel digit-lift congruence: if `f : Polynomial ℤ` satisfies
`f.eval v ≡ y [ZMOD p ^ (e + r)]` and `a` holds `(v : ZMod (p ^ (e + r)))` in slot
`(row, col)`, then `Polynomial.aeval a f` holds `y` modulo both `p ^ (e + r)` and `p ^ e`. -/
theorem primePowerBatchEquiv_aeval_lift {m p e r : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (f : Polynomial ℤ) (v y : ℤ)
    (hf : f.eval v ≡ y [ZMOD (p : ℤ) ^ (e + r)])
    (a : Negacyclic (ZMod (p ^ (e + r))) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2))
    (hv : primePowerBatchEquiv hm hp ζ₀ hζ₀ a row col = (v : ZMod (p ^ (e + r)))) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀ (Polynomial.aeval a f) row col =
        (y : ZMod (p ^ (e + r))) ∧
      ZMod.castHom (pow_dvd_pow p (Nat.le_add_right e r)) (ZMod (p ^ e))
          (primePowerBatchEquiv hm hp ζ₀ hζ₀ (Polynomial.aeval a f) row col) =
        (y : ZMod (p ^ e)) := by
  have heval : Polynomial.eval₂ (Int.castRingHom (ZMod (p ^ (e + r))))
      (v : ZMod (p ^ (e + r))) f = ((f.eval v : ℤ) : ZMod (p ^ (e + r))) := by
    have h := (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod (p ^ (e + r))))
      v).symm
    simpa only [Polynomial.eval₂_id, RingHom.comp_id, eq_intCast] using h
  have h1 : primePowerBatchEquiv hm hp ζ₀ hζ₀ (Polynomial.aeval a f) row col =
      (y : ZMod (p ^ (e + r))) := by
    rw [primePowerBatchEquiv_aeval, hv, heval]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by
      simpa only [← Nat.cast_pow] using hf)
  exact ⟨h1, by rw [h1, map_intCast]⟩

/-- Pre-rotated `(i, j)` plaintext diagonal over `ZMod (p ^ k)` for a per-row matrix pair `M`,
generalizing `SlotBatching.diagPoly` to prime-power moduli via `primePowerBatchEquiv`. -/
@[expose] def primePowerDiagPoly {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (n₁ i j : ℕ)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k))) :
    Negacyclic (ZMod (p ^ k)) (2 ^ m) :=
  (primePowerBatchEquiv hm hp ζ₀ hζ₀).symm fun row col =>
    M row (SlotBatching.rotCol (2 ^ m / 2 - (i * n₁) % (2 ^ m / 2)) col)
      (SlotBatching.rotCol j col)

/-- Two residues modulo `p ^ (k + 1)` with equal reductions modulo `p ^ k` become equal after
multiplying by `p`. -/
theorem mul_p_eq_of_castHom_eq {p k : ℕ} {x y : ZMod (p ^ (k + 1))}
    (h : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) x =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) y) :
    (p : ZMod (p ^ (k + 1))) * x = (p : ZMod (p ^ (k + 1))) * y := by
  obtain rfl | hp := Nat.eq_zero_or_pos p
  · rw [Nat.cast_zero, zero_mul, zero_mul]
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have hcast (z : ZMod (p ^ (k + 1))) : ((z.val : ℤ) : ZMod (p ^ k)) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) z := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (y.val : ℤ) (x.val : ℤ) (p ^ k)).mp
    (by rw [hcast x, hcast y, h])
  have hpk : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
    rw [pow_succ', Nat.cast_mul]
  have heq := (ZMod.intCast_eq_intCast_iff_dvd_sub ((p : ℤ) * (y.val : ℤ))
    ((p : ℤ) * (x.val : ℤ)) (p ^ (k + 1))).mpr
    ⟨c, by rw [hpk, ← mul_sub, hc]; ring⟩
  simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using heq.symm

/-! ### 4. Negacyclic Evaluation Matrices and `SlotToCoeff` / `CoeffToSlot` Maps -/

/-- Explicit Vandermonde negacyclic evaluation matrix over any commutative ring `R`, mapping
coefficient vectors to CRT slot evaluations at `ζ ^ (2 * j + 1)` (matching `slotToCoeffMat` in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean`). -/
@[expose] def negacyclicEvalMat {R : Type*} [CommRing R] {m : ℕ} (ζ : R) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R :=
  Matrix.of fun j i => (ζ ^ (2 * j.val + 1)) ^ i.val

/-- Explicit inverse Vandermonde negacyclic evaluation matrix over any commutative ring `R`,
inverting `negacyclicEvalMat ζ` using `dInv` with `(2 ^ m : R) * dInv = 1`. -/
@[expose] def negacyclicInvEvalMat {R : Type*} [CommRing R] {m : ℕ} (ζ dInv : R) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R :=
  Matrix.of fun i j =>
    dInv * (-ζ ^ (2 ^ m - 1)) ^ i.val * (ζ ^ 2) ^ (j.val * ((-i : Fin (2 ^ m)).val))

/-- Matrix-vector action of `negacyclicEvalMat` agrees with `negacyclicEval`. -/
theorem negacyclicEvalMat_mulVec {R : Type*} [CommRing R] {m : ℕ} (ζ : R)
    (hζ : ζ ^ (2 ^ m) = -1) (a : Negacyclic R (2 ^ m)) :
    (negacyclicEvalMat ζ).mulVec a.coeffs = negacyclicEval ζ hζ a := by
  ext j
  simp only [Matrix.mulVec, dotProduct, negacyclicEvalMat, Matrix.of_apply,
    negacyclicEval_apply, mul_comm]

/-- Matrix-vector action of `negacyclicInvEvalMat` agrees with `negacyclicInvEvalRing`. -/
theorem negacyclicInvEvalMat_mulVec {R : Type*} [CommRing R] {m : ℕ} (ζ dInv : R)
    (y : Fin (2 ^ m) → R) :
    (negacyclicInvEvalMat ζ dInv).mulVec y = (negacyclicInvEvalRing ζ dInv y).coeffs := by
  ext i
  simp only [Matrix.mulVec, dotProduct, negacyclicInvEvalMat, Matrix.of_apply,
    coeffs_negacyclicInvEvalRing, Cslib.dft, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Exact left-inverse matrix identity `negacyclicInvEvalMat * negacyclicEvalMat = 1` over any
commutative ring. -/
theorem negacyclicInvEvalMat_mul_evalMat {R : Type*} [CommRing R] {m : ℕ}
    {ζ dInv : R} (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1) :
    negacyclicInvEvalMat (m := m) ζ dInv * negacyclicEvalMat (m := m) ζ = 1 := by
  have hmv : ∀ v : Fin (2 ^ m) → R,
      (negacyclicInvEvalMat (m := m) ζ dInv * negacyclicEvalMat (m := m) ζ).mulVec v = v :=
    fun v => by
      rw [← Matrix.mulVec_mulVec,
        show v = (Negacyclic.ofCoeffs v).coeffs from (Negacyclic.coeffs_ofCoeffs v).symm,
        negacyclicEvalMat_mulVec ζ hζ, negacyclicInvEvalMat_mulVec,
        negacyclicInvEvalRing_negacyclicEval hζ hd]
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, Pi.single_apply] using
    congrFun (hmv (Pi.single j 1)) i

/-- Exact right-inverse matrix identity `negacyclicEvalMat * negacyclicInvEvalMat = 1` over any
commutative ring. -/
theorem negacyclicEvalMat_mul_invEvalMat {R : Type*} [CommRing R] {m : ℕ}
    {ζ dInv : R} (hζ : ζ ^ (2 ^ m) = -1) (hd : (2 ^ m : R) * dInv = 1) :
    negacyclicEvalMat (m := m) ζ * negacyclicInvEvalMat (m := m) ζ dInv = 1 := by
  have hmv : ∀ y : Fin (2 ^ m) → R,
      (negacyclicEvalMat (m := m) ζ * negacyclicInvEvalMat (m := m) ζ dInv).mulVec y = y :=
    fun y => by
      rw [← Matrix.mulVec_mulVec, negacyclicInvEvalMat_mulVec,
        negacyclicEvalMat_mulVec ζ hζ, negacyclicEval_negacyclicInvEvalRing hζ hd]
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, Pi.single_apply] using
    congrFun (hmv (Pi.single j 1)) i

/-- Computable single-NTT `SlotToCoeff` map over `ZMod (p ^ k)`: moves the input's CRT slots into
coefficients (matching CKKS `SlotToCoeff`). -/
@[expose] def primePowerSlotToCoeff {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    Negacyclic (ZMod (p ^ k)) (2 ^ m) :=
  materializePoly (Negacyclic.ofCoeffs (primePowerCRTEquiv hp ζ₀ hζ₀ a))

/-- Computable single-NTT `CoeffToSlot` map over `ZMod (p ^ k)`: moves the input's coefficients
into CRT slots (matching CKKS `CoeffToSlot`). -/
@[expose] def primePowerCoeffToSlot {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    Negacyclic (ZMod (p ^ k)) (2 ^ m) :=
  (primePowerCRTEquiv hp ζ₀ hζ₀).symm a.coeffs

/-- `primePowerCRTEquiv` of `primePowerSlotToCoeff` applies `negacyclicEvalMat` to the input's CRT
slot vector. -/
theorem primePowerCRTEquiv_slotToCoeff {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    primePowerCRTEquiv hp ζ₀ hζ₀ (primePowerSlotToCoeff hp ζ₀ hζ₀ a) =
      (negacyclicEvalMat (henselLiftRoot p k ζ₀)).mulVec (primePowerCRTEquiv hp ζ₀ hζ₀ a) := by
  simp only [primePowerSlotToCoeff, materializePoly_eq]
  rw [negacyclicEvalMat_mulVec _ (henselLiftRoot_pow_eq_neg_one hp hζ₀) (Negacyclic.ofCoeffs _)]
  rfl

/-- `primePowerCRTEquiv` of `primePowerCoeffToSlot` exposes the input polynomial's coefficients,
which equal `(negacyclicInvEvalMat ...).mulVec (e a)`. -/
theorem primePowerCRTEquiv_coeffToSlot {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    primePowerCRTEquiv hp ζ₀ hζ₀ (primePowerCoeffToSlot hp ζ₀ hζ₀ a) =
      (negacyclicInvEvalMat (henselLiftRoot p k ζ₀) (twoPowInvMod m p k)).mulVec
        (primePowerCRTEquiv hp ζ₀ hζ₀ a) := by
  simp only [primePowerCoeffToSlot, RingEquiv.apply_symm_apply, negacyclicInvEvalMat_mulVec,
    ← primePowerCRTEquiv_symm_apply hp ζ₀ hζ₀, RingEquiv.symm_apply_apply]

/-- `primePowerCoeffToSlot` is a left inverse of `primePowerSlotToCoeff`. -/
theorem primePowerCoeffToSlot_primePowerSlotToCoeff {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    primePowerCoeffToSlot hp ζ₀ hζ₀ (primePowerSlotToCoeff hp ζ₀ hζ₀ a) = a := by
  simp only [primePowerCoeffToSlot, primePowerSlotToCoeff, materializePoly_eq,
    Negacyclic.coeffs_ofCoeffs, RingEquiv.symm_apply_apply]

/-- `primePowerSlotToCoeff` is a left inverse of `primePowerCoeffToSlot`. -/
theorem primePowerSlotToCoeff_primePowerCoeffToSlot {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    primePowerSlotToCoeff hp ζ₀ hζ₀ (primePowerCoeffToSlot hp ζ₀ hζ₀ a) = a := by
  simp only [primePowerSlotToCoeff, primePowerCoeffToSlot, materializePoly_eq,
    RingEquiv.apply_symm_apply]

/-! ### 5. BFV and BGV Homomorphic Slotwise Operations over `ZMod (p ^ k)` -/

section HomomorphicOps

variable {m p k q : ℕ} (hm : 1 ≤ m) (hp : Odd p)
  (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (b ℓ B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
  (ksk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
  (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
include hq he

/-- BFV homomorphic multiplication evaluates pointwise multiplication across all `ZMod (p ^ k)`
SIMD slots. -/
theorem bfv_primePowerBatchEquiv_decrypt_mul {B_s B₁ B₂ : ℕ} (s : Negacyclic ℤ (2 ^ m))
    (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) ksk e_int)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) (u₁ u₂ : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (hph₁ : ct₁.phase (castPoly s) = castPoly
      ((BFV.delta q (p ^ k) : ℤ) • BFV.plainLift ((primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u₁) +
        v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly
      ((BFV.delta q (p ^ k) : ℤ) • BFV.plainLift ((primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u₂) +
        v₂))
    (hv₁ : ∀ i : Fin (2 ^ m), |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin (2 ^ m), |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * (((p ^ k : ℕ) : ℚ) * (BFV.tensorNoiseBound (2 ^ m) (p ^ k) q B_s B₁ B₂ +
        ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℚ)) +
        ((q % p ^ k : ℕ) : ℚ) * ((p ^ k - 1 : ℕ) : ℚ)) < (q : ℚ)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (BFV.decrypt (p ^ k) (castPoly s) (BFV.mul (p ^ k) b ℓ ksk ct₁ ct₂)) = u₁ * u₂ := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  have : NeZero q := ⟨by
    intro h0
    subst h0
    have htb : (0 : ℚ) ≤ BFV.tensorNoiseBound (2 ^ m) (p ^ k) 0 B_s B₁ B₂ :=
      le_trans (by positivity)
        (BFV.add_le_tensorNoiseBound (Nat.two_pow_pos m)
          (pow_pos hp.pos k) B_s B₁ B₂)
    have hnn : (0 : ℚ) ≤ 2 * (((p ^ k : ℕ) : ℚ) * (BFV.tensorNoiseBound (2 ^ m) (p ^ k) 0 B_s B₁ B₂
        + ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℚ)) +
        ((0 % p ^ k : ℕ) : ℚ) * ((p ^ k - 1 : ℕ) : ℚ)) := by positivity
    exact not_lt_of_ge hnn (by simpa only [Nat.cast_zero] using hdec)⟩
  rw [BFV.decrypt_mul b ℓ B_ksk B_s B₁ B₂ hq s hs ksk e_int hrlk he ct₁ ct₂ _ _ v₁ v₂
      hph₁ hph₂ hv₁ hv₂ hdec, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- BFV column rotation `τ_{5 ^ r}` over `ZMod (p ^ k)` SIMD slots. -/
theorem bfv_primePowerBatchEquiv_decrypt_automorphKeySwitch_five_pow {B_v : ℕ} (r : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (hautk : IsKSK b s (galoisAutomorph (5 ^ r) (Odd.pow odd_five) s) ksk e_int)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly
      ((BFV.delta q (p ^ k) : ℤ) • BFV.plainLift ((primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u) +
        v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (p ^ k * (B_v + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk + q % p ^ k) +
        (q % p ^ k) * (p ^ k - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (BFV.decrypt (p ^ k) s (automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct))
        row col = u row (rotCol r col) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  have : NeZero q := ⟨by omega⟩
  rw [BFV.decrypt_automorphKeySwitch b ℓ B_ksk B_v hq (5 ^ r) (Odd.pow odd_five)
      ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m) s ksk e_int hautk he ct _ v
      hph hv hdec, primePowerBatchEquiv_galois_five_pow, RingEquiv.apply_symm_apply]

/-- BFV row swap `τ_{2 * 2 ^ m - 1}` over `ZMod (p ^ k)` SIMD slots. -/
theorem bfv_primePowerBatchEquiv_decrypt_automorphKeySwitch_swap {B_v : ℕ}
    (s : Negacyclic (ZMod q) (2 ^ m))
    (hautk : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      ksk e_int)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly
      ((BFV.delta q (p ^ k) : ℤ) • BFV.plainLift ((primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u) +
        v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (p ^ k * (B_v + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk + q % p ^ k) +
        (q % p ^ k) * (p ^ k - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (BFV.decrypt (p ^ k) s (automorphKeySwitch b ℓ (2 * 2 ^ m - 1)
          (odd_two_mul_two_pow_sub_one m) ksk ct)) row col = u row.rev col := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  have : NeZero q := ⟨by omega⟩
  rw [BFV.decrypt_automorphKeySwitch b ℓ B_ksk B_v hq (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m)
      ((Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m) s ksk e_int hautk
      he ct _ v hph hv hdec, primePowerBatchEquiv_galois_swap, RingEquiv.apply_symm_apply]

/-- BGV homomorphic multiplication evaluates pointwise multiplication across all `ZMod (p ^ k)`
SIMD slots. -/
theorem bgv_primePowerBatchEquiv_decrypt_mul {B₁ B₂ : ℕ} (s : Negacyclic (ZMod q) (2 ^ m))
    (hrlk : IsKSK b s (s ^ 2) ksk fun j => (p ^ k : ℤ) • e_int j)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (u₁ u₂ : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := p ^ k) v₁ = (primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u₁)
    (hm₂ : castPoly (q := p ^ k) v₂ = (primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u₂)
    (hv₁ : ∀ i : Fin (2 ^ m), |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin (2 ^ m), |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * (2 ^ m * B₁ * B₂ + p ^ k * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < q) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (BGV.decrypt (p ^ k) s (mulRelin b ℓ ksk ct₁ ct₂)) = u₁ * u₂ := by
  have : NeZero q := ⟨by omega⟩
  rw [BGV.mul_correct b ℓ B_ksk B₁ B₂ hq s ksk e_int hrlk he ct₁ ct₂ v₁ v₂ _ _
      hph₁ hph₂ hm₁ hm₂ hv₁ hv₂ hdec, map_mul, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]

/-- BGV column rotation `τ_{5 ^ r}` over `ZMod (p ^ k)` SIMD slots. -/
theorem bgv_primePowerBatchEquiv_decrypt_automorphKeySwitch_five_pow {B : ℕ} (r : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (haut : IsKSK b s (galoisAutomorph (5 ^ r) (Odd.pow odd_five) s) ksk
      fun j => (p ^ k : ℤ) • e_int j)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := p ^ k) v = (primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B)
    (hdec : 2 * (B + p ^ k * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (BGV.decrypt (p ^ k) s (automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct))
        row col = u row (rotCol r col) := by
  have : NeZero q := ⟨by omega⟩
  rw [BGV.automorphKeySwitch_correct b ℓ B_ksk B hq (5 ^ r) (Odd.pow odd_five)
      ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m) s ksk e_int haut he ct v _
      hph hmu hv hdec, primePowerBatchEquiv_galois_five_pow, RingEquiv.apply_symm_apply]

/-- BGV row swap `τ_{2 * 2 ^ m - 1}` over `ZMod (p ^ k)` SIMD slots. -/
theorem bgv_primePowerBatchEquiv_decrypt_automorphKeySwitch_swap {B : ℕ}
    (s : Negacyclic (ZMod q) (2 ^ m))
    (haut : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) ksk
      fun j => (p ^ k : ℤ) • e_int j)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := p ^ k) v = (primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B)
    (hdec : 2 * (B + p ^ k * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (BGV.decrypt (p ^ k) s (automorphKeySwitch b ℓ (2 * 2 ^ m - 1)
          (odd_two_mul_two_pow_sub_one m) ksk ct)) row col = u row.rev col := by
  have : NeZero q := ⟨by omega⟩
  rw [BGV.automorphKeySwitch_correct b ℓ B_ksk B hq (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m)
      ((Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m) s ksk e_int haut
      he ct v _ hph hmu hv hdec, primePowerBatchEquiv_galois_swap, RingEquiv.apply_symm_apply]

end HomomorphicOps

/-! ### 6. Concrete Non-Vacuous and Boundary Witnesses -/

-- W1: `m = 2, p = 17, k = 2` (`p ^ k = 289`, `ζ₀ = 2`, `henselLiftRoot 17 2 2 = 155 mod 289`):
-- verifies root equation, tower `4913 → 289 → 17`, a concrete slot evaluation of
-- `primePowerBatchEquiv` on `1 + 2 X + 3 X ^ 2 + 5 X ^ 3`, `SlotToCoeff`/`CoeffToSlot` round-trip
-- and coefficient readout, `negacyclicInvEvalMat * negacyclicEvalMat = 1`, and `BFV.digitLiftPoly
-- 17 2` slotwise lifting.
private theorem wit_hζ17 : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide
private theorem wit_h155 : henselLiftRoot 17 2 2 = (155 : ZMod (17 ^ 2)) := by decide
private theorem wit_hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
private theorem wit_h7 : henselLiftRoot 5 2 2 = (7 : ZMod (5 ^ 2)) := by decide

private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hp : Odd 17 := by decide
    let a : Negacyclic (ZMod (17 ^ 2)) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, 3, 5]
    let e := primePowerBatchEquiv (m := 2) (p := 17) (k := 2) (by decide) hp 2 wit_hζ17
    let c0 : Fin (2 ^ 2 / 2) := ⟨0, by decide⟩
    let v : Fin 2 → Fin (2 ^ 2 / 2) → ℤ := fun r c => ((e a r c).val : ℤ)
    henselLiftRoot 17 2 2 = (155 : ZMod (17 ^ 2)) ∧
      (henselLiftRoot 17 2 2) ^ (2 ^ 2) = -1 ∧
      ZMod.castHom (dvd_pow_self 17 (by decide)) (ZMod 17) (henselLiftRoot 17 2 2) = 2 ∧
      ZMod.castHom (pow_dvd_pow 17 (by decide : 2 ≤ 3)) (ZMod (17 ^ 2))
        (henselLiftRoot 17 3 2) = henselLiftRoot 17 2 2 ∧
      e a 0 c0 = (108 : ZMod (17 ^ 2)) ∧
      (primePowerSlotToCoeff hp 2 wit_hζ17 a).coeffs 0 = e a 0 c0 ∧
      primePowerCoeffToSlot hp 2 wit_hζ17 (primePowerSlotToCoeff hp 2 wit_hζ17 a) = a ∧
      negacyclicInvEvalMat (m := 2) (henselLiftRoot 17 2 2) (twoPowInvMod 2 17 2) *
        negacyclicEvalMat (m := 2) (henselLiftRoot 17 2 2) = 1 ∧
      ∀ row col,
        e (Polynomial.aeval a (BFV.digitLiftPoly 17 2)) row col =
          ((v row col % 17 : ℤ) : ZMod (17 ^ 2)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hp : Odd 17 := by decide
  refine ⟨wit_h155, henselLiftRoot_pow_eq_neg_one hp wit_hζ17,
    henselLiftRoot_castHom_prime (by decide) 2,
    henselLiftRoot_castHom (by decide) 2, ?_, ?_,
    primePowerCoeffToSlot_primePowerSlotToCoeff hp 2 wit_hζ17 _,
    negacyclicInvEvalMat_mul_evalMat (henselLiftRoot_pow_eq_neg_one hp wit_hζ17)
      (two_pow_mul_twoPowInvMod hp),
    fun row col =>
      let v0 : ℤ := ((primePowerBatchEquiv (m := 2) (p := 17) (k := 2) (by decide) hp
        2 wit_hζ17 (Negacyclic.ofCoeffs ![1, 2, 3, 5]) row col).val : ℤ)
      (primePowerBatchEquiv_aeval_lift (m := 2) (p := 17) (e := 1) (r := 1) (by decide) hp
        2 wit_hζ17 (BFV.digitLiftPoly 17 2) v0 (v0 % 17)
        (BFV.eval_digitLiftPoly_modEq (by decide) 2 v0)
        (Negacyclic.ofCoeffs ![1, 2, 3, 5]) row col (by simp [v0])).1⟩
  · simp only [primePowerBatchEquiv_apply, primePowerCRTEquiv_apply, slotIndex_val, wit_h155]
    decide
  · simp only [primePowerSlotToCoeff, materializePoly_eq, primePowerBatchEquiv_apply,
      primePowerCRTEquiv_apply, slotIndex_val]
    simp

-- W2: Minimal boundary `m = 1, p = 5, k = 2` (`p ^ k = 25`, `henselLiftRoot 5 2 2 = 7 mod 25`),
-- `k = 1` agreement with `SlotBatching.batchEquiv`, `k = 0` subsingleton case, and `ζ₀ = 0` tower
-- reduction without `hζ₀`.
private example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hp : Odd 5 := by decide
    let hprim := negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide : 5 ≠ 2) wit_hζ5
    let a1 : Negacyclic (ZMod (5 ^ 1)) (2 ^ 1) := Negacyclic.ofCoeffs ![1, 3]
    henselLiftRoot 5 2 2 = (7 : ZMod (5 ^ 2)) ∧
      (henselLiftRoot 5 0 2) ^ (2 ^ 1) = -1 ∧
      ZMod.castHom (pow_dvd_pow 5 (by decide : 1 ≤ 3)) (ZMod (5 ^ 1)) (henselLiftRoot 5 3 0) =
        henselLiftRoot 5 1 0 ∧
      ZMod.castHom (dvd_pow_self 5 (by decide : 2 ≠ 0)) (ZMod 5) (henselLiftRoot 5 2 0) = 0 ∧
      ∀ row col,
        ZMod.castHom (pow_one 5).symm.dvd (ZMod 5)
            (primePowerBatchEquiv (m := 1) (by decide) hp 2 wit_hζ5 a1 row col) =
          batchEquiv (m := 1) (by decide) 2 hprim
            (mapPoly (ZMod.castHom (pow_one 5).symm.dvd (ZMod 5)) a1) row col := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : Odd 5 := by decide
  exact ⟨wit_h7, henselLiftRoot_pow_eq_neg_one hp wit_hζ5,
    henselLiftRoot_castHom (by decide) 0,
    henselLiftRoot_castHom_prime (by decide) 0,
    fun row col => primePowerBatchEquiv_one_eq (by decide) hp 2 wit_hζ5 _ row col⟩

-- W3: Active BFV and BGV homomorphic `automorphKeySwitch` rotation witnesses over
-- `ZMod (17 ^ 2) = ZMod 289` (`m = 2, d = 4, q = 2 ^ 24, b = 4, ℓ = 6, B_ksk = 1, BFV B_v = 1,`
-- `BGV B = 577`), non-Galois-fixed secret `s = X`, nonzero mask `1`, and nonzero noise.
private example :
    let hp : Odd 17 := by decide
    let q := 2 ^ 24
    let e := primePowerBatchEquiv (m := 2) (p := 17) (k := 2) (by decide) hp 2 wit_hζ17
    let u : Fin 2 → Fin 2 → ZMod (17 ^ 2) := ![![1, 2], ![3, 4]]
    let s : Negacyclic (ZMod q) 4 := Negacyclic.ofCoeffs ![0, 1, 0, 0]
    let g := galoisAutomorph (5 ^ 1) (Odd.pow odd_five) s
    let kskBfv := kskEncrypt 4 s g (fun _ => 1) (fun _ : Fin 6 => 1)
    let kskBgv := kskEncrypt 4 s g (fun _ => 1) (fun _ : Fin 6 => (17 ^ 2 : ℤ) • 1)
    let ctBfv : Ciphertext 4 q :=
      ⟨1, castPoly ((BFV.delta q (17 ^ 2) : ℤ) • BFV.plainLift (e.symm u) + 1) + s⟩
    let vBgv : Negacyclic ℤ 4 := BFV.plainLift (e.symm u) + (17 ^ 2 : ℤ) • 1
    let ctBgv : Ciphertext 4 q := ⟨1, castPoly vBgv + s⟩
    (∀ row col,
      e (BFV.decrypt (17 ^ 2) s (automorphKeySwitch 4 6 (5 ^ 1) (Odd.pow odd_five) kskBfv ctBfv))
        row col = u row (rotCol 1 col)) ∧
    (∀ row col,
      e (BGV.decrypt (17 ^ 2) s (automorphKeySwitch 4 6 (5 ^ 1) (Odd.pow odd_five) kskBgv ctBgv))
        row col = u row (rotCol 1 col)) := by
  have hp : Odd 17 := by decide
  let q := 2 ^ 24
  let e := primePowerBatchEquiv (m := 2) (p := 17) (k := 2) (by decide) hp 2 wit_hζ17
  let u : Fin 2 → Fin 2 → ZMod (17 ^ 2) := ![![1, 2], ![3, 4]]
  let s : Negacyclic (ZMod q) 4 := Negacyclic.ofCoeffs ![0, 1, 0, 0]
  let g := galoisAutomorph (5 ^ 1) (Odd.pow odd_five) s
  let e1 : Fin 6 → Negacyclic ℤ 4 := fun _ => 1
  let eT : Fin 6 → Negacyclic ℤ 4 := fun _ => (17 ^ 2 : ℤ) • 1
  let vBgv : Negacyclic ℤ 4 := BFV.plainLift (e.symm u) + (17 ^ 2 : ℤ) • 1
  have hbv : ∀ i : Fin 4, |vBgv.coeffs i| ≤ (577 : ℕ) := fun i =>
    (Negacyclic.abs_add_coeffs_le (BFV.abs_plainLift_le _)
      (BGV.abs_natSmul_coeffs_le Negacyclic.abs_one_coeffs_le (t := 17 ^ 2)) i).trans (by decide)
  have h289 : (17 ^ 2 : ℤ) • (1 : Negacyclic (ZMod (17 ^ 2)) 4) = 0 := by
    rw [show (17 ^ 2 : ℤ) • (1 : Negacyclic (ZMod (17 ^ 2)) 4) = (17 ^ 2 : ℕ) • 1 from rfl,
      ← Nat.cast_smul_eq_nsmul (ZMod (17 ^ 2)), ZMod.natCast_self, zero_smul]
  have hmu : castPoly (q := 17 ^ 2) vBgv = e.symm u := by
    simp only [vBgv, map_add, BFV.castPoly_plainLift, map_zsmul, map_one, h289, add_zero]
  refine ⟨fun row col => ?_, fun row col => ?_⟩
  · simpa only [e] using bfv_primePowerBatchEquiv_decrypt_automorphKeySwitch_five_pow
      (m := 2) (p := 17) (k := 2) (q := q) (by decide) hp 2 wit_hζ17 4 6 1 (by norm_num [q])
      (kskEncrypt 4 s g (fun _ => 1) e1) e1 (fun _ => Negacyclic.abs_one_coeffs_le) (B_v := 1) 1 s
      (isKSK_kskEncrypt 4 s g (fun _ => 1) e1)
      ⟨1, castPoly ((BFV.delta q (17 ^ 2) : ℤ) • BFV.plainLift (e.symm u) + 1) + s⟩ u 1
      (by
        simp only [Ciphertext.phase, one_mul, add_sub_cancel_right, map_add, map_zsmul, map_one,
          BFV.delta, e]
        push_cast
        rfl)
      Negacyclic.abs_one_coeffs_le (by norm_num [q]) row col
  · simpa only [e] using bgv_primePowerBatchEquiv_decrypt_automorphKeySwitch_five_pow
      (m := 2) (p := 17) (k := 2) (q := q) (by decide) hp 2 wit_hζ17 4 6 1 (by norm_num [q])
      (kskEncrypt 4 s g (fun _ => 1) eT) e1 (fun _ => Negacyclic.abs_one_coeffs_le) (B := 577) 1 s
      (isKSK_kskEncrypt 4 s g (fun _ => 1) eT) ⟨1, castPoly vBgv + s⟩ vBgv u
      (by
        simp only [Ciphertext.phase, one_mul, add_sub_cancel_right, vBgv, map_add, map_zsmul,
          map_one, e]
        rfl)
      hmu hbv (by norm_num [q]) row col

end Cslib.Crypto.RLWE
