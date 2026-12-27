/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parallel GINX Ternary-Secret TFHE Blind Rotation and Programmable Bootstrapping

Generalizes binary-secret TFHE blind rotation and programmable bootstrapping (`TFHE.blindRotate`,
`TFHE.pbs`) to ternary LWE secrets `s ∈ {-1, 0, 1}^n` using a parallel two-external-product
GINX step (background: [GamaIzabacheneNguyenXie2016], [ChillottiGamaGeorgievaIzabachene2016],
[MicciancioPolyakov2021], [GentrySahaiWaters2013]):

1. **Ternary secrets** (`IsTernarySecret`, `ternarySecret`, `ternaryWeight`,
   `ternarySecret_of_binary`, `ternaryWeight_le`): lifts integer secrets `s : Fin n → ℤ` to
   `Fin n → ZMod q` with compatibility against `TFHE.binarySecret` and `ℓ₁` weight bounded by `n`,
   reusing `TFHE.phase_lweModSwitch_int_error_le` for scalar LWE modulus switching.
2. **Parallel GINX ternary blind rotation** (`TernaryBootKey`, `IsTernaryBootKey`, `ternaryStep`,
   `ternaryStep_phase`, `ternaryBlindRotate`, `ternaryBlindRotate_phase`): given RGSW encryptions
   `bk.pos` of `decide (s i = 1)` and `bk.neg` of `decide (s i = -1)`, each step evaluates
   `acc + (bk.pos i ⊡ (X^{a_i} - 1) · acc) + (bk.neg i ⊡ (X^{-a_i} - 1) · acc)` (materializing
   both differences and the output via `RLWE.materializeCiphertext`), performing exactly `2 * n`
   external products with additive noise `‖e_br‖_∞ ≤ n * (4 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`.
3. **End-to-end ternary PBS** (`ternaryPBS`, `ternaryPBSNoiseBound`, `ternaryPBS_phase`,
   `ternaryPBS_correct`, `ternaryPBS_decode_correct`, `ternaryPBS_of_binary_eq`): composes
   modulus switching to `2 * d`, `ternaryBlindRotate`, `sampleExtract`, and materialized
   `lweKeySwitch` for arbitrary moduli `q > 0` (including even and power-of-two moduli; no `Odd q`
   requirement), recovering binary `TFHE.pbs` when `bk.neg` is identically zero.

## Scope

* **Purely computable and materialized:** all `7` public data/computational definitions and
  structures (`ternarySecret`, `ternaryWeight`, `TernaryBootKey`, `ternaryStep`,
  `ternaryBlindRotate`, `ternaryPBSNoiseBound`, `ternaryPBS`) are computable (`0` `noncomputable`
  definitions). `ternaryStep` materializes both rotated differences and the step output via
  `RLWE.materializeCiphertext`, `ternaryBlindRotate` materializes its initial accumulator, and
  `ternaryPBS` materializes its output via `TFHE.materializeLWECt`. `ternaryBlindRotate` performs
  `2 * n` `rgswExternalProduct` calls; no asymptotic runtime claim is proved.
* **Contrast with binary `TFHE.pbs` and source conventions:** binary `TFHE.blindRotate` uses `1`
  CMux (`1` external product) per coordinate with noise `n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`.
  Parallel GINX runs `2` external products per coordinate (no sequential dependency between them),
  doubling the blind-rotation noise term while keeping the exact same `lweKeySwitch` noise term.
  Here `ternaryStep` applies `rgswExternalProduct` to the pre-rotated differences
  `(X^{±a_i} - 1) · acc`, following `CslibFrontier/Crypto/Computational/RLWE/TFHE.lean`'s CGGI16
  external-product convention rather than claiming exact formula identity with the background
  sources.
* **Sharp hypotheses and boundaries:** `TFHE.phase_lweModSwitch_int_error_le` holds for arbitrary
  integer secrets `s : Fin n → ℤ` (no `IsTernarySecret` hypothesis needed).
  `ternaryBlindRotate_phase`, `ternaryPBS_phase`, `ternaryPBS_correct`, and
  `ternaryPBS_decode_correct` guard `hq_g` on `n ≠ 0 →`, and the three `ternaryPBS_*` theorems
  also guard `hq_ks`, `hksk`, and `he_ksk` on `n ≠ 0 →` (at `n = 0`, `ternaryBlindRotate` runs
  zero steps so `sampleExtract` has mask `0`, `lweKeySwitch` reads zero digits of `ksk`, and the
  output noise is `0`). `ternaryPBS_decode_correct` requires `[NeZero p]`, guards all
  modulus/key/LUT/input/budget premises on `p ≠ 1 →` (since `ZMod 1` is subsingleton), and derives
  `NeZero q` from `hbudget`.
* Probabilistic error games, sub-Gaussian tails, and computational security reductions are out of
  scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.IsTernarySecret`: predicate `∀ i, |s i| ≤ 1` (`s i ∈ {-1, 0, 1}`).
* `Cslib.Crypto.RLWE.TFHE.ternarySecret`: lifts `s : Fin n → ℤ` to `Fin n → ZMod q`.
* `Cslib.Crypto.RLWE.TFHE.ternaryWeight`: `ℓ₁` weight `∑ i, (s i).natAbs` of `s : Fin n → ℤ`.
* `Cslib.Crypto.RLWE.TFHE.TernaryBootKey`: paired positive/negative RGSW bootstrapping keys.
* `Cslib.Crypto.RLWE.TFHE.IsTernaryBootKey`: validity predicate reusing `TFHE.IsBootstrappingKey`.
* `Cslib.Crypto.RLWE.TFHE.ternaryStep`: materialized parallel 2-external-product GINX step.
* `Cslib.Crypto.RLWE.TFHE.ternaryBlindRotate`: `n`-step parallel GINX blind rotation.
* `Cslib.Crypto.RLWE.TFHE.ternaryPBSNoiseBound`: worst-case `ℓ_∞` noise bound for `ternaryPBS`.
* `Cslib.Crypto.RLWE.TFHE.ternaryPBS`: end-to-end ternary-secret programmable bootstrapping.

## Main results

* `Cslib.Crypto.RLWE.TFHE.ternarySecret_of_binary`: compatibility with `TFHE.binarySecret`.
* `Cslib.Crypto.RLWE.TFHE.ternaryWeight_le`: `ternaryWeight s ≤ n` for ternary secrets.
* `Cslib.Crypto.RLWE.TFHE.ternaryStep_phase`: single-step rotation phase and
  `4 * ℓ * d * (2 ^ b_g - 1) * B_rgsw` noise bound for `ternaryStep`.
* `Cslib.Crypto.RLWE.TFHE.ternaryBlindRotate_phase`: exact phase and
  `n * (4 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)` noise bound (`hq_g` guarded on `n ≠ 0 →`).
* `Cslib.Crypto.RLWE.TFHE.ternaryPBS_phase`: raw phase and `ternaryPBSNoiseBound` guarantee.
* `Cslib.Crypto.RLWE.TFHE.ternaryPBS_correct`: correctness under wrapped mod-`2 * d` tolerance.
* `Cslib.Crypto.RLWE.TFHE.ternaryPBS_decode_correct`: `ZMod.modulusSwitch p` decoding correctness
  (`p ≠ 1 →`-guarded, deriving `NeZero q` from `hbudget`).
* `Cslib.Crypto.RLWE.TFHE.ternaryPBS_of_binary_eq`: recovers `TFHE.pbs` when `bk.neg = 0`.

## References

Background references only.

* [N. Gama, M. Izabachène, P. Q. Nguyen, and X. Xie, *Structural Lattice Reduction: Generalized
  Worst-Case to Average-Case Reductions and Homomorphic
  Cryptosystems*][GamaIzabacheneNguyenXie2016], EUROCRYPT 2016, Part II, LNCS 9666, pp. 528–558,
  Springer, 2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [D. Micciancio and Y. Polyakov, *Bootstrapping in FHEW-like
  Cryptosystems*][MicciancioPolyakov2021], WAHC 2021, pp. 17–28, ACM, 2021.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Ternary Secrets and Modulus Switching -/

/-- A secret vector `s : Fin n → ℤ` is ternary when every coordinate lies in `{-1, 0, 1}`. -/
@[expose] def IsTernarySecret {n : ℕ} (s : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, |s i| ≤ 1

/-- Lift an integer secret `s : Fin n → ℤ` to `Fin n → ZMod q`. -/
@[expose] def ternarySecret (q : ℕ) {n : ℕ} (s : Fin n → ℤ) : Fin n → ZMod q :=
  fun i => (s i : ZMod q)

/-- Coefficient `ℓ₁` weight `∑ i, (s i).natAbs` of an integer secret `s : Fin n → ℤ`. -/
@[expose] def ternaryWeight {n : ℕ} (s : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (s i).natAbs

/-- Embedding a binary secret into `ℤ` agrees with `TFHE.binarySecret`. -/
theorem ternarySecret_of_binary (q : ℕ) {n : ℕ} (s : Fin n → Bool) :
    ternarySecret q (fun i => ((s i).toNat : ℤ)) = binarySecret q s := by
  funext i
  cases s i <;> simp [ternarySecret, binarySecret]

/-- A ternary secret of dimension `n` has `ternaryWeight s ≤ n`. -/
theorem ternaryWeight_le {n : ℕ} {s : Fin n → ℤ} (hs : IsTernarySecret s) :
    ternaryWeight s ≤ n :=
  calc ternaryWeight s
      ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
        have := abs_le.mp (hs i)
        omega
    _ = n := by simp

/-! ### 2. Parallel GINX Ternary Blind Rotation -/

/-- Paired RGSW bootstrapping key for a ternary secret `s ∈ {-1, 0, 1}^n`, encrypting the
positive indicator `decide (s i = 1)` and negative indicator `decide (s i = -1)`. -/
@[ext]
structure TernaryBootKey (d q ℓ n : ℕ) where
  /-- RGSW encryptions of `decide (s i = 1)`. -/
  pos : Fin n → RGSWCiphertext d q ℓ
  /-- RGSW encryptions of `decide (s i = -1)`. -/
  neg : Fin n → RGSWCiphertext d q ℓ

/-- Validity predicate for a ternary bootstrapping key, reusing `TFHE.IsBootstrappingKey` for
both indicator vectors. -/
@[expose] def IsTernaryBootKey {d q ℓ n : ℕ} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s : Fin n → ℤ) (bk : TernaryBootKey d q ℓ n)
    (ePos0 ePos1 eNeg0 eNeg1 : Fin n → Fin ℓ → Negacyclic ℤ d) : Prop :=
  IsBootstrappingKey b_g S (fun i => decide (s i = 1)) bk.pos ePos0 ePos1 ∧
    IsBootstrappingKey b_g S (fun i => decide (s i = -1)) bk.neg eNeg0 eNeg1

/-- Materialized parallel two-external-product GINX step: evaluates
`acc + (bkPos ⊡ (X^{a_i} - 1) · acc) + (bkNeg ⊡ (X^{-a_i} - 1) · acc)` with both differences and
the output materialized via `RLWE.materializeCiphertext`. -/
@[expose] def ternaryStep {d q ℓ : ℕ} (b_g : ℕ)
    (bkPos bkNeg : RGSWCiphertext d q ℓ) (a_i : ZMod (2 * d))
    (acc : Ciphertext d q) : Ciphertext d q :=
  let diffPos := materializeCiphertext (acc.mulConst (negacyclicMonomial a_i.val) - acc)
  let diffNeg := materializeCiphertext (acc.mulConst (negacyclicMonomial (-a_i).val) - acc)
  materializeCiphertext
    (acc + rgswExternalProduct b_g ℓ bkPos diffPos + rgswExternalProduct b_g ℓ bkNeg diffNeg)

/-- `n`-step parallel GINX ternary blind rotation, folding `ternaryStep` over `Fin n` from the
materialized initial accumulator `⟨0, X^{-b} * tv⟩`. -/
@[expose] def ternaryBlindRotate {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : TernaryBootKey d q ℓ n) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : Ciphertext d q :=
  Fin.foldl n
    (fun acc i => ternaryStep b_g (bk.pos i) (bk.neg i) (a i) acc)
    (materializeCiphertext ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩)

/-- Single-step phase and additive noise bound for `ternaryStep`: rotates `acc.phase S` by
`X^{a_i}`, `X^{-a_i}`, or `1` according to `si = 1`, `si = -1`, or otherwise, with noise bounded
by `4 * ℓ * d * (2 ^ b_g - 1) * B_rgsw`. -/
theorem ternaryStep_phase {d q ℓ : ℕ} [NeZero q]
    (b_g B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g)) (S : Negacyclic (ZMod q) d) (si : ℤ)
    (bkPos bkNeg : RGSWCiphertext d q ℓ)
    (eP0 eP1 eN0 eN1 : Fin ℓ → Negacyclic ℤ d)
    (hP : IsRGSW b_g S (if decide (si = 1) then 1 else 0) bkPos eP0 eP1)
    (hN : IsRGSW b_g S (if decide (si = -1) then 1 else 0) bkNeg eN0 eN1)
    (hbd : (∀ j i, |(eP0 j).coeffs i| ≤ B_rgsw) ∧ (∀ j i, |(eP1 j).coeffs i| ≤ B_rgsw) ∧
      (∀ j i, |(eN0 j).coeffs i| ≤ B_rgsw) ∧ (∀ j i, |(eN1 j).coeffs i| ≤ B_rgsw))
    (a_i : ZMod (2 * d)) (acc : Ciphertext d q) :
    ∃ e_step : Negacyclic ℤ d,
      (ternaryStep b_g bkPos bkNeg a_i acc).phase S =
        (if si = 1 then negacyclicMonomial a_i.val * acc.phase S
         else if si = -1 then negacyclicMonomial (-a_i).val * acc.phase S
         else acc.phase S) + castPoly e_step ∧
      ∀ i : Fin d, |e_step.coeffs i| ≤ 4 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw := by
  let dP := acc.mulConst (negacyclicMonomial a_i.val) - acc
  let dN := acc.mulConst (negacyclicMonomial (-a_i).val) - acc
  refine ⟨rgswExtNoise b_g ℓ dP eP0 eP1 + rgswExtNoise b_g ℓ dN eN0 eN1, ?_, fun i => ?_⟩
  · simp only [ternaryStep, materializeCiphertext_eq, Ciphertext.phase_add]
    rw [phase_rgswExternalProduct b_g ℓ hq S _ bkPos eP0 eP1 hP dP,
      phase_rgswExternalProduct b_g ℓ hq S _ bkNeg eN0 eN1 hN dN]
    have hdP : dP.phase S = negacyclicMonomial a_i.val * acc.phase S - acc.phase S := by
      simp only [dP, Ciphertext.phase_sub, Ciphertext.phase_mulConst]
    have hdN : dN.phase S = negacyclicMonomial (-a_i).val * acc.phase S - acc.phase S := by
      simp only [dN, Ciphertext.phase_sub, Ciphertext.phase_mulConst]
    rw [hdP, hdN]
    by_cases h1 : si = 1
    · simp only [h1, show (1 : ℤ) ≠ -1 by decide, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, map_add, one_mul, zero_mul]
      ring
    · by_cases hm1 : si = -1
      · simp only [hm1, show (-1 : ℤ) ≠ 1 by decide, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, map_add, one_mul, zero_mul]
        ring
      · simp only [h1, hm1, decide_false, Bool.false_eq_true, ↓reduceIte, map_add, zero_mul]
        ring
  · have hp := abs_rgswExtNoise_le b_g ℓ B_rgsw dP eP0 eP1 hbd.1 hbd.2.1 i
    have hn := abs_rgswExtNoise_le b_g ℓ B_rgsw dN eN0 eN1 hbd.2.2.1 hbd.2.2.2 i
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    linarith [abs_add_le (rgswExtNoise b_g ℓ dP eP0 eP1 |>.coeffs i)
      (rgswExtNoise b_g ℓ dN eN0 eN1 |>.coeffs i)]

private theorem ternaryStep_rotate {d q : ℕ} [NeZero d] (si : ℤ) (hsi : |si| ≤ 1)
    (a_i x : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    (if si = 1 then negacyclicMonomial a_i.val * (negacyclicMonomial (2 * d - x.val) * tv)
     else if si = -1 then negacyclicMonomial (-a_i).val * (negacyclicMonomial (2 * d - x.val) * tv)
     else negacyclicMonomial (2 * d - x.val) * tv) =
      negacyclicMonomial (2 * d - (x - (si : ZMod (2 * d)) * a_i).val) * tv := by
  have htri : si = -1 ∨ si = 0 ∨ si = 1 := by
    have := abs_le.mp hsi
    omega
  rcases htri with rfl | rfl | rfl
  · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, ← mul_assoc, negacyclicMonomial_step_exp,
      Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
  · simp only [show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide, ↓reduceIte,
      Int.cast_zero, zero_mul, sub_zero]
  · simp only [↓reduceIte, ← mul_assoc, negacyclicMonomial_step_exp, Int.cast_one, one_mul]

/-- Exact phase and additive noise bound for `ternaryBlindRotate`: produces noise bounded by
`n * (4 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)` (`hq_g` guarded on `n ≠ 0 →`). -/
theorem ternaryBlindRotate_phase {d q ℓ n : ℕ} [NeZero q]
    (b_g B_rgsw : ℕ) (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s : Fin n → ℤ) (hs : IsTernarySecret s)
    (bk : TernaryBootKey d q ℓ n) (eP0 eP1 eN0 eN1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTernaryBootKey b_g S s bk eP0 eP1 eN0 eN1)
    (hbd : (∀ k j i, |(eP0 k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(eP1 k j).coeffs i| ≤ B_rgsw) ∧
      (∀ k j i, |(eN0 k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(eN1 k j).coeffs i| ≤ B_rgsw))
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    ∃ e_br : Negacyclic ℤ d,
      (ternaryBlindRotate b_g bk a b tv).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ ternarySecret (2 * d) s).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ n * (4 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, Negacyclic.ext (funext fun i => i.elim0), fun i => i.elim0⟩
  have : NeZero d := ⟨hd.ne'⟩
  induction n with
  | zero =>
    refine ⟨0, ?_, fun _ => by simp⟩
    simp only [ternaryBlindRotate, Fin.foldl_zero, materializeCiphertext_eq, Ciphertext.phase,
      zero_mul, sub_zero, dotProduct, Fin.sum_univ_zero, map_zero, add_zero]
  | succ k ih =>
    let bk' : TernaryBootKey d q ℓ k := ⟨Fin.init bk.pos, Fin.init bk.neg⟩
    obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih (fun _ => hq_g (Nat.succ_ne_zero k)) (Fin.init s)
      (fun r => hs r.castSucc) bk' (Fin.init eP0) (Fin.init eP1) (Fin.init eN0) (Fin.init eN1)
      ⟨fun r => hbk.1 r.castSucc, fun r => hbk.2 r.castSucc⟩
      ⟨fun r => hbd.1 r.castSucc, fun r => hbd.2.1 r.castSucc,
        fun r => hbd.2.2.1 r.castSucc, fun r => hbd.2.2.2 r.castSucc⟩ (Fin.init a)
    set acc := ternaryBlindRotate b_g bk' (Fin.init a) b tv
    let last := Fin.last k
    obtain ⟨e_step, hstep_ph, hstep_bd⟩ := ternaryStep_phase b_g B_rgsw (hq_g (Nat.succ_ne_zero k))
      S (s last) (bk.pos last) (bk.neg last) (eP0 last) (eP1 last) (eN0 last) (eN1 last)
      (hbk.1 last) (hbk.2 last) ⟨hbd.1 last, hbd.2.1 last, hbd.2.2.1 last, hbd.2.2.2 last⟩
      (a last) acc
    let e_rot : Negacyclic ℤ d :=
      if s last = 1 then negacyclicMonomial (a last).val * e_prev
      else if s last = -1 then negacyclicMonomial (-a last).val * e_prev else e_prev
    have hdot : b - a ⬝ᵥ ternarySecret (2 * d) s =
        (b - Fin.init a ⬝ᵥ ternarySecret (2 * d) (Fin.init s)) -
          (s last : ZMod (2 * d)) * a last := by
      simp only [dotProduct, Fin.sum_univ_castSucc, Fin.init, ternarySecret, last]
      ring
    refine ⟨e_rot + e_step, ?_, fun i => ?_⟩
    · rw [show ternaryBlindRotate b_g bk a b tv =
          ternaryStep b_g (bk.pos last) (bk.neg last) (a last) acc from Fin.foldl_succ_last _ _,
        hstep_ph, hprev_ph, hdot, map_add, ← add_assoc,
        ← ternaryStep_rotate (s last) (hs last) (a last) _ tv]
      split_ifs with h1 h2
      · simp only [e_rot, h1, ↓reduceIte, mul_add, map_mul, mapPoly_negacyclicMonomial, add_assoc]
      · simp only [e_rot, h2, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, mul_add, map_mul,
          mapPoly_negacyclicMonomial, add_assoc]
      · simp only [e_rot, h1, h2, ↓reduceIte, add_assoc]
    · have hbase : |e_rot.coeffs i| ≤ (k : ℤ) * (4 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
        dsimp only [e_rot]
        split_ifs
        · exact abs_negacyclicMonomial_mul_le _ hprev_bd i
        · exact abs_negacyclicMonomial_mul_le _ hprev_bd i
        · exact hprev_bd i
      rw [Negacyclic.coeffs_add, Pi.add_apply]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [abs_add_le (e_rot.coeffs i) (e_step.coeffs i), hbase, hstep_bd i]

/-! ### 3. End-to-End Ternary Programmable Bootstrapping (`ternaryPBS`) -/

/-- Worst-case `ℓ_∞` output noise bound for `ternaryPBS`: twice the blind-rotation term of binary
`TFHE.pbsNoiseBound` plus the unchanged `lweKeySwitch` term. -/
@[expose] def ternaryPBSNoiseBound (n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) : ℕ :=
  n * (4 * ℓ * d * (2 ^ b_g - 1) * B_rgsw) + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks

/-- End-to-end ternary-secret TFHE programmable bootstrapping: mod-switches `ct_in` to `2 * d`,
runs `ternaryBlindRotate` on `testPoly f`, extracts coefficient `0`, and materializes the
`lweKeySwitch` output. Works for all moduli `q > 0` (including even and power-of-two moduli). -/
@[expose] def ternaryPBS {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : TernaryBootKey d q ℓ n) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : LWECiphertext n q) : LWECiphertext n q :=
  let ct_ms := lweModSwitch (2 * d) ct_in
  let acc := ternaryBlindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  materializeLWECt (lweKeySwitch b_ks ksk (sampleExtract acc))

/-- Raw phase and noise bound for `ternaryPBS` (no `Odd q` requirement; `hq_g`, `hq_ks`, `hksk`,
and `he_ksk` guarded on `n ≠ 0 →`). -/
theorem ternaryPBS_phase {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s : Fin n → ℤ) (hs : IsTernarySecret s)
    (bk : TernaryBootKey d q ℓ n) (eP0 eP1 eN0 eN1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTernaryBootKey b_g S s bk eP0 eP1 eN0 eN1)
    (hbd : (∀ k j i, |(eP0 k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(eP1 k j).coeffs i| ≤ B_rgsw) ∧
      (∀ k j i, |(eN0 k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(eN1 k j).coeffs i| ≤ B_rgsw))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : n ≠ 0 → IsLWEKeySwitchKey b_ks (ternarySecret q s) S.coeffs ksk e_ksk)
    (he_ksk : n ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct_in.phase (ternarySecret q s) = (μ_q : ZMod q)) :
    ∃ (μ_ms e_out : ℤ),
      (lweModSwitch (2 * d) ct_in).phase (ternarySecret (2 * d) s) = (μ_ms : ZMod (2 * d)) ∧
      |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤ (1 + (ternaryWeight s : ℚ)) / 2 ∧
      (ternaryPBS b_g b_ks bk ksk f ct_in).phase (ternarySecret q s) =
        f (μ_ms : ZMod (2 * d)) + (e_out : ZMod q) ∧
      |e_out| ≤ (ternaryPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_int_error_le (NeZero.pos q) s ct_in μ_q hct
  set ct_ms := lweModSwitch (2 * d) ct_in
  set acc := ternaryBlindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  by_cases hn : n = 0
  · subst hn
    have hacc : acc = ⟨0, negacyclicMonomial (2 * d - (μ_ms : ZMod (2 * d)).val) * testPoly f⟩ := by
      have hb : ct_ms.body.val = (μ_ms : ZMod (2 * d)).val := by
        simpa [LWECiphertext.phase, dotProduct] using congrArg ZMod.val hms_ph
      simp only [acc, ternaryBlindRotate, Fin.foldl_zero, materializeCiphertext_eq, hb]
    have hdig (b : ℕ) : Radix.digit (2 ^ b_ks) 0 b = 0 := by
      induction b with
      | zero => simp [Radix.digit]
      | succ i ih => simp [Radix.digit, ih]
    refine ⟨μ_ms, 0, hms_ph,
      by simpa only [Nat.cast_mul, Nat.cast_ofNat, ternaryWeight] using hms_bd, ?_, by simp⟩
    simp only [ternaryPBS, materializeLWECt_eq, LWECiphertext.phase, lweKeySwitch_body,
      dotProduct, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change (sampleExtract acc).body -
      ∑ j : Fin d, ∑ r : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) ((sampleExtract acc).mask j).val r.val : ZMod q) *
          (ksk.entries j r).body = _
    rw [hacc]
    simp only [sampleExtract_body, sampleExtract_mask, Negacyclic.coeffs_zero, Pi.zero_apply,
      neg_zero, Int.cast_zero, add_zero]
    rw [Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => by
      split_ifs <;> simp [hdig], sub_zero]
    exact coeffs_zero_negacyclicMonomial_mul_testPoly f hf _
  · obtain ⟨e_br, hbr_ph, hbr_bd⟩ := ternaryBlindRotate_phase b_g B_rgsw hq_g S s hs bk eP0 eP1
      eN0 eN1 hbk hbd ct_ms.mask ct_ms.body (testPoly f)
    refine ⟨μ_ms, e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, hms_ph,
      by simpa only [Nat.cast_mul, Nat.cast_ofNat, ternaryWeight] using hms_bd, ?_, ?_⟩
    · simp only [ternaryPBS, materializeLWECt_eq]
      rw [phase_lweKeySwitch b_ks (hq_ks hn) (ternarySecret q s) S.coeffs ksk e_ksk (hksk hn),
        phase_sampleExtract, hbr_ph, Negacyclic.coeffs_add, Pi.add_apply,
        coeffs_zero_negacyclicMonomial_mul_testPoly f hf, ← LWECiphertext.phase,
        show ct_ms.phase (ternarySecret (2 * d) s) = (μ_ms : ZMod (2 * d)) from hms_ph,
        coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub]
      ring
    · have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk (he_ksk hn)
      simp only [ternaryPBSNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hks_bd ⊢
      linarith [abs_sub (e_br.coeffs 0) (lweKSNoise b_ks (sampleExtract acc).mask e_ksk), hbr_bd 0]

/-- End-to-end correctness of `ternaryPBS` under wrapped mod-`2 * d` input tolerance `tol` and
flatness radius `tol + (1 + ternaryWeight s) / 2` (no `Odd q` requirement; `hq_g`, `hq_ks`, `hksk`,
and `he_ksk` guarded on `n ≠ 0 →`). -/
theorem ternaryPBS_correct {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s : Fin n → ℤ) (hs : IsTernarySecret s)
    (bk : TernaryBootKey d q ℓ n) (eP0 eP1 eN0 eN1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTernaryBootKey b_g S s bk eP0 eP1 eN0 eN1)
    (hbd : (∀ k j i, |(eP0 k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(eP1 k j).coeffs i| ≤ B_rgsw) ∧
      (∀ k j i, |(eN0 k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(eN1 k j).coeffs i| ≤ B_rgsw))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : n ≠ 0 → IsLWEKeySwitchKey b_ks (ternarySecret q s) S.coeffs ksk e_ksk)
    (he_ksk : n ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (ternarySecret q s) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (ternaryWeight s : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (ternaryPBS b_g b_ks bk ksk f ct_in).phase (ternarySecret q s) = f m + (e_out : ZMod q) ∧
      |e_out| ≤ (ternaryPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  obtain ⟨μ_ms, e_out, _, hms_bd, hph, hbound⟩ := ternaryPBS_phase b_g b_ks B_rgsw B_lweks hq_g
    hq_ks S s hs bk eP0 eP1 eN0 eN1 hbk hbd ksk e_ksk hksk he_ksk f hf ct_in μ_q hct
  obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms m ((2 * d : ℚ) / q * μ_q) tol
    ((1 + (ternaryWeight s : ℚ)) / 2)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htol)
  exact ⟨e_out, by rwa [hwrap, hflat δ hδ] at hph, hbound⟩

/-- End-to-end `ZMod.modulusSwitch p` decoding correctness for `ternaryPBS` (no `Odd q`
requirement; premises guarded on `p ≠ 1 →` with `hq_g`, `hq_ks`, `hksk`, and `he_ksk` further
guarded on `n ≠ 0 →`, deriving `NeZero q` from `hbudget`). -/
theorem ternaryPBS_decode_correct {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s : Fin n → ℤ) (hs : p ≠ 1 → IsTernarySecret s)
    (bk : TernaryBootKey d q ℓ n) (eP0 eP1 eN0 eN1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : p ≠ 1 → IsTernaryBootKey b_g S s bk eP0 eP1 eN0 eN1)
    (hbd : p ≠ 1 →
      (∀ k j i, |(eP0 k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(eP1 k j).coeffs i| ≤ B_rgsw) ∧
      (∀ k j i, |(eN0 k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(eN1 k j).coeffs i| ≤ B_rgsw))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : p ≠ 1 → n ≠ 0 → IsLWEKeySwitchKey b_ks (ternarySecret q s) S.coeffs ksk e_ksk)
    (he_ksk : p ≠ 1 → n ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : p ≠ 1 → IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : p ≠ 1 → ct_in.phase (ternarySecret q s) = (μ_q : ZMod q))
    (htol : p ≠ 1 → ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : p ≠ 1 → ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (ternaryWeight s : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : p ≠ 1 → f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : p ≠ 1 →
      2 * p * ternaryPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p ((ternaryPBS b_g b_ks bk ksk f ct_in).phase (ternarySecret q s)) =
      outMsg := by
  by_cases hp1 : p = 1
  · subst hp1
    exact Subsingleton.elim _ _
  have : NeZero q := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (hbudget hp1))⟩
  obtain ⟨e_out, hph, hbound⟩ := ternaryPBS_correct b_g b_ks B_rgsw B_lweks (hq_g hp1)
    (hq_ks hp1) S s (hs hp1) bk eP0 eP1 eN0 eN1 (hbk hp1) (hbd hp1) ksk e_ksk (hksk hp1)
    (he_ksk hp1) f (hf hp1) ct_in m μ_q tol (hct hp1) (htol hp1) (hflat hp1)
  rw [hph, hfm hp1, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbound (hbudget hp1)

/-- When the negative bootstrapping key is identically zero, `ternaryPBS` recovers binary
`TFHE.pbs` exactly. -/
theorem ternaryPBS_of_binary_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bkPos : Fin n → RGSWCiphertext d q ℓ)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (f : ZMod (2 * d) → ZMod q)
    (ct_in : LWECiphertext n q) :
    ternaryPBS b_g b_ks ⟨bkPos, fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩⟩ ksk f ct_in =
      pbs b_g b_ks bkPos ksk f ct_in := by
  have hzero (ct : Ciphertext d q) :
      rgswExternalProduct b_g ℓ ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩ ct = ⟨0, 0⟩ := by
    ext <;> simp [rgswExternalProduct_eq]
  have hstep (i : Fin n) (acc : Ciphertext d q) :
      ternaryStep b_g (bkPos i) ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
          ((lweModSwitch (2 * d) ct_in).mask i) acc =
        rgswCMux b_g ℓ (bkPos i) acc
          (acc.mulConst (negacyclicMonomial ((lweModSwitch (2 * d) ct_in).mask i).val)) := by
    ext <;> simp [ternaryStep, materializeCiphertext_eq, hzero, rgswCMux_eq]
  have hbr : ternaryBlindRotate b_g ⟨bkPos, fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩⟩
      (lweModSwitch (2 * d) ct_in).mask (lweModSwitch (2 * d) ct_in).body (testPoly f) =
      blindRotate b_g bkPos (lweModSwitch (2 * d) ct_in).mask
        (lweModSwitch (2 * d) ct_in).body (testPoly f) := by
    simp only [ternaryBlindRotate, blindRotate_eq, materializeCiphertext_eq, hstep]
  simp only [ternaryPBS, materializeLWECt_eq, hbr, pbs_eq]

/-! ### 4. Witnesses -/

-- Witness W1: mixed ternary secret `s = ![1, -1, 0]` (`ternaryWeight = 2`), power-of-two modulus
-- `q = 2 ^ 16` (`¬ Odd q`), `d = 8, n = 3, p = 4, b_g = b_ks = 2, ℓ = ℓ_ks = 8`, non-constant `S`,
-- nonzero BK/KSK errors, `mask = ![20480, 24576, 28672]` and `body = -20481` (switching to
-- `[5, 6, 7]` and `11`, actively exercising both `+a_i` and `-a_i` rotations), negative centered
-- phase `μ_q = -16385` (`m = 12, k_wrap = -1`), directly instantiating `ternaryPBS_decode_correct`.
private example :
    let q := 2 ^ 16
    let s : Fin 3 → ℤ := ![1, -1, 0]
    let S : Negacyclic (ZMod q) 8 := castPoly (Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, 0, 0])
    let err : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, -1, 1, 0, 0, 0, 0, 0]
    let msk : Negacyclic (ZMod q) 8 := Negacyclic.ofCoeffs ![3, 5, 7, 11, 0, 0, 0, 0]
    let bk : TernaryBootKey 8 q 8 3 :=
      ⟨fun i => rgswEncrypt 2 S (if decide (s i = 1) then 1 else 0)
          (fun _ => msk) (fun _ => msk) (fun _ => err) (fun _ => err),
       fun i => rgswEncrypt 2 S (if decide (s i = -1) then 1 else 0)
          (fun _ => msk) (fun _ => msk) (fun _ => err) (fun _ => err)⟩
    let ksk : LWEKeySwitchKey 8 3 q 8 := ⟨fun j r =>
      ⟨![7, 11, 13], (![7, 11, 13] : Fin 3 → ZMod q) ⬝ᵥ ternarySecret q s +
        (2 ^ (r.val * 2) : ZMod q) * S.coeffs j + 1⟩⟩
    let f : ZMod (2 * 8) → ZMod q :=
      fun x => ((if x.val < 8 then (1 : ℤ) else -1) : ZMod q) * ((q / 4 : ℕ) : ZMod q)
    let ct_in : LWECiphertext 3 q := ⟨![20480, 24576, 28672], -20481⟩
    ¬ Odd q ∧
      ternaryWeight s = 2 ∧
      ZMod.modulusSwitch 4 ((ternaryPBS 2 2 bk ksk f ct_in).phase (ternarySecret q s)) = 3 := by
  intro q s S err msk bk ksk f ct_in
  have hs : IsTernarySecret s := fun i => by fin_cases i <;> decide
  have herr : ∀ (_ : Fin 3) (_ : Fin 8) (i : Fin 8), |err.coeffs i| ≤ (1 : ℕ) :=
    fun _ _ i => by fin_cases i <;> decide
  have hbk : IsTernaryBootKey 2 S s bk (fun _ _ => err) (fun _ _ => err)
      (fun _ _ => err) (fun _ _ => err) :=
    ⟨fun _ => isRGSW_rgswEncrypt 2 S _ _ _ _ _, fun _ => isRGSW_rgswEncrypt 2 S _ _ _ _ _⟩
  have hksk : IsLWEKeySwitchKey 2 (ternarySecret q s) S.coeffs ksk (fun _ _ => 1) :=
    fun j r => by
      simp only [ksk, LWECiphertext.phase]
      ring
  have hf : IsNegacyclicLUT 8 q f := by
    dsimp only [IsNegacyclicLUT]
    decide
  have hct : ct_in.phase (ternarySecret q s) = ((-16385 : ℤ) : ZMod q) := by
    simp only [ct_in, LWECiphertext.phase, ternarySecret, s, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num [q]
  have htol : ∃ k_wrap : ℤ,
      |(2 * (8 : ℕ) : ℚ) / q * (-16385 : ℤ) -
        (((12 : ZMod 16).val : ℚ) + (k_wrap : ℚ) * (2 * (8 : ℕ) : ℚ))| ≤ (1 / 2 : ℚ) := by
    refine ⟨-1, ?_⟩
    rw [show ((12 : ZMod 16).val : ℕ) = 12 from rfl]
    norm_num [q]
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 / 2 : ℚ) + (1 + (ternaryWeight s : ℚ)) / 2 →
      f ((12 : ZMod 16) + (δ : ZMod 16)) = f 12 := by
    intro δ hδ
    have hw : ternaryWeight s = 2 := by decide
    rw [hw] at hδ
    have h1 : (-3 : ℤ) < δ := by
      exact_mod_cast (by linarith [(abs_le.mp hδ).1] : (-3 : ℚ) < δ)
    have h2 : δ < 3 := by
      exact_mod_cast (by linarith [(abs_le.mp hδ).2] : (δ : ℚ) < 3)
    have hd : δ = -2 ∨ δ = -1 ∨ δ = 0 ∨ δ = 1 ∨ δ = 2 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun ⟨t, ht⟩ => by omega, by decide,
    ternaryPBS_decode_correct (p := 4) 2 2 1 1 (fun _ _ => by decide) (fun _ _ => by decide) S s
      (fun _ => hs) bk _ _ _ _ (fun _ => hbk) (fun _ => ⟨herr, herr, herr, herr⟩) ksk _
      (fun _ _ => hksk) (fun _ _ _ _ => by decide) f (fun _ => hf) ct_in 12 (-16385) (1 / 2) 3
      (fun _ => hct) (fun _ => htol) (fun _ => hflat) (fun _ => by decide) (fun _ => by decide)⟩

-- Witness W2: boundary cases — `n = 0` with `b_g = ℓ = b_ks = ℓ_ks = 0` (`hq_g`, `hq_ks`, `hksk`,
-- and `he_ksk` unrequired), `p = 1` at `q = 1` with unbounded keys, and binary embedding
-- recovering `TFHE.pbs` and `TFHE.binarySecret`.
private example (bk₀ : TernaryBootKey 4 16 0 0) (ksk₀ : LWEKeySwitchKey 4 0 16 0)
    (f₀ : ZMod 8 → ZMod 16)
    (bk_p1 : TernaryBootKey 4 1 0 2) (ksk_p1 : LWEKeySwitchKey 4 2 1 0)
    (f_p1 : ZMod 8 → ZMod 1) (ct_p1 : LWECiphertext 2 1) (s_p1 : Fin 2 → ℤ) (outMsg : ZMod 1)
    (bkPos : Fin 2 → RGSWCiphertext 4 16 4) (ksk₁ : LWEKeySwitchKey 4 2 16 4)
    (ct₁ : LWECiphertext 2 16) (sb : Fin 2 → Bool) :
    (Negacyclic (ZMod 16) 4 → ∀ (ct₀ : LWECiphertext 0 16),
      IsNegacyclicLUT 4 16 f₀ →
      ∃ (μ_ms e_out : ℤ),
        (lweModSwitch 8 ct₀).phase (ternarySecret 8 Fin.elim0) = (μ_ms : ZMod 8) ∧
        (ternaryPBS 0 0 bk₀ ksk₀ f₀ ct₀).phase (ternarySecret 16 Fin.elim0) =
          f₀ (μ_ms : ZMod 8) + (e_out : ZMod 16) ∧
        |e_out| ≤ (ternaryPBSNoiseBound 0 4 0 0 0 0 0 0 : ℕ)) ∧
    ZMod.modulusSwitch 1 ((ternaryPBS 0 0 bk_p1 ksk_p1 f_p1 ct_p1).phase (ternarySecret 1 s_p1)) =
      outMsg ∧
    ternaryPBS 2 2 ⟨bkPos, fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩⟩ ksk₁ f₀ ct₁ =
      pbs 2 2 bkPos ksk₁ f₀ ct₁ ∧
    ternarySecret 16 (fun i => ((sb i).toNat : ℤ)) = binarySecret 16 sb := by
  refine ⟨?_,
    ternaryPBS_decode_correct (p := 1) 0 0 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) 0
      s_p1 (fun h => (h rfl).elim) bk_p1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) ksk_p1 (fun _ r => r.elim0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) f_p1 (fun h => (h rfl).elim) ct_p1 0 0 0
      outMsg (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim),
    ternaryPBS_of_binary_eq 2 2 bkPos ksk₁ f₀ ct₁,
    ternarySecret_of_binary 16 sb⟩
  intro S ct₀ hf₀
  obtain ⟨μ_ms, e_out, hms, _, hph, hbd⟩ := ternaryPBS_phase 0 0 0 0 (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) S Fin.elim0 (fun i => i.elim0) bk₀ (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    ksk₀ (fun _ r => r.elim0) (fun h => (h rfl).elim) (fun h => (h rfl).elim) f₀ hf₀
    ct₀ (ct₀.phase (ternarySecret 16 Fin.elim0)).val (by simp)
  exact ⟨μ_ms, e_out, hms, hph, hbd⟩

end Cslib.Crypto.RLWE.TFHE
