/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaise
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Crypto.Computational.RLWE.TFHE

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bidirectional CKKS ↔ TFHE Scheme Switching

Formalizes deterministic bidirectional scheme switching between packed CKKS ciphertexts over
`Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`, odd `q`, `h = 2 ^ m / 2`) and dimension-`2 ^ m` scalar
LWE/TFHE ciphertexts (`LWECiphertext`), yielding end-to-end slotwise non-polynomial lookup-table
(`LUT`) evaluation on packed CKKS ciphertexts:

1. **Arbitrary-index sample extraction (`sampleExtractAt`, `phase_sampleExtractAt`)**: extracts
   coefficient `r : Fin d` of an RLWE ciphertext into a dimension-`d` scalar LWE ciphertext under
   `S.coeffs` with zero added noise (skipping the monomial multiplication when `r = 0`).
2. **`CKKS → LWE` (`joinHalves`, `ckksToLWE`, `ckksToLWEError`, `ckksToLWE_phase_and_error_le`)**:
   applies `CKKS.slotToCoeff` to a pair `(ctLo, ctHi)` encoding real vectors `zLo, zHi : Fin h → ℝ`,
   converts the canonical-embedding error bound to a coefficient `ℓ_∞` bound via
   `CKKS.abs_coeffs_le_of_canonicalEmbed`, and extracts all `2 ^ m` LWE ciphertexts via
   `sampleExtractAt`.
3. **`LWE → CKKS` (`lweToCKKSHalf`, `lweToCKKS`, `ckksKsNoise`, `lweToCKKSError`,
   `lweToCKKSHalf_phase_and_error_le`, `lweToCKKS_phase_and_error_le`)**: packs `2 ^ m` scalar LWE
   ciphertexts into one RLWE ciphertext via `InspiRING.preprocessPack` and `InspiRING.pack` (for
   odd `q`, with only two automorphism keys), then applies `CKKS.coeffToSlotHalf` for `hi = false`
   and `hi = true` to place the scaled LWE phases into CKKS slots.
4. **Slotwise LUT evaluation (`lweEvalLUT`, `brNoiseBound`, `lweEvalLUT_phase_and_error_le`,
   `ckksEvalLUT`, `ckksEvalLUT_phase_and_error_le`)**: composes `ckksToLWE`, single-ciphertext
   `lweEvalLUT` (`lweKeySwitch` → `lweModSwitch (2 * d)` → `blindRotate` → `sampleExtract`,
   returning directly under `S.coeffs` without a round-trip LWE key switch), and `lweToCKKS` for
   any negacyclic LUT `f` (background: [ChenDaiKimSong2021], [CheonHanKimKimSong2018],
   [CheonKimKimSong2017], [ChillottiGamaGeorgievaIzabachene2016]).

## Scope

This module proves deterministic algebraic identities and worst-case `ℓ_∞` / canonical-embedding
error bounds for bidirectional CKKS ↔ TFHE scheme switching and slotwise negacyclic LUT
evaluation. `lweToCKKS` uses `InspiRING.Pack`, requiring `1 ≤ m` and `Odd q` so that `2 ^ m` is
invertible modulo `q` (with only two automorphism keys). `ckksEvalLUT` evaluates any negacyclic
LUT `f`; full-domain non-negacyclic LUTs, rescaling between stages, BSGS hoisting, security
reductions, and runtime certificates are outside scope. This complements
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean` (CKKS-internal transforms),
`CslibFrontier/Crypto/Computational/RLWE/TFHE.lean` (LWE-to-LWE PBS), and
`CslibFrontier/Crypto/Computational/RLWE/InspiRING/Pack.lean` (LWE-to-RLWE packing alone).
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SchemeSwitch.sampleExtractAt`: extract coefficient `r : Fin d` of an RLWE
  ciphertext as a scalar LWE ciphertext under `S.coeffs`.
* `Cslib.Crypto.RLWE.SchemeSwitch.joinHalves`: assemble lower and upper real slot halves into a
  polynomial in `Negacyclic ℝ (2 ^ m)`.
* `Cslib.Crypto.RLWE.SchemeSwitch.ckksKsNoise`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksToLWEError`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSError`,
  `Cslib.Crypto.RLWE.SchemeSwitch.brNoiseBound`: closed-form noise and canonical-embedding error
  bounds across switching stages.
* `Cslib.Crypto.RLWE.SchemeSwitch.ckksToLWE`: switch `(ctLo, ctHi)` into `2 ^ m` scalar LWE
  ciphertexts via `CKKS.slotToCoeff` and `sampleExtractAt`.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSHalf`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKS`: pack `2 ^ m` scalar LWE ciphertexts via
  `InspiRING.pack` and apply `CKKS.coeffToSlotHalf` for one or both halves.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweEvalLUT`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksEvalLUT`: single-ciphertext LWE LUT evaluation under
  `S.coeffs` and end-to-end slotwise CKKS LUT evaluation.

## Main results

* `Cslib.Crypto.RLWE.SchemeSwitch.phase_sampleExtractAt`: exact zero-noise phase identity for
  `sampleExtractAt`.
* `Cslib.Crypto.RLWE.SchemeSwitch.ckksToLWE_phase_and_error_le`: coefficientwise phase and `ℓ_∞`
  error bound for `ckksToLWE` via `CKKS.canonicalEmbedReal_eq_slotToCoeff` and
  `CKKS.abs_coeffs_le_of_canonicalEmbed`.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSHalf_phase_and_error_le`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKS_phase_and_error_le`: canonical-embedding phase and
  error bounds for `lweToCKKSHalf` and `lweToCKKS` for odd `q` and `1 ≤ m`.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweEvalLUT_phase_and_error_le`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksEvalLUT_phase_and_error_le`: end-to-end LUT correctness and
  error bounds for `lweEvalLUT` and `ckksEvalLUT` under slotwise flatness hypotheses.

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.RLWE.SchemeSwitch

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Crypto.RLWE.TFHE

/-! ### Private Helpers -/

private theorem neZero_of_odd {q : ℕ} (hq : Odd q) : NeZero q :=
  ⟨by rcases hq with ⟨k, rfl⟩; omega⟩

private theorem coeffs_zero_negacyclicMonomial_mul_eq {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (r : Fin d) (p : Negacyclic R d) :
    (negacyclicMonomial (2 * d - r.val) * p).coeffs 0 = p.coeffs r := by
  conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial p, Finset.mul_sum]
  rw [Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_eq_single r]
  · simp only [mul_smul_comm, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      negacyclicMonomial_eq_pow, ← pow_add,
      show 2 * d - r.val + r.val = 2 * d by omega, negacyclicX_pow_two_mul_d,
      Negacyclic.coeffs_one, Fin.val_zero, ↓reduceIte, mul_one]
  · intro j _ hjr
    simp only [mul_smul_comm, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      ← negacyclicMonomial_add, coeffs_negacyclicMonomial]
    have hne : (2 * d - r.val + j.val) % d ≠ 0 := by
      intro hmod
      rcases Nat.dvd_of_mod_eq_zero hmod with ⟨c, hc⟩
      have hr : r.val < d := r.isLt
      have hj : j.val < d := j.isLt
      have hlo : d < 2 * d - r.val + j.val := by omega
      have hhi : 2 * d - r.val + j.val < 3 * d := by omega
      have hc2 : c = 2 := by nlinarith
      subst hc2
      exact hjr (Fin.ext (by omega))
    simp only [Fin.val_zero, hne, ↓reduceIte, mul_zero]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private theorem norm_mulVec_sub_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v w : Fin n → ℂ) {ε : ℝ} (hM : ∀ j i, ‖M j i‖ = 1) (hvw : ∀ i, ‖v i - w i‖ ≤ ε)
    (j : Fin n) :
    ‖M.mulVec v j - M.mulVec w j‖ ≤ (n : ℝ) * ε := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin n, (M j i * v i - M j i * w i)‖
      ≤ ∑ i : Fin n, ‖M j i * (v i - w i)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [mul_sub])
    _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, hM j i, one_mul]; exact hvw i
    _ = (n : ℝ) * ε := by simp

/-! ### 1. Arbitrary-Index Sample Extraction (`sampleExtractAt`) -/

/-- Extract coefficient `r : Fin d` of an RLWE ciphertext `ct` into a dimension-`d` scalar LWE
ciphertext under `S.coeffs`, skipping the monomial multiplication when `r = 0`. -/
@[expose] def sampleExtractAt {d q : ℕ} [NeZero d] (r : Fin d) (ct : Ciphertext d q) :
    LWECiphertext d q :=
  if r.val = 0 then sampleExtract ct
  else sampleExtract (ct.mulConst (negacyclicMonomial (2 * d - r.val)))

/-- Exact zero-noise phase identity for `sampleExtractAt`:
`(sampleExtractAt r ct).phase S.coeffs = (ct.phase S).coeffs r`. -/
theorem phase_sampleExtractAt {d q : ℕ} [NeZero d] (r : Fin d)
    (S : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    (sampleExtractAt r ct).phase S.coeffs = (ct.phase S).coeffs r := by
  unfold sampleExtractAt
  split_ifs with hr
  · rw [phase_sampleExtract]
    exact congrArg (ct.phase S).coeffs (Fin.ext hr.symm)
  · rw [phase_sampleExtract, Ciphertext.phase_mulConst, coeffs_zero_negacyclicMonomial_mul_eq]

/-! ### 2. `CKKS → LWE` Switching (`joinHalves`, `ckksToLWE`) -/

/-- Assemble lower and upper slot vectors `zLo, zHi : Fin (2 ^ m / 2) → ℝ` into a real negacyclic
polynomial in `Negacyclic ℝ (2 ^ m)` (`1 ≤ m`). -/
@[expose] def joinHalves {m : ℕ} (hm : 1 ≤ m) (zLo zHi : Fin (2 ^ m / 2) → ℝ) :
    Negacyclic ℝ (2 ^ m) :=
  Negacyclic.ofCoeffs fun r =>
    if hr : r.val < 2 ^ m / 2 then zLo ⟨r.val, hr⟩
    else zHi ⟨r.val - 2 ^ m / 2, by
      have h2 : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
      have := r.isLt
      omega⟩

private theorem halfCoeffs_joinHalves {m : ℕ} (hm : 1 ≤ m) (hi : Bool)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ) :
    halfCoeffs hi (joinHalves hm zLo zHi) =
      fun k => ((if hi then zHi k else zLo k : ℝ) : ℂ) := by
  funext k
  cases hi
  · simp only [halfCoeffs, joinHalves, Negacyclic.coeffs_ofCoeffs, Bool.false_eq_true,
      ↓reduceIte, zero_add, k.isLt, ↓reduceDIte]
  · have hnot : ¬ (2 ^ m / 2 + k.val < 2 ^ m / 2) := by omega
    simp only [halfCoeffs, joinHalves, Negacyclic.coeffs_ofCoeffs, ↓reduceIte, hnot, ↓reduceDIte,
      Nat.add_sub_cancel_left]

/-- Key-switching canonical-embedding noise bound for `CKKS.KeySwitchSpec` over `2 ^ m` slots. -/
@[expose] def ckksKsNoise (m : ℕ) (ks : KeySwitchSpec) : ℝ :=
  ((2 ^ m : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
    ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)

/-- Closed-form coefficientwise error bound for `ckksToLWE`. -/
@[expose] def ckksToLWEError (m : ℕ) (ks : KeySwitchSpec) (Δ : ℝ)
    (ε_diag ε_in B_lo B_hi B_errLo B_errHi : ℝ) : ℝ :=
  let h := ((2 ^ m / 2 : ℕ) : ℝ)
  let B_ks := ckksKsNoise m ks
  h * ε_diag * (B_lo + B_hi) +
    (|Δ| * h + h * ε_diag) * (B_errLo + B_errHi + 2 * B_ks) +
    |Δ| * (2 * h * ε_in)

/-- Switch a pair of packed CKKS ciphertexts `(ctLo, ctHi)` into `2 ^ m` scalar LWE ciphertexts
under `S.coeffs` via `CKKS.slotToCoeff` followed by `sampleExtractAt`. -/
@[expose] def ckksToLWE {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) : Fin (2 ^ m) → LWECiphertext (2 ^ m) q :=
  let ct := slotToCoeff b rotPow diagLo diagHi ctLo ctHi
  fun r => sampleExtractAt r ct

/-- **`ckksToLWE` phase and `ℓ_∞` error bound**: when `msgLo` and `msgHi` encode real slot vectors
`zLo, zHi` within `ε_in` in canonical embedding and `diagLo, diagHi` approximate
`Δ • slotToCoeffMat m {false, true}` within `ε_diag`, all `2 ^ m` extracted LWE ciphertexts share
one integer vector `v_out` whose `r`-th coefficient approximates
`Δ * (joinHalves hm zLo zHi).coeffs r` within `ckksToLWEError`. -/
theorem ckksToLWE_phase_and_error_le {m q : ℕ} (hm : 1 ≤ m) [NeZero q] (ks : KeySwitchSpec)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ : ℝ)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ)
    {ε_diag ε_in B_lo B_hi B_errLo B_errHi : ℝ}
    (happroxLo : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLo k) j -
        (Δ : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_diag)
    (happroxHi : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHi k) j -
        (Δ : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_diag)
    (ctLo ctHi : Ciphertext (2 ^ m) q) (msgLo errLo msgHi errHi : Negacyclic ℤ (2 ^ m))
    (hphLo : ctLo.phase s = castPoly (msgLo + errLo))
    (hphHi : ctHi.phase s = castPoly (msgHi + errHi))
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hBerrLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errLo j‖ ≤ B_errLo)
    (hBerrHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errHi j‖ ≤ B_errHi)
    (hencLo : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j - (zLo j : ℂ)‖ ≤ ε_in)
    (hencHi : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j - (zHi j : ℂ)‖ ≤ ε_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      ∀ r : Fin (2 ^ m),
        (ckksToLWE ks.b rotPow diagLo diagHi ctLo ctHi r).phase s.coeffs =
          (v_out.coeffs r : ZMod q) ∧
        |(v_out.coeffs r : ℝ) - Δ * (joinHalves hm zLo zHi).coeffs r| ≤
          ckksToLWEError m ks Δ ε_diag ε_in B_lo B_hi B_errLo B_errHi := by
  let hd := pow_ne_zero m two_ne_zero
  obtain ⟨v_out, hph, hbd⟩ := slotToCoeff_phase_and_error_le ks s rotPow hrk diagLo diagHi Δ
    happroxLo happroxHi ctLo ctHi msgLo errLo msgHi errHi hphLo hphHi hmsgLo hmsgHi hBerrLo hBerrHi
  let a_err : Negacyclic ℝ (2 ^ m) :=
    mapPoly (Int.castRingHom ℝ) v_out - Δ • joinHalves hm zLo zHi
  have hslot (j : Fin (2 ^ m / 2)) :
      ‖canonicalEmbedReal (2 ^ m) hd a_err j‖ ≤
        ckksToLWEError m ks Δ ε_diag ε_in B_lo B_hi B_errLo B_errHi := by
    have hlo_mv := norm_mulVec_sub_le (slotToCoeffMat m false) (embedInt hd msgLo)
      (fun k => (zLo k : ℂ)) (fun a b => by simp [slotToCoeffMat, norm_root]) hencLo j
    have hhi_mv := norm_mulVec_sub_le (slotToCoeffMat m true) (embedInt hd msgHi)
      (fun k => (zHi k : ℂ)) (fun a b => by simp [slotToCoeffMat, norm_root]) hencHi j
    have hcanon : canonicalEmbedReal (2 ^ m) hd (joinHalves hm zLo zHi) j =
        (slotToCoeffMat m false).mulVec (fun k => (zLo k : ℂ)) j +
          (slotToCoeffMat m true).mulVec (fun k => (zHi k : ℂ)) j := by
      have h := congrFun (canonicalEmbedReal_eq_slotToCoeff (joinHalves hm zLo zHi)) j
      simpa only [Pi.add_apply, halfCoeffs_joinHalves, Bool.false_eq_true, ↓reduceIte] using h
    have hdiff : canonicalEmbedReal (2 ^ m) hd a_err j =
        (embedInt hd v_out j - (Δ : ℂ) *
            ((slotToCoeffMat m false).mulVec (embedInt hd msgLo) +
              (slotToCoeffMat m true).mulVec (embedInt hd msgHi)) j) +
          (Δ : ℂ) *
            (((slotToCoeffMat m false).mulVec (embedInt hd msgLo) j -
                (slotToCoeffMat m false).mulVec (fun k => (zLo k : ℂ)) j) +
              ((slotToCoeffMat m true).mulVec (embedInt hd msgHi) j -
                (slotToCoeffMat m true).mulVec (fun k => (zHi k : ℂ)) j)) := by
      simp only [a_err, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
        ← embedInt_eq_canonicalEmbedReal, hcanon, Pi.add_apply]
      ring
    rw [hdiff]
    have htri := norm_add_le
      (embedInt hd v_out j - (Δ : ℂ) *
        ((slotToCoeffMat m false).mulVec (embedInt hd msgLo) +
          (slotToCoeffMat m true).mulVec (embedInt hd msgHi)) j)
      ((Δ : ℂ) *
        (((slotToCoeffMat m false).mulVec (embedInt hd msgLo) j -
            (slotToCoeffMat m false).mulVec (fun k => (zLo k : ℂ)) j) +
          ((slotToCoeffMat m true).mulVec (embedInt hd msgHi) j -
            (slotToCoeffMat m true).mulVec (fun k => (zHi k : ℂ)) j)))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    have hmv_sum := norm_add_le
      ((slotToCoeffMat m false).mulVec (embedInt hd msgLo) j -
        (slotToCoeffMat m false).mulVec (fun k => (zLo k : ℂ)) j)
      ((slotToCoeffMat m true).mulVec (embedInt hd msgHi) j -
        (slotToCoeffMat m true).mulVec (fun k => (zHi k : ℂ)) j)
    have hmul_le := mul_le_mul_of_nonneg_left (hmv_sum.trans (add_le_add hlo_mv hhi_mv))
      (abs_nonneg Δ)
    simp only [ckksToLWEError, ckksKsNoise] at hbd ⊢
    linarith [hbd j]
  refine ⟨v_out, fun r => ⟨?_, ?_⟩⟩
  · simp only [ckksToLWE, phase_sampleExtractAt, hph, coeffs_mapPoly, Int.coe_castRingHom]
  · simpa only [a_err, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, coeffs_mapPoly, eq_intCast] using
      abs_coeffs_le_of_canonicalEmbed hm a_err hslot r

/-! ### 3. `LWE → CKKS` Switching (`lweToCKKSHalf`, `lweToCKKS`) -/

/-- Closed-form canonical-embedding error bound for one half of `lweToCKKS` (`InspiRING.pack`
followed by `CKKS.coeffToSlotHalf`). -/
@[expose] def lweToCKKSError (m b_pk ℓ_pk B_pk : ℕ) (ks : KeySwitchSpec)
    (Δ ε_diag B_msg : ℝ) : ℝ :=
  let h := ((2 ^ m / 2 : ℕ) : ℝ)
  let B_ks := ckksKsNoise m ks
  let B_pack := ((2 ^ m : ℕ) : ℝ) * (InspiRING.packNoiseBound m b_pk ℓ_pk B_pk : ℝ)
  2 * (h * ε_diag * (((2 ^ m : ℕ) : ℝ) * B_msg) +
    (|Δ| * h + h * ε_diag) * (B_pack + B_ks)) + B_ks

/-- Pack `2 ^ m` scalar LWE ciphertexts via `InspiRING.pack` and apply `CKKS.coeffToSlotHalf`
using the chosen half-transform diagonals `diagPt`. -/
@[expose] def lweToCKKSHalf {m q ℓ_pk ℓ_c2s : ℕ} (b_pk b_c2s : ℕ)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let pre := InspiRING.preprocessPack b_pk (fun r => (cts r).mask) kb
  let packed := InspiRING.pack pre (fun r => (cts r).body)
  coeffToSlotHalf b_c2s rotPow ck diagPt packed

/-- Switch `2 ^ m` scalar LWE ciphertexts (under `s.coeffs`) into a pair of packed CKKS
ciphertexts `(ctLo, ctHi)` holding the lower and upper halves of the scaled LWE phases. -/
@[expose] def lweToCKKS {m q ℓ_pk ℓ_c2s : ℕ} (b_pk b_c2s : ℕ)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q × Ciphertext (2 ^ m) q :=
  (lweToCKKSHalf b_pk b_c2s kb rotPow ck diagLo cts,
   lweToCKKSHalf b_pk b_c2s kb rotPow ck diagHi cts)

/-- Canonical-embedding phase and error bound for one half of `lweToCKKS` (`1 ≤ m`, odd `q`;
`[NeZero q]` is derived from `hq_odd`). -/
theorem lweToCKKSHalf_phase_and_error_le {m q ℓ_pk : ℕ} (hi : Bool)
    (hm : 1 ≤ m) (hq_odd : Odd q) (b_pk B_pk : ℕ) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk) (e5 eNeg : Fin ℓ_pk → Negacyclic ℤ (2 ^ m))
    (hkb : InspiRING.IsKeyBundle b_pk s kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ (B_pk : ℤ))
    (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ (B_pk : ℤ))
    (ks : KeySwitchSpec)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (hck : ks.ValidConjKey (pow_ne_zero m two_ne_zero) s ck)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ : ℝ) {ε_diag B_msg : ℝ}
    (happrox : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j -
        (Δ : ℂ) * (slotToCoeffMat m hi).conjTranspose j (j + k)‖ ≤ ε_diag)
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) (mu : Fin (2 ^ m) → ℤ)
    (hcts : ∀ r : Fin (2 ^ m), (cts r).phase s.coeffs = (mu r : ZMod q))
    (hmu : ∀ r : Fin (2 ^ m), |(mu r : ℝ)| ≤ B_msg) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (lweToCKKSHalf b_pk ks.b kb rotPow ck diagPt cts).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ : ℂ) * ((2 ^ m : ℕ) : ℂ) *
              (mu ⟨(if hi then 2 ^ m / 2 else 0) + j.val, by
                have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                  Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
                cases hi <;> simp <;> omega⟩ : ℂ)‖ ≤
          lweToCKKSError m b_pk ℓ_pk B_pk ks Δ ε_diag B_msg := by
  have : NeZero q := neZero_of_odd hq_odd
  let hd := pow_ne_zero m two_ne_zero
  let msg : Negacyclic ℤ (2 ^ m) := Negacyclic.ofCoeffs mu
  let err : Negacyclic ℤ (2 ^ m) :=
    InspiRING.packNoise b_pk (fun r => (cts r).mask) kb e5 eNeg
  have hpacked : (InspiRING.pack (InspiRING.preprocessPack b_pk (fun r => (cts r).mask) kb)
      (fun r => (cts r).body)).phase s = castPoly (msg + err) := by
    rw [InspiRING.pack_phase hm hq_odd b_pk hq_pk s kb e5 eNeg hkb]
    rw [map_add]
    congr 1
    ext r
    simpa only [msg, Negacyclic.coeffs_ofCoeffs, coeffs_mapPoly, Int.coe_castRingHom,
      LWECiphertext.phase] using hcts r
  have hmsg_bd (j : Fin (2 ^ m / 2)) : ‖embedInt hd msg j‖ ≤ ((2 ^ m : ℕ) : ℝ) * B_msg :=
    norm_embedInt_le hd msg (fun r => by simpa only [msg, Negacyclic.coeffs_ofCoeffs] using hmu r) j
  have herr_bd (j : Fin (2 ^ m / 2)) :
      ‖embedInt hd err j‖ ≤
        ((2 ^ m : ℕ) : ℝ) * (InspiRING.packNoiseBound m b_pk ℓ_pk B_pk : ℝ) :=
    norm_embedInt_le hd err (fun r => by
      exact_mod_cast InspiRING.abs_packNoise_le hm b_pk (fun i => (cts i).mask) kb e5 eNeg
        he5 heNeg r) j
  obtain ⟨v_out, hph, hbd⟩ := coeffToSlot_phase_and_error_le hi ks s rotPow ck hrk hck diagPt Δ
    happrox _ msg err hpacked hmsg_bd herr_bd
  refine ⟨v_out, hph, fun j => ?_⟩
  simpa only [lweToCKKSError, ckksKsNoise, halfCoeffs, msg, coeffs_mapPoly, Int.coe_castRingHom,
    Negacyclic.coeffs_ofCoeffs, Complex.ofReal_intCast] using hbd j

/-- Canonical-embedding phase and error bounds for both halves of `lweToCKKS` (`1 ≤ m`, odd `q`;
`[NeZero q]` is derived from `hq_odd`). -/
theorem lweToCKKS_phase_and_error_le {m q ℓ_pk : ℕ}
    (hm : 1 ≤ m) (hq_odd : Odd q) (b_pk B_pk : ℕ) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk) (e5 eNeg : Fin ℓ_pk → Negacyclic ℤ (2 ^ m))
    (hkb : InspiRING.IsKeyBundle b_pk s kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ (B_pk : ℤ))
    (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ (B_pk : ℤ))
    (ks : KeySwitchSpec)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (hck : ks.ValidConjKey (pow_ne_zero m two_ne_zero) s ck)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ : ℝ) {ε_diag B_msg : ℝ}
    (happroxLo : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLo k) j -
        (Δ : ℂ) * (slotToCoeffMat m false).conjTranspose j (j + k)‖ ≤ ε_diag)
    (happroxHi : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHi k) j -
        (Δ : ℂ) * (slotToCoeffMat m true).conjTranspose j (j + k)‖ ≤ ε_diag)
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) (mu : Fin (2 ^ m) → ℤ)
    (hcts : ∀ r : Fin (2 ^ m), (cts r).phase s.coeffs = (mu r : ZMod q))
    (hmu : ∀ r : Fin (2 ^ m), |(mu r : ℝ)| ≤ B_msg) :
    let out := lweToCKKS b_pk ks.b kb rotPow ck diagLo diagHi cts
    ∃ vLo vHi : Negacyclic ℤ (2 ^ m),
      out.1.phase s = castPoly vLo ∧
      out.2.phase s = castPoly vHi ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vLo j -
            (Δ : ℂ) * ((2 ^ m : ℕ) : ℂ) * (mu ⟨j.val, by
              have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
              omega⟩ : ℂ)‖ ≤
          lweToCKKSError m b_pk ℓ_pk B_pk ks Δ ε_diag B_msg) ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vHi j -
            (Δ : ℂ) * ((2 ^ m : ℕ) : ℂ) * (mu ⟨2 ^ m / 2 + j.val, by
              have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
              omega⟩ : ℂ)‖ ≤
          lweToCKKSError m b_pk ℓ_pk B_pk ks Δ ε_diag B_msg) := by
  obtain ⟨vLo, hphLo, hbdLo⟩ := lweToCKKSHalf_phase_and_error_le false hm hq_odd b_pk B_pk hq_pk
    s kb e5 eNeg hkb he5 heNeg ks rotPow ck hrk hck diagLo Δ happroxLo cts mu hcts hmu
  obtain ⟨vHi, hphHi, hbdHi⟩ := lweToCKKSHalf_phase_and_error_le true hm hq_odd b_pk B_pk hq_pk
    s kb e5 eNeg hkb he5 heNeg ks rotPow ck hrk hck diagHi Δ happroxHi cts mu hcts hmu
  exact ⟨vLo, vHi, hphLo, hphHi,
    fun j => by simpa only [Bool.false_eq_true, ↓reduceIte, zero_add] using hbdLo j,
    fun j => by simpa only [↓reduceIte] using hbdHi j⟩

/-! ### 4. End-to-End Slotwise LUT Evaluation (`lweEvalLUT`, `ckksEvalLUT`) -/

/-- Blind-rotation output noise bound `n * (2 * ℓ_g * d * (2 ^ b_g - 1) * B_rgsw)` (no round-trip
LWE key-switching term). -/
@[expose] def brNoiseBound (n d b_g ℓ_g B_rgsw : ℕ) : ℕ :=
  n * (2 * ℓ_g * d * (2 ^ b_g - 1) * B_rgsw)

/-- Single-ciphertext LUT evaluation on an LWE ciphertext under `S.coeffs`: key-switches to the
binary secret `s_in`, mod-switches to `2 * d`, blind-rotates `testPoly f`, and sample-extracts
coefficient `0` directly back under `S.coeffs`. -/
@[expose] def lweEvalLUT {d q ℓ_g ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_g) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext d q) : LWECiphertext d q :=
  let ct_in := lweKeySwitch b_ks ksk ct
  let ct_ms := lweModSwitch (2 * d) ct_in
  sampleExtract (blindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f))

/-- Correctness and input-independent noise bound for `lweEvalLUT` under a flatness tolerance
covering input approximation, LWE key switching, and modulus-switching rounding. -/
theorem lweEvalLUT_phase_and_error_le {d q ℓ_g ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_g) (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct : LWECiphertext d q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℝ)
    (hct : ct.phase S.coeffs = (μ_q : ZMod q))
    (htol : |(2 * d : ℝ) / q * (μ_q : ℝ) - (m.val : ℝ)| ≤ tol)
    (hflat : ∀ δ : ℤ,
      |(δ : ℝ)| ≤ tol +
        (2 * d : ℝ) / q * ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ) +
        (1 + (BitString.weight s_in : ℝ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (lweEvalLUT b_g b_ks bk ksk f ct).phase S.coeffs = f m + (e_out : ZMod q) ∧
      |e_out| ≤ (brNoiseBound n d b_g ℓ_g B_rgsw : ℤ) := by
  let ct_in := lweKeySwitch b_ks ksk ct
  let e_ks := lweKSNoise b_ks ct.mask e_ksk
  have hks_ph : ct_in.phase (binarySecret q s_in) = ((μ_q - e_ks : ℤ) : ZMod q) := by
    rw [phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs ksk e_ksk hksk, hct,
      Int.cast_sub]
  have hks_bd : |(e_ks : ℝ)| ≤ ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ) := by
    exact_mod_cast abs_lweKSNoise_le b_ks B_lweks ct.mask e_ksk he_ksk
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (NeZero.pos q)
    (Nat.mul_pos two_pos (NeZero.pos d)) s_in ct_in (μ_q - e_ks) hks_ph
  have hms_real : |(μ_ms : ℝ) - (2 * d : ℝ) / q * ((μ_q : ℝ) - (e_ks : ℝ))| ≤
      (1 + (BitString.weight s_in : ℝ)) / 2 := by
    have hq_cast : ((μ_ms : ℚ) - (2 * d : ℚ) / q * ((μ_q - e_ks : ℤ) : ℚ)) =
        (μ_ms : ℚ) - ((2 * d : ℕ) : ℚ) / q * ((μ_q - e_ks : ℤ) : ℚ) := by push_cast; rfl
    have h := (Rat.cast_le (K := ℝ)).mpr (hq_cast ▸ hms_bd)
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_intCast, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, Int.cast_sub] using h
  have hδ : |((μ_ms - (m.val : ℤ) : ℤ) : ℝ)| ≤ tol +
      (2 * d : ℝ) / q * ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ) +
      (1 + (BitString.weight s_in : ℝ)) / 2 := by
    have hmul : (2 * d : ℝ) / q * |(e_ks : ℝ)| ≤
        (2 * d : ℝ) / q * ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hks_bd (by positivity)
    have hsub : (μ_ms : ℝ) - (m.val : ℝ) =
        ((μ_ms : ℝ) - (2 * d : ℝ) / q * ((μ_q : ℝ) - (e_ks : ℝ))) +
          ((2 * d : ℝ) / q * (μ_q : ℝ) - (m.val : ℝ)) -
          (2 * d : ℝ) / q * (e_ks : ℝ) := by ring
    have he_term : |(2 * d : ℝ) / q * (e_ks : ℝ)| = (2 * d : ℝ) / q * |(e_ks : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    push_cast at hmul ⊢
    rw [hsub]
    linarith [abs_sub
      (((μ_ms : ℝ) - (2 * d : ℝ) / q * ((μ_q : ℝ) - (e_ks : ℝ))) +
        ((2 * d : ℝ) / q * (μ_q : ℝ) - (m.val : ℝ)))
      ((2 * d : ℝ) / q * (e_ks : ℝ)),
      abs_add_le ((μ_ms : ℝ) - (2 * d : ℝ) / q * ((μ_q : ℝ) - (e_ks : ℝ)))
        ((2 * d : ℝ) / q * (μ_q : ℝ) - (m.val : ℝ)),
      hms_real, htol, he_term, hmul]
  let ct_ms := lweModSwitch (2 * d) ct_in
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate_testPoly_coeff0 b_g B_rgsw hq_g S s_in bk
    e₀ e₁ hbk he₀ he₁ ct_ms.mask ct_ms.body f hf
  refine ⟨e_br.coeffs 0, ?_, by
    simpa only [brNoiseBound, Nat.cast_mul, Nat.cast_ofNat] using hbr_bd 0⟩
  have hms_eq : ct_ms.body - ct_ms.mask ⬝ᵥ binarySecret (2 * d) s_in = (μ_ms : ZMod (2 * d)) :=
    hms_ph
  have hf_eq : f (μ_ms : ZMod (2 * d)) = f m := by
    rw [show (μ_ms : ZMod (2 * d)) = m + ((μ_ms - (m.val : ℤ) : ℤ) : ZMod (2 * d)) by simp]
    exact hflat _ hδ
  rw [lweEvalLUT, phase_sampleExtract, hbr_ph, hms_eq, hf_eq, coeffs_mapPoly, Int.coe_castRingHom]

/-- End-to-end slotwise non-polynomial LUT evaluation on packed CKKS ciphertexts: applies
`ckksToLWE`, evaluates `lweEvalLUT` on each of the `2 ^ m` extracted LWE ciphertexts, and packs
the results back into `(ctLo_out, ctHi_out)` via `lweToCKKS`. -/
@[expose] def ckksEvalLUT {m q ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s n : ℕ}
    (b_s2c b_g b_ks b_pk b_c2s : ℕ)
    (rotS2C : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_s2c)
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotC2S : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q × Ciphertext (2 ^ m) q :=
  let cts := ckksToLWE b_s2c rotS2C diagLoS2C diagHiS2C ctLo ctHi
  let evaled := fun r => lweEvalLUT b_g b_ks bk ksk f (cts r)
  lweToCKKS b_pk b_c2s kb rotC2S ck diagLoC2S diagHiC2S evaled

/-- **End-to-end `ckksEvalLUT` phase and canonical-embedding error bound** (`1 ≤ m`, odd `q`;
`[NeZero q]` is derived from `hq_odd`): under slotwise flatness covering the `ckksToLWE` error,
LWE key switching, and modulus-switching rounding, `ckksEvalLUT` returns `(ctLo_out, ctHi_out)`
encoding `Δ_c2s * 2 ^ m * fVal` in their lower and upper slots within
`lweToCKKSError + |Δ_c2s| * 2 ^ m * brNoiseBound`, where `brNoiseBound` accounts for the
blind-rotation output noise carried into `lweToCKKS`. -/
theorem ckksEvalLUT_phase_and_error_le {m q ℓ_g ℓ_ks ℓ_pk n : ℕ}
    (hm : 1 ≤ m) (hq_odd : Odd q)
    (ksS2C ksC2S : KeySwitchSpec)
    (b_g b_ks b_pk B_rgsw B_lweks B_pk : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool)
    (rotS2C : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ksS2C.ℓ)
    (hrkS2C : ksS2C.ValidRotKeys s rotS2C)
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ_s2c : ℝ)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ)
    {ε_s2c ε_in B_lo B_hi B_errLo B_errHi : ℝ}
    (happroxLoS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_s2c)
    (happroxHiS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_s2c)
    (ctLo ctHi : Ciphertext (2 ^ m) q) (msgLo errLo msgHi errHi : Negacyclic ℤ (2 ^ m))
    (hphLo : ctLo.phase s = castPoly (msgLo + errLo))
    (hphHi : ctHi.phase s = castPoly (msgHi + errHi))
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hBerrLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errLo j‖ ≤ B_errLo)
    (hBerrHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errHi j‖ ≤ B_errHi)
    (hencLo : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j - (zLo j : ℂ)‖ ≤ ε_in)
    (hencHi : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j - (zHi j : ℂ)‖ ≤ ε_in)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g) (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (hbk : IsBootstrappingKey b_g s s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) s.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin (2 ^ m) → ZMod (2 * 2 ^ m)) (fVal : Fin (2 ^ m) → ℤ) (B_f tol : ℝ)
    (hfVal : ∀ r : Fin (2 ^ m), f (mSlot r) = (fVal r : ZMod q))
    (hBf : ∀ r : Fin (2 ^ m), |(fVal r : ℝ)| ≤ B_f)
    (htol : ∀ r : Fin (2 ^ m),
      |(2 * (2 ^ m : ℕ) : ℝ) / q * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) -
          ((mSlot r).val : ℝ)| ≤ tol)
    (hflat : ∀ (r : Fin (2 ^ m)) (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          (ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi B_errLo B_errHi +
            ((2 ^ m * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ)) +
        (1 + (BitString.weight s_in : ℝ)) / 2 →
      f (mSlot r + (δ : ZMod (2 * 2 ^ m))) = f (mSlot r))
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk) (e5 eNeg : Fin ℓ_pk → Negacyclic ℤ (2 ^ m))
    (hkb : InspiRING.IsKeyBundle b_pk s kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ (B_pk : ℤ))
    (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ (B_pk : ℤ))
    (rotC2S : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ksC2S.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ksC2S.ℓ)
    (hrkC2S : ksC2S.ValidRotKeys s rotC2S)
    (hckC2S : ksC2S.ValidConjKey (pow_ne_zero m two_ne_zero) s ck)
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ_c2s ε_c2s : ℝ)
    (happroxLoC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m false).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (happroxHiC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m true).conjTranspose j (j + k)‖ ≤ ε_c2s) :
    let out := ckksEvalLUT ksS2C.b b_g b_ks b_pk ksC2S.b rotS2C diagLoS2C diagHiS2C
      bk ksk f kb rotC2S ck diagLoC2S diagHiC2S ctLo ctHi
    let E_out := lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
        (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
      |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)
    ∃ vLo vHi : Negacyclic ℤ (2 ^ m),
      out.1.phase s = castPoly vLo ∧
      out.2.phase s = castPoly vHi ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vLo j -
            (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal ⟨j.val, by
              have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
              omega⟩ : ℂ)‖ ≤ E_out) ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vHi j -
            (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal ⟨2 ^ m / 2 + j.val, by
              have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
              omega⟩ : ℂ)‖ ≤ E_out) := by
  have : NeZero q := neZero_of_odd hq_odd
  let E_s2c := ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi B_errLo B_errHi
  obtain ⟨v_mid, hmid⟩ := ckksToLWE_phase_and_error_le hm ksS2C s rotS2C hrkS2C diagLoS2C diagHiS2C
    Δ_s2c zLo zHi happroxLoS2C happroxHiS2C ctLo ctHi msgLo errLo msgHi errHi hphLo hphHi hmsgLo
    hmsgHi hBerrLo hBerrHi hencLo hencHi
  have hslot_eval (r : Fin (2 ^ m)) : ∃ e_r : ℤ,
      (lweEvalLUT b_g b_ks bk ksk f
        (ckksToLWE ksS2C.b rotS2C diagLoS2C diagHiS2C ctLo ctHi r)).phase s.coeffs =
          ((fVal r + e_r : ℤ) : ZMod q) ∧
      |e_r| ≤ (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℤ) := by
    obtain ⟨hph_r, hbd_r⟩ := hmid r
    have htol_r : |(2 * (2 ^ m : ℕ) : ℝ) / q * (v_mid.coeffs r : ℝ) - ((mSlot r).val : ℝ)| ≤
        tol + (2 * (2 ^ m : ℕ) : ℝ) / q * E_s2c := by
      set α : ℝ := (2 * (2 ^ m : ℕ) : ℝ) / q
      have hα : 0 ≤ α := by positivity
      have hmul : |α * ((v_mid.coeffs r : ℝ) - Δ_s2c * (joinHalves hm zLo zHi).coeffs r)| ≤
          α * E_s2c := by
        rw [abs_mul, abs_of_nonneg hα]; exact mul_le_mul_of_nonneg_left hbd_r hα
      have hsplit : α * (v_mid.coeffs r : ℝ) - ((mSlot r).val : ℝ) =
          α * ((v_mid.coeffs r : ℝ) - Δ_s2c * (joinHalves hm zLo zHi).coeffs r) +
            (α * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) - ((mSlot r).val : ℝ)) := by ring
      rw [hsplit]
      linarith [abs_add_le
        (α * ((v_mid.coeffs r : ℝ) - Δ_s2c * (joinHalves hm zLo zHi).coeffs r))
        (α * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) - ((mSlot r).val : ℝ)), hmul, htol r]
    obtain ⟨e_r, hph_e, hbd_e⟩ := lweEvalLUT_phase_and_error_le b_g b_ks B_rgsw B_lweks hq_g hq_ks
      s s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf _ (mSlot r) (v_mid.coeffs r)
      (tol + (2 * (2 ^ m : ℕ) : ℝ) / q * E_s2c) hph_r htol_r
      (fun δ hδ => hflat r δ (by linarith))
    exact ⟨e_r, by rw [hph_e, hfVal r, Int.cast_add], hbd_e⟩
  choose e_lut he_ph he_bd using hslot_eval
  have hmu_bd (r : Fin (2 ^ m)) :
      |((fVal r + e_lut r : ℤ) : ℝ)| ≤ B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
    have he_r : |(e_lut r : ℝ)| ≤ (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
      exact_mod_cast he_bd r
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hBf r) he_r)
  obtain ⟨vLo, vHi, hphLo_o, hphHi_o, hbdLo_o, hbdHi_o⟩ := lweToCKKS_phase_and_error_le
    hm hq_odd b_pk B_pk hq_pk s kb e5 eNeg hkb he5 heNeg ksC2S rotC2S ck hrkC2S hckC2S
    diagLoC2S diagHiC2S Δ_c2s happroxLoC2S happroxHiC2S _ (fun r => fVal r + e_lut r) he_ph hmu_bd
  have hshift (z : ℂ) (idx : Fin (2 ^ m)) :
      ‖z - (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal idx : ℂ)‖ ≤
        ‖z - (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * ((fVal idx + e_lut idx : ℤ) : ℂ)‖ +
          |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
    have he_r : |(e_lut idx : ℝ)| ≤ (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
      exact_mod_cast he_bd idx
    have he_norm : ‖(Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (e_lut idx : ℂ)‖ ≤
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
      simpa only [norm_mul, Complex.norm_real, Complex.norm_natCast, Complex.norm_intCast,
        Real.norm_eq_abs] using mul_le_mul_of_nonneg_left he_r (by positivity)
    rw [show z - (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal idx : ℂ) =
      (z - (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * ((fVal idx + e_lut idx : ℤ) : ℂ)) +
        (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (e_lut idx : ℂ) by push_cast; ring]
    exact (norm_add_le _ _).trans (add_le_add le_rfl he_norm)
  exact ⟨vLo, vHi, hphLo_o, hphHi_o,
    fun j => (hshift _ _).trans (add_le_add (hbdLo_o j) le_rfl),
    fun j => (hshift _ _).trans (add_le_add (hbdHi_o j) le_rfl)⟩

/-! ### Inline Witnesses -/

-- Witness 1: independent `decide` check of `sampleExtractAt` at `d = 4, q = 17, r = 0, 1, 2, 3`
-- on nonzero `ct` and `S` (including negacyclic sign flips in extracted masks).
private example :
    let S : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![2, 3, 5, 7]
    let ct : Ciphertext 4 17 := ⟨Negacyclic.ofCoeffs ![1, 4, 6, 8],
      Negacyclic.ofCoeffs ![10, 11, 12, 13]⟩
    (∀ r : Fin 4, (sampleExtractAt r ct).phase S.coeffs = (ct.phase S).coeffs r) ∧
    (sampleExtractAt (1 : Fin 4) ct).mask 2 = -ct.mask.coeffs 3 ∧
    (sampleExtractAt (0 : Fin 4) ct).mask 0 = ct.mask.coeffs 0 := by
  dsimp only
  refine ⟨fun r => ?_, ?_, ?_⟩
  · fin_cases r <;>
      simp only [sampleExtractAt, LWECiphertext.phase, dotProduct, sampleExtract_mask,
        sampleExtract_body, Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Fin.sum_univ_four,
        Matrix.cons_val] <;> decide
  · simp only [sampleExtractAt, sampleExtract_mask, Fin.isValue, Matrix.cons_val, Fin.val_one,
      one_ne_zero, ↓reduceIte, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceDIte]
    decide
  · simp only [sampleExtractAt, sampleExtract_mask, Fin.isValue, Fin.val_zero, ↓reduceIte,
      ↓reduceDIte]

-- Witness 2: independent `decide` check of `sampleExtractAt` composed with `InspiRING.pack`
-- round-trip at `m = 1, d = 2, q = 17, b = 3, ℓ = 2` (odd `q`, `2 ^ 6 ≥ 17`, noiseless KSKs with
-- zero KSK masks, nonzero secret `S = ![3, 5]`, nonzero ciphertext masks and bodies).
private example :
    let S : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![3, 5]
    let ct0 : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![2, 4], Negacyclic.ofCoeffs ![11, 13]⟩
    let ct1 : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![6, 7], Negacyclic.ofCoeffs ![9, 15]⟩
    let cts : Fin 2 → LWECiphertext 2 17 := fun r =>
      if r = 0 then sampleExtractAt 0 ct0 else sampleExtractAt 1 ct1
    let kskOf (s_in : Negacyclic (ZMod 17) 2) : KeySwitchKey 2 17 2 :=
      ⟨fun j => ⟨0, (2 ^ (j.val * 3) : ZMod 17) • s_in⟩⟩
    let kb : InspiRING.KeyBundle 2 17 2 :=
      { ksk5 := kskOf (galoisAutomorph 5 (by decide) S)
        kskNeg := kskOf (galoisAutomorph 3 (by decide) S) }
    let packed := InspiRING.pack (InspiRING.preprocessPack (m := 1) 3 (fun r => (cts r).mask) kb)
      (fun r => (cts r).body)
    packed.phase S = Negacyclic.ofCoeffs ![(ct0.phase S).coeffs 0, (ct1.phase S).coeffs 1] := by
  dsimp only
  have hm : (fun r : Fin (2 ^ 1) =>
      (if r = 0 then sampleExtractAt 0
          (⟨Negacyclic.ofCoeffs ![2, 4], Negacyclic.ofCoeffs ![11, 13]⟩ : Ciphertext 2 17)
       else sampleExtractAt 1
          (⟨Negacyclic.ofCoeffs ![6, 7], Negacyclic.ofCoeffs ![9, 15]⟩ : Ciphertext 2 17)).mask) =
      fun r j => if r = 0 then (if j = 0 then (2 : ZMod 17) else -4)
                 else (if j = 0 then (7 : ZMod 17) else 6) := by
    funext r j
    fin_cases r <;> fin_cases j <;>
      simp only [sampleExtractAt, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
        sampleExtract_mask, Nat.reducePow, Fin.mk_one, Fin.isValue, Fin.zero_eta] <;> decide
  have hb : (fun r : Fin (2 ^ 1) =>
      (if r = 0 then sampleExtractAt 0
          (⟨Negacyclic.ofCoeffs ![2, 4], Negacyclic.ofCoeffs ![11, 13]⟩ : Ciphertext 2 17)
       else sampleExtractAt 1
          (⟨Negacyclic.ofCoeffs ![6, 7], Negacyclic.ofCoeffs ![9, 15]⟩ : Ciphertext 2 17)).body) =
      fun r => if r = 0 then (11 : ZMod 17) else 15 := by
    funext r
    fin_cases r <;>
      (simp only [sampleExtractAt, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
        sampleExtract_body, Nat.reducePow, Fin.mk_one, Fin.isValue, Fin.zero_eta]; decide)
  have hcheck :
      Ciphertext.phase (Negacyclic.ofCoeffs ![3, 5])
        (InspiRING.pack (InspiRING.preprocessPack (m := 1) 3
          (fun (r j : Fin (2 ^ 1)) =>
            if r = 0 then (if j = 0 then (2 : ZMod 17) else -4)
            else (if j = 0 then (7 : ZMod 17) else 6))
          ({ ksk5 := ⟨fun j : Fin 2 => ⟨0, (2 ^ (j.val * 3) : ZMod 17) •
              galoisAutomorph 5 (by decide) (Negacyclic.ofCoeffs ![3, 5])⟩⟩
             kskNeg := ⟨fun j : Fin 2 => ⟨0, (2 ^ (j.val * 3) : ZMod 17) •
              galoisAutomorph 3 (by decide) (Negacyclic.ofCoeffs ![3, 5])⟩⟩ } :
            InspiRING.KeyBundle (2 ^ 1) 17 2))
          (fun r : Fin (2 ^ 1) => if r = 0 then (11 : ZMod 17) else 15)) =
      Negacyclic.ofCoeffs
        ![(Ciphertext.phase (Negacyclic.ofCoeffs ![3, 5])
            ⟨Negacyclic.ofCoeffs ![2, 4], Negacyclic.ofCoeffs ![11, 13]⟩).coeffs 0,
          (Ciphertext.phase (Negacyclic.ofCoeffs ![3, 5])
            ⟨Negacyclic.ofCoeffs ![6, 7], Negacyclic.ofCoeffs ![9, 15]⟩).coeffs 1] := by
    decide +kernel
  exact (congrArg (Ciphertext.phase _)
    (congrArg₂ InspiRING.pack
      (congrArg (fun mk => InspiRING.preprocessPack (m := 1) 3 mk _) hm) hb)).trans hcheck

-- Witness 3: negative precondition checks showing even `q = 2` has no inverse for `2 ^ 1` mod `q`
-- (required by `InspiRING.Pack`) and `m = 0` violates `2 * (2 ^ m / 2) = 2 ^ m`, plus a concrete
-- nonzero `brNoiseBound` evaluation.
private example :
    (¬ ∃ x : ZMod 2, (2 ^ 1 : ZMod 2) * x = 1) ∧
    (2 * (2 ^ 0 / 2) ≠ 2 ^ 0) ∧
    (brNoiseBound 1 2 3 2 1 = 56) := by
  decide

-- Witness 4: non-collapsed joint-satisfiability instantiation (not an independent numeric
-- evaluation) of `ckksToLWE_phase_and_error_le`, `lweToCKKS_phase_and_error_le`, and
-- `ckksEvalLUT_phase_and_error_le` at `m = 3` (`d = 8`, `h = 4` slots per half, `q = 2 ^ 36 + 1`),
-- with nonzero secret `s = 1 + X`, nonzero binary LWE secret `s_in = ![true]`, nonzero masks and
-- error bounds (`1`) on all keys and ciphertexts, `CKKS.encode` diagonals (`Δ = 1000`, `ε = 4`),
-- distinct slot halves `zLo` (`3`) vs `zHi` (`12`), a negacyclic sign LUT returning `±10^6`, and
-- final bound `E_out < Δ_c2s * 2^3 * 10^6 < q / 2`.
private example :
    let q : ℕ := 2 ^ 36 + 1
    let ks : KeySwitchSpec := ⟨1, 37, 1⟩
    let E_out : ℝ :=
      lweToCKKSError 3 1 37 1 ks 1000 4 (1000000 + (brNoiseBound 1 8 1 37 1 : ℝ)) +
        |(1000 : ℝ)| * ((2 ^ 3 : ℕ) : ℝ) * (brNoiseBound 1 8 1 37 1 : ℝ)
    E_out < (1000 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) * 1000000 ∧
    (1000 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) * 1000000 < (q : ℝ) / 2 := by
  have hm : (1 : ℕ) ≤ 3 := by omega
  let q : ℕ := 2 ^ 36 + 1
  have hq_odd : Odd q := ⟨2 ^ 35, by norm_num [q]⟩
  have : NeZero q := neZero_of_odd hq_odd
  have hq_cov : q ≤ 2 ^ (37 * 1) := by norm_num [q]
  let hd := pow_ne_zero 3 two_ne_zero
  let ks : KeySwitchSpec := ⟨1, 37, 1⟩
  let unitPoly : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun r =>
    if r.val = 0 then 1 else 0
  have hunit_bd (r : Fin 8) : |unitPoly.coeffs r| ≤ (1 : ℤ) := by
    simp only [unitPoly]; split_ifs <;> norm_num
  have hconst_emb (c : ℤ) (j : Fin (2 ^ 3 / 2)) :
      embedInt hd (Negacyclic.ofCoeffs fun r => if r.val = 0 then c else 0) j = (c : ℂ) := by
    simp only [embedInt_apply, canonicalEmbed_apply, coeffs_mapPoly, Int.coe_castRingHom]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb; simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hunit_emb (j : Fin (2 ^ 3 / 2)) : ‖embedInt hd unitPoly j‖ ≤ (1 : ℝ) := by
    have := hconst_emb 1 j; simp only [Int.cast_one] at this
    change ‖embedInt hd (Negacyclic.ofCoeffs fun r => if r.val = 0 then (1 : ℤ) else 0) j‖ ≤ 1
    rw [this, norm_one]
  let s : Negacyclic (ZMod q) 8 := 1 + negacyclicX
  let s_in : Fin 1 → Bool := ![true]
  let mkKSK (s_in' : Negacyclic (ZMod q) 8) : KeySwitchKey 8 q 37 :=
    ⟨fun j => ⟨1, 1 * s + (2 ^ (j.val * 1) : ZMod q) • s_in' + castPoly unitPoly⟩⟩
  have hmkKSK (s_in' : Negacyclic (ZMod q) 8) :
      IsKSK 1 s s_in' (mkKSK s_in') (fun _ => unitPoly) := fun j => by
    simp only [mkKSK, Ciphertext.phase, one_mul]; ring
  let rotS2C : Fin (2 ^ 3 / 2) → KeySwitchKey 8 q 37 :=
    fun k => mkKSK (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s)
  let ck : KeySwitchKey 8 q 37 :=
    mkKSK (galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_sub_one hd) s)
  have hrk : ks.ValidRotKeys s rotS2C :=
    ⟨hq_cov, fun k => ⟨fun _ => unitPoly, hmkKSK _, fun _ => hunit_bd⟩⟩
  have hck : ks.ValidConjKey hd s ck := ⟨hq_cov, fun _ => unitPoly, hmkKSK _, fun _ => hunit_bd⟩
  let scale : ℕ := q / 16000
  let zLo : Fin (2 ^ 3 / 2) → ℝ := fun _ => (3 * scale : ℝ)
  let zHi : Fin (2 ^ 3 / 2) → ℝ := fun _ => (12 * scale : ℝ)
  let msgLo : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun r =>
    if r.val = 0 then (3 * scale : ℤ) else 0
  let msgHi : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun r =>
    if r.val = 0 then (12 * scale : ℤ) else 0
  let ctLo : Ciphertext 8 q := ⟨1, 1 * s + castPoly (msgLo + unitPoly)⟩
  let ctHi : Ciphertext 8 q := ⟨1, 1 * s + castPoly (msgHi + unitPoly)⟩
  have hphLo : ctLo.phase s = castPoly (msgLo + unitPoly) := by
    simp only [ctLo, Ciphertext.phase]; ring
  have hphHi : ctHi.phase s = castPoly (msgHi + unitPoly) := by
    simp only [ctHi, Ciphertext.phase]; ring
  let diagLoS2C : Fin (2 ^ 3 / 2) → Negacyclic ℤ 8 :=
    fun k => encode hm 1000 fun j => slotToCoeffMat 3 false j (j + k)
  let diagHiS2C : Fin (2 ^ 3 / 2) → Negacyclic ℤ 8 :=
    fun k => encode hm 1000 fun j => slotToCoeffMat 3 true j (j + k)
  let diagLoC2S : Fin (2 ^ 3 / 2) → Negacyclic ℤ 8 :=
    fun k => encode hm 1000 fun j => (slotToCoeffMat 3 false).conjTranspose j (j + k)
  let diagHiC2S : Fin (2 ^ 3 / 2) → Negacyclic ℤ 8 :=
    fun k => encode hm 1000 fun j => (slotToCoeffMat 3 true).conjTranspose j (j + k)
  have henc_bd (M : Fin (2 ^ 3 / 2) → ℂ) (j : Fin (2 ^ 3 / 2)) :
      ‖embedInt hd (encode hm 1000 M) j - (1000 : ℂ) * M j‖ ≤ (4 : ℝ) := by
    simpa only [show ((2 ^ 3 : ℕ) : ℝ) / 2 = 4 by norm_num, Complex.ofReal_ofNat] using
      norm_embedInt_encode_sub_le hm (by norm_num : (0 : ℝ) < 1000) M j
  let bk : Fin 1 → RGSWCiphertext 8 q 37 := fun i =>
    rgswEncrypt 1 s (if s_in i then 1 else 0) (fun _ => 1) (fun _ => 1)
      (fun _ => unitPoly) (fun _ => unitPoly)
  have hbk : IsBootstrappingKey 1 s s_in bk
      (fun _ _ => unitPoly) (fun _ _ => unitPoly) := fun i =>
    isRGSW_rgswEncrypt 1 s (if s_in i then 1 else 0) _ _ _ _
  let ksk : LWEKeySwitchKey 8 1 q 37 :=
    ⟨fun j r => ⟨fun _ => 1, (fun _ => (1 : ZMod q)) ⬝ᵥ binarySecret q s_in +
      (2 ^ (r.val * 1) : ZMod q) * s.coeffs j + (1 : ℤ)⟩⟩
  have hksk : IsLWEKeySwitchKey 1 (binarySecret q s_in) s.coeffs ksk (fun _ _ => 1) :=
    fun j r => by simp only [ksk, LWECiphertext.phase]; ring
  let kb : InspiRING.KeyBundle (2 ^ 3) q 37 :=
    { ksk5 := mkKSK (galoisAutomorph 5 odd_five s)
      kskNeg := mkKSK (galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) s) }
  have hkb : InspiRING.IsKeyBundle 1 s kb (fun _ => unitPoly) (fun _ => unitPoly) :=
    ⟨hmkKSK _, hmkKSK _⟩
  let f : ZMod (2 * 2 ^ 3) → ZMod q :=
    fun x => if x.val < 8 then (1000000 : ZMod q) else -1000000
  have hf : IsNegacyclicLUT 8 q f := fun x => by
    have hx : x.val < 16 := x.isLt
    have hadd : (x + ((8 : ℕ) : ZMod (2 * 2 ^ 3))).val = (x.val + 8) % 16 := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
    change (if (x + ((8 : ℕ) : ZMod (2 * 2 ^ 3))).val < 8 then (1000000 : ZMod q) else -1000000) =
      -(if x.val < 8 then (1000000 : ZMod q) else -1000000)
    rw [hadd]
    by_cases hlt : x.val < 8
    · rw [ite_eq_right (by omega), ite_eq_left hlt]
    · rw [ite_eq_left (by omega), ite_eq_right hlt, neg_neg]
  let mSlot : Fin 8 → ZMod (2 * 2 ^ 3) := fun r => if r.val < 4 then 3 else 12
  let fVal : Fin 8 → ℤ := fun r => if r.val < 4 then 1000000 else -1000000
  have hlo_bd (j : Fin (2 ^ 3 / 2)) : ‖embedInt hd msgLo j‖ ≤ (3 * scale : ℝ) := by
    have h := hconst_emb (3 * scale : ℤ) j
    change ‖embedInt hd
      (Negacyclic.ofCoeffs fun r => if r.val = 0 then (3 * scale : ℤ) else 0) j‖ ≤ _
    rw [h]; norm_num [scale, q]
  have hhi_bd (j : Fin (2 ^ 3 / 2)) : ‖embedInt hd msgHi j‖ ≤ (12 * scale : ℝ) := by
    have h := hconst_emb (12 * scale : ℤ) j
    change ‖embedInt hd
      (Negacyclic.ofCoeffs fun r => if r.val = 0 then (12 * scale : ℤ) else 0) j‖ ≤ _
    rw [h]; norm_num [scale, q]
  have hlo_enc (j : Fin (2 ^ 3 / 2)) : ‖embedInt hd msgLo j - (zLo j : ℂ)‖ ≤ (0 : ℝ) := by
    have h := hconst_emb (3 * scale : ℤ) j
    change ‖embedInt hd (Negacyclic.ofCoeffs fun r => if r.val = 0 then (3 * scale : ℤ) else 0) j -
      ((3 * scale : ℝ) : ℂ)‖ ≤ 0
    rw [h]; simp
  have hhi_enc (j : Fin (2 ^ 3 / 2)) : ‖embedInt hd msgHi j - (zHi j : ℂ)‖ ≤ (0 : ℝ) := by
    have h := hconst_emb (12 * scale : ℤ) j
    change ‖embedInt hd (Negacyclic.ofCoeffs fun r => if r.val = 0 then (12 * scale : ℤ) else 0) j -
      ((12 * scale : ℝ) : ℂ)‖ ≤ 0
    rw [h]; simp
  have _ckks2lwe := ckksToLWE_phase_and_error_le hm ks s rotS2C hrk diagLoS2C diagHiS2C 1000
    zLo zHi (fun j k => henc_bd _ j) (fun j k => henc_bd _ j) ctLo ctHi msgLo unitPoly
    msgHi unitPoly hphLo hphHi hlo_bd hhi_bd hunit_emb hunit_emb hlo_enc hhi_enc
  have _lwe2ckks := lweToCKKS_phase_and_error_le hm hq_odd 1 1 hq_cov s kb
    (fun _ => unitPoly) (fun _ => unitPoly) hkb (fun _ => hunit_bd) (fun _ => hunit_bd)
    ks rotS2C ck hrk hck diagLoC2S diagHiC2S 1000 (B_msg := 1000000)
    (fun j k => henc_bd _ j) (fun j k => henc_bd _ j)
    (fun r => ⟨fun _ => 1, (fun _ => (1 : ZMod q)) ⬝ᵥ s.coeffs + (fVal r : ZMod q)⟩) fVal
    (fun r => by simp [LWECiphertext.phase])
    (fun r => by simp only [fVal]; split_ifs <;> norm_num)
  have _eval := ckksEvalLUT_phase_and_error_le hm hq_odd ks ks 1 1 1 1 1 1 hq_cov hq_cov hq_cov
    s s_in rotS2C hrk diagLoS2C diagHiS2C 1000 zLo zHi
    (fun j k => henc_bd _ j) (fun j k => henc_bd _ j) ctLo ctHi msgLo unitPoly
    msgHi unitPoly hphLo hphHi hlo_bd hhi_bd hunit_emb hunit_emb hlo_enc hhi_enc
    bk (fun _ _ => unitPoly) (fun _ _ => unitPoly) hbk
    (fun _ _ => hunit_bd) (fun _ _ => hunit_bd)
    ksk (fun _ _ => 1) hksk (fun _ _ => by norm_num)
    f hf mSlot fVal 1000000 (1 / 2)
    (fun r => by
      simp only [f, mSlot, fVal]
      by_cases hr : r.val < 4
      · simp [hr, show (3 : ZMod (2 * 2 ^ 3)).val = 3 by decide]
      · simp [hr, show (12 : ZMod (2 * 2 ^ 3)).val = 12 by decide])
    (fun r => by simp only [fVal]; split_ifs <;> norm_num)
    (fun r => by
      simp only [joinHalves, Negacyclic.coeffs_ofCoeffs, mSlot, zLo, zHi]
      by_cases hr : r.val < 4
      · simp only [hr, show (2 ^ 3 / 2 : ℕ) = 4 by norm_num, ↓reduceIte, ↓reduceDIte,
          show (3 : ZMod (2 * 2 ^ 3)).val = 3 by decide]
        norm_num [scale, q]
      · simp only [hr, show (2 ^ 3 / 2 : ℕ) = 4 by norm_num, ↓reduceIte, ↓reduceDIte,
          show (12 : ZMod (2 * 2 ^ 3)).val = 12 by decide]
        norm_num [scale, q])
    (fun r δ hδ => by
      have hw : BitString.weight s_in = 1 := by simp [s_in, BitString.weight_eq_sum_toNat]
      have hδ_le : |(δ : ℝ)| ≤ 3 := by
        have hbd_num : (1 / 2 : ℝ) +
            (2 * (2 ^ 3 : ℕ) : ℝ) / q *
              (ckksToLWEError 3 ks 1000 4 0 (3 * scale) (12 * scale) 1 1 +
                ((2 ^ 3 * 37 * (2 ^ 1 - 1 : ℕ) * 1 : ℕ) : ℝ)) +
            (1 + (1 : ℝ)) / 2 ≤ 3 := by
          norm_num [ckksToLWEError, ckksKsNoise, ks, scale, q]
        rw [hw] at hδ
        linarith
      have hδ_int : -3 ≤ δ ∧ δ ≤ 3 := by
        have h := abs_le.mp hδ_le
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      have hval_add (a : ℕ) (ha : 0 ≤ (a : ℤ) + δ ∧ (a : ℤ) + δ < 16) :
          ((a : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3))).val = ((a : ℤ) + δ).toNat := by
        have hcast : ((a : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3))) =
            (((a : ℤ) + δ).toNat : ZMod (2 * 2 ^ 3)) := by
          have : (((a : ℤ) + δ).toNat : ℤ) = (a : ℤ) + δ := Int.toNat_of_nonneg ha.1
          have h1 := congrArg (Int.cast : ℤ → ZMod (2 * 2 ^ 3)) this
          simpa only [Int.cast_natCast, Int.cast_add] using h1.symm
        rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      simp only [mSlot, f]
      by_cases hr : r.val < 4
      · simp only [hr, ↓reduceIte]
        rw [show (3 : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3)) =
            ((3 : ℕ) : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3)) by rfl,
          hval_add 3 (by omega), show (3 : ZMod (2 * 2 ^ 3)).val = 3 by decide]
        simp [show ((3 : ℤ) + δ).toNat < 8 by omega]
      · simp only [hr, ↓reduceIte]
        rw [show (12 : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3)) =
            ((12 : ℕ) : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3)) by rfl,
          hval_add 12 (by omega), show (12 : ZMod (2 * 2 ^ 3)).val = 12 by decide]
        simp [show ¬ ((12 : ℤ) + δ).toNat < 8 by omega])
    kb (fun _ => unitPoly) (fun _ => unitPoly) hkb
    (fun _ => hunit_bd) (fun _ => hunit_bd)
    rotS2C ck hrk hck diagLoC2S diagHiC2S 1000 4
    (fun j k => henc_bd _ j) (fun j k => henc_bd _ j)
  norm_num [lweToCKKSError, ckksKsNoise, InspiRING.packNoiseBound, brNoiseBound, ks, q]

end Cslib.Crypto.RLWE.SchemeSwitch
