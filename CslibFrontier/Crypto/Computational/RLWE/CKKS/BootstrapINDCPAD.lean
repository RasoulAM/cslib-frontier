/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledINDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.LiMicciancio
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noise-Flooded IND-CPA^D Simulation Bound for Bootstrapped CKKS

Extends leveled noise-flooded CKKS `IND-CPA^D`
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledINDCPAD.lean`) with the four-stage
bootstrapping refresh `CKKS.ckksBootstrap` (`0 → ℓOut`) from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean`, supporting unbounded sequences of
homomorphic operations and bootstrap refreshes within a tracked `ℓ_∞` error budget, and proving an
unflooded key-recovery separation following [LiMicciancio2021]:

1. **Coefficientwise bootstrap refresh bridge (`ckksBootstrap_phase_coeff_error_le`)**: composes
   `modRaise_phase_and_quot_linf_le` and `ckksBootstrapFromRaised_phase_and_error_le` at any
   nonnegative integer output scale `Δ_out = (bootScale : ℝ)` and applies
   `CKKS.abs_coeffs_int_le_of_embedInt` to convert the canonical-embedding bootstrapping error into
   a coefficientwise `ℓ_∞` phase error bound `bootScale * E + bootErrBd` on the scaled integer
   plaintext `(bootScale : ℤ) • m_int`.
2. **Bootstrapped scheme, metadata tracking, and invariants** (`BootstrapFloodParams`,
   `BootstrapPublicKeys`, `BootstrapPublicKeys.toBootstrapKeys`, `ValidBootstrapPublicKeys`,
   `BootstrapOp`, `BootstrapMsg`, `freshBootstrapMeta`, `admissibleBootstrapMeta`,
   `rawBootstrapStepMeta`, `bootstrapStepMeta`, `bootstrapStepMeta_some_iff`, `bootstrapEvalPlain`,
   `bootstrapEvalCt`, `ckksBootstrapFloodedScheme`, `ckksBootstrapIdealDec`, `ValidBootstrapPair`):
   reuses `CKKS.LeveledParams`, `CKKS.BootstrapKeys`, `CKKS.ValidBootstrapKeys`,
   `CKKS.bootstrapKeysLaw` (projected to active levels `k ≤ L_top` so unused noiseless `s ^ 2`
   padding entries at `k > L_top` never appear in `PK`), `CKKS.LeveledCt`, `CKKS.polyNormInf`,
   `CKKSAndTFHE.TrackedMeta`, and `CKKSAndTFHE.ckksFloodedDecComp`. Supports `add`, `sub`, `neg`,
   `mulConst`, `mulRelin`, `rescale`, and `bootstrap` (`level = 0 → Fin.last ℓOut`, scaling `msgBd`
   by `bootScale` and updating `errBd` to `max freshErrBd (bootScale * errBd + bootErrBd)`),
   enforcing all error and no-wrap checks computably in `bootstrapStepMeta`.
3. **Invariant preservation, correctness, simulation bound, and unflooded separation**
   (`validBootstrapPair_eval`, `ckksBootstrapFlooded_dec_error_le`,
   `indCPADAdvantage_ckksBootstrapFlooded_le`, `bootstrapUnfloodedAdversary`,
   `decQueryBounded_bootstrapUnfloodedAdversary`, `indCPADAdvantage_ckksBootstrap_unflooded_eq`):
   reuses `mulRelin_phase_coeff_error_le`, `rescale_roundScalePoly_phase_error_le`, and
   `ThresholdFHE.indCPADAdvantage_option_le` to bound any `q_D`-decryption-query adversary's
   `IND-CPA^D` advantage by
   `indCPADSimAdvantage + 2 * q_D * (2 ^ m * maxErrBd / (2 * smudgeBd + 1))`, paired with
   coefficientwise and complex-slot `CKKS.decode` approximate decryption bounds. When
   `smudgeBd = 0`, an unbounded 2-Enc/1-Dec equal-metadata adversary reusing
   `CKKSAndTFHE.recoverSecret` recovers the exact secret key on invertible masks and attains
   advantage exactly `unitFraction (Negacyclic (ZMod (P.q m₀.info.level.val)) (2 ^ m))`.

## Scope

* This module proves the statistical-simulation step `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (matching
  `indCPADSimGame_eq_indCPAGame_toPassiveAdversary` in
  `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`), not an end-to-end
  computational `IND-CPA^D` security theorem. Turning it into a computational bound requires:
  1. Restricting `Enc(m₀, m₁)` queries to equal public metadata (both `none`, or both `some` with
     `x₀.info = x₁.info`). Because `enc` returns `none` on `none` and exposes `x.info` in the clear
     on `some x`, an unrestricted adversary querying unequal metadata achieves advantage `1` with
     `0` decryption queries (making the bound hold trivially as `1 ≤ 1 + …`).
  2. An `IsOraclePPT` witness for `toPassiveAdversary` (`INDCPADAdversary` is an unbounded
     `ProbOracleComp` adversary).
  3. Circular/KDM and RLWE assumptions for `BootstrapKeys` and fresh ciphertexts to bound
     `indCPADSimAdvantage`.
* `bootstrapUnfloodedAdversary` is an unbounded `noncomputable` 2-Enc/1-Dec `ProbOracleComp`
  adversary with no `IsOraclePPT` witness (it uses classical `IsUnit` inversion on the uniform mask
  `ct₀.mask`), matching `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/LiMicciancio.lean`;
  both `Enc` queries share identical metadata `m₀.info`.
* `evalPlain` and `evalCt` share the computable transition `bootstrapStepMeta`; `bootstrap` accepts
  only level-`0` ciphertexts with `msgBd + errBd ≤ bootInBd` and refreshes to `Fin.last ℓOut` at
  positive integer output scale `bootScale`. Galois rotation is omitted so `PK` is the active-level
  slice `BootstrapPublicKeys` (`k ≤ L_top`) projected from `bootstrapKeysLaw` (omitting the unused
  noiseless `s ^ 2` padding entries at `k > L_top` in `BootstrapKeys`), padded with the
  secret-independent zero key `⟨fun _ => ⟨0, 0⟩⟩` inside `bootstrapEvalCt` and bridged via
  `ckksBootstrap_congr_rlk`. `ckksBootstrapFloodedScheme.dec` returns un-decoded
  integer polynomials `Option (Negacyclic ℤ (2 ^ m))` (paired with `CKKS.decode` slot error bounds
  in `ckksBootstrapFlooded_dec_error_le`).
* Fresh encryption is symmetric-key (`PK` holds only bootstrapping evaluation keys). Because
  `bootstrap` and `mulRelin` are gated against one global `maxErrBd` and `dec` adds one global
  `smudgeBd`, making `2 * q_D * (2 ^ m * maxErrBd) / (2 * smudgeBd + 1) < 1` forces `smudgeBd` to
  exceed `bootErrBd` (so precision-preserving refreshes use `bootScale` large enough that
  `bootScale * u.errBd + bootErrBd + smudgeBd < bootScale * u.msgBd`). Dynamic per-query smudging
  scaled by public `info.errBd` is left out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.BootstrapFloodParams`, `Cslib.Crypto.RLWE.CKKS.BootstrapPublicKeys`,
  `Cslib.Crypto.RLWE.CKKS.BootstrapPublicKeys.toBootstrapKeys`,
  `Cslib.Crypto.RLWE.CKKS.ValidBootstrapPublicKeys`, `Cslib.Crypto.RLWE.CKKS.BootstrapOp`,
  `Cslib.Crypto.RLWE.CKKS.BootstrapMsg`: parameters (reusing `LeveledParams` and `BootstrapDiags`),
  active-level public key bundle (`k ≤ L_top`) and its zero-padded embedding into `BootstrapKeys`,
  validity predicate on the active-level slice, supported operations (`add`, `sub`, `neg`,
  `mulConst`, `mulRelin`, `rescale`, `bootstrap`), and bound-certified messages.
* `Cslib.Crypto.RLWE.CKKS.freshBootstrapMeta`, `Cslib.Crypto.RLWE.CKKS.admissibleBootstrapMeta`,
  `Cslib.Crypto.RLWE.CKKS.rawBootstrapStepMeta`, `Cslib.Crypto.RLWE.CKKS.bootstrapStepMeta`,
  `Cslib.Crypto.RLWE.CKKS.bootstrapStepMeta_some_iff`, `Cslib.Crypto.RLWE.CKKS.bootstrapEvalPlain`,
  `Cslib.Crypto.RLWE.CKKS.bootstrapEvalCt`: computable budget tracking and evaluation.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapFloodedScheme`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapIdealDec`, `Cslib.Crypto.RLWE.CKKS.ValidBootstrapPair`:
  exposed bootstrapped noise-flooded CKKS `ApproxHEScheme`, plaintext-only decryption simulator, and
  tracked message/ciphertext phase invariant.
* `Cslib.Crypto.RLWE.CKKS.bootstrapUnfloodedAdversary`: unbounded 2-Enc/1-Dec equal-metadata
  key-recovery adversary for `smudgeBd = 0`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksBootstrap_phase_coeff_error_le`: coefficientwise phase error bound
  for `ckksBootstrap` at nonnegative integer output scale `bootScale`.
* `Cslib.Crypto.RLWE.CKKS.validBootstrapPair_eval`: preservation of `ValidBootstrapPair` across all
  supported operations including `bootstrap` (`0 → ℓOut`).
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapFlooded_dec_error_le`: paired coefficientwise and
  complex-slot `CKKS.decode` approximate decryption bounds.
* `Cslib.Crypto.RLWE.CKKS.indCPADAdvantage_ckksBootstrapFlooded_le`: noise-flooding `IND-CPA^D`
  statistical-simulation bound for bootstrapped CKKS.
* `Cslib.Crypto.RLWE.CKKS.decQueryBounded_bootstrapUnfloodedAdversary`,
  `Cslib.Crypto.RLWE.CKKS.indCPADAdvantage_ckksBootstrap_unflooded_eq`: 1-decryption-query bound
  and exact `unitFraction` advantage when `smudgeBd = 0`.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Crypto.RLWE.ThresholdFHE Cslib.Probability Cslib.Probability.PMF
open Cslib.ForMathlib.Polynomial.Chebyshev
open scoped ENNReal NNReal

/-! ### 1. Coefficientwise Refresh Bridge -/

/-- Coefficientwise phase-error bound for `ckksBootstrap` at nonnegative integer output scale
`bootScale`: given `1 ≤ m`, valid `BootstrapKeys` and `BootstrapDiags`, and an input ciphertext at
modulus `q₀` encrypting `m_int + e_in` with `‖m_int‖_∞ ≤ M`, `‖e_in‖_∞ ≤ E`, and `M + E ≤ B_v`,
the refreshed ciphertext at level `ℓ_out` encrypts `(bootScale : ℤ) • m_int + e_out` with
`‖e_out‖_∞ ≤ bootScale * E + bootErrBd`. -/
theorem ckksBootstrap_phase_coeff_error_le {m b s r ℓ_out q₀ B_v bootScale bootErrBd : ℕ}
    (hm : 1 ≤ m) (hBv : 2 * B_v < q₀) (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range ε_c2s ε_s2c ε_approx : ℝ} (hBr : 0 < B_range)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      ((bootScale : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hboot : ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range (bootScale : ℝ) ε_c2s ε_s2c
      ε_approx ≤ (bootErrBd : ℝ))
    (ct_in : Ciphertext (2 ^ m) q₀) (m_int e_in : Negacyclic ℤ (2 ^ m)) {M E : ℕ}
    (hME : M + E ≤ B_v)
    (hM : ∀ i : Fin (2 ^ m), |m_int.coeffs i| ≤ (M : ℤ))
    (hE : ∀ i : Fin (2 ^ m), |e_in.coeffs i| ≤ (E : ℤ))
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) (m_int + e_in)) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (ckksBootstrap P keys diags c ct_in).phase (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) ((bootScale : ℤ) • m_int + e_out) ∧
      ∀ i : Fin (2 ^ m), |e_out.coeffs i| ≤ (bootScale : ℤ) * (E : ℤ) + (bootErrBd : ℤ) := by
  have hv_in : ∀ i : Fin (2 ^ m), |(m_int + e_in).coeffs i| ≤ (B_v : ℤ) := fun i => by
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    have hME' : (M : ℤ) + (E : ℤ) ≤ (B_v : ℤ) := by exact_mod_cast hME
    exact (abs_add_le _ _).trans (by linarith [hM i, hE i])
  have hq₀ : 0 < q₀ := by omega
  obtain ⟨I, hph_mr, hI⟩ := modRaise_phase_and_quot_linf_le (Q := P.q (ℓ_out + r + b + s + 1)) hBv
    s_key (m_int + e_in) ct_in hkeys.1.secret_le hv_in hph_in
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksBootstrapFromRaised_phase_and_error_le hq₀ P s_key keys
    hkeys diags c hBr (Nat.cast_nonneg bootScale) hK hdiags happrox
    (modRaise q₀ (P.q (ℓ_out + r + b + s + 1)) ct_in) (m_int + e_in) I hv_in hI hph_mr
  refine ⟨v_out - (bootScale : ℤ) • m_int, by
    rw [ckksBootstrap_eq_fromRaised, hph_out, add_sub_cancel], fun i => ?_⟩
  have hdiff : |(v_out - (bootScale : ℤ) • (m_int + e_in)).coeffs i| ≤ (bootErrBd : ℤ) := by
    have hr := abs_coeffs_int_le_of_embedInt hm (v_out - (bootScale : ℤ) • (m_int + e_in))
      (fun j => by
        have h := (hE_out j).trans hboot
        rw [show embedInt (pow_ne_zero m two_ne_zero) (v_out - (bootScale : ℤ) • (m_int + e_in)) j =
            embedInt (pow_ne_zero m two_ne_zero) v_out j -
              ((bootScale : ℝ) : ℂ) * embedInt (pow_ne_zero m two_ne_zero) (m_int + e_in) j by
          simp only [map_sub, map_mul, map_natCast, Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply,
            zsmul_eq_mul, Int.cast_natCast, Complex.ofReal_natCast]]
        exact h) i
    exact_mod_cast hr
  rw [show v_out - (bootScale : ℤ) • m_int =
      (bootScale : ℤ) • e_in + (v_out - (bootScale : ℤ) • (m_int + e_in)) by
        rw [smul_add]
        abel,
    Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg bootScale)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hE i) (Int.natCast_nonneg bootScale)) hdiff)

/-! ### 2. Parameters, Operations, and Budget Tracking -/

/-- Parameters for an unbounded-depth noise-flooded bootstrapped CKKS scheme over
`Negacyclic ℤ (2 ^ m)` (`1 ≤ m`) with tracked levels `0, 1, …, ℓ_out` and bootstrapping pipeline
from `q 0` through `L_top = ℓ_out + r + b + s + 1` back to `q ℓ_out`. -/
structure BootstrapFloodParams (m : ℕ) where
  /-- Leveled CKKS parameters (`q`, `Δ`, `b`, `ksLen`, `kskBound`, `secretBound`). -/
  P : LeveledParams m
  /-- Baby-step exponent for BSGS `EvalMod` (`2 ^ b` baby steps). -/
  b : ℕ
  /-- Giant-step exponent for BSGS `EvalMod` (`2 ^ s` giant steps). -/
  s : ℕ
  /-- Number of homomorphic double-angle steps in `EvalMod`. -/
  r : ℕ
  /-- Output modulus level after `ckksBootstrap` (and top tracked circuit level). -/
  ℓOut : ℕ
  /-- Key-switching specification for `CoeffToSlot` at `L_top = ℓOut + r + b + s + 1`. -/
  ksC2s : KeySwitchSpec
  /-- Key-switching specification for `SlotToCoeff` at `ℓOut`. -/
  ksS2c : KeySwitchSpec
  /-- Encoded plaintext diagonals for `CoeffToSlot` and `SlotToCoeff`. -/
  diags : BootstrapDiags m
  /-- BSGS Chebyshev polynomial coefficients for `EvalMod`. -/
  chebCoeffs : Fin (2 ^ (b + s)) → ℝ
  /-- Input range bound covering `v_in + P.q 0 • I` after `ModRaise`. -/
  rangeBd : ℝ
  /-- Slotwise diagonal approximation error for `CoeffToSlot`. -/
  epsC2s : ℝ
  /-- Slotwise diagonal approximation error for `SlotToCoeff`. -/
  epsS2c : ℝ
  /-- Uniform Chebyshev approximation error on `[-1, 1]`. -/
  epsApprox : ℝ
  /-- Maximum coefficientwise `ℓ_∞` input phase norm accepted by `bootstrap`. -/
  bootInBd : ℕ
  /-- Positive integer output scaling factor `Δ_out` applied by `ckksBootstrap`. -/
  bootScale : ℕ
  /-- Coefficientwise `ℓ_∞` additive error bound charged by `bootstrap`. -/
  bootErrBd : ℕ
  /-- Coefficientwise `ℓ_∞` error bound on fresh encryptions. -/
  freshErrBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on canonical fresh plaintext polynomials. -/
  freshMsgBd : ℕ
  /-- Maximum admissible tracked ciphertext error bound before evaluation rejects with `none`. -/
  maxErrBd : ℕ
  /-- Uniform box smudging radius applied during flooded decryption. -/
  smudgeBd : ℕ
  /-- Positive cyclotomic index exponent (`d = 2 ^ m ≥ 2`). -/
  hm : 1 ≤ m
  /-- Positivity of the bootstrapping output scale `bootScale`. -/
  hbootScale : 0 < bootScale
  /-- Gadget completeness for `CoeffToSlot` keys at `L_top`. -/
  hq_c2s : P.q (ℓOut + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b)
  /-- Gadget completeness for `SlotToCoeff` keys at `ℓOut`. -/
  hq_s2c : P.q ℓOut ≤ 2 ^ (ksS2c.ℓ * ksS2c.b)
  /-- Positivity of `rangeBd`. -/
  hBr : 0 < rangeBd
  /-- No-wrap precondition at level `0` for `ModRaise`. -/
  hBv : 2 * bootInBd < P.q 0
  /-- `ModRaise` quotient range bound. -/
  hK : (bootInBd : ℝ) + (P.q 0 : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ rangeBd
  /-- Validity of `CoeffToSlot` and `SlotToCoeff` diagonals at `Δ_out = bootScale`. -/
  hdiags : ValidBootstrapDiags
    (P.Δ (ℓOut + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * rangeBd))
    ((bootScale : ℝ) * ((P.q 0 : ℝ) / (2 * Real.pi)) / P.Δ ℓOut) epsC2s epsS2c diags
  /-- Uniform Chebyshev approximation bound on `[-1, 1]`. -/
  happrox : ∀ y : ℝ, |y| ≤ 1 →
    |chebSum chebCoeffs y -
      Real.cos ((2 * Real.pi * (rangeBd * y) / (P.q 0 : ℝ) - Real.pi / 2) / 2 ^ r)| ≤ epsApprox
  /-- Worst-case coefficientwise bootstrapping error bound at `Δ_out = bootScale`. -/
  hbootErr : ckksBootstrapErr P b s r ℓOut (P.q 0) bootInBd ksC2s ksS2c chebCoeffs rangeBd
    (bootScale : ℝ) epsC2s epsS2c epsApprox ≤ (bootErrBd : ℝ)

/-- Homomorphic operations supported by the bootstrapped CKKS scheme. -/
inductive BootstrapOp (d : ℕ) : Type
  /-- Homomorphic addition of two ciphertexts at the same level. -/
  | add
  /-- Homomorphic subtraction of two ciphertexts at the same level. -/
  | sub
  /-- Homomorphic negation of a ciphertext. -/
  | neg
  /-- Multiplication by a public integer polynomial constant `c`. -/
  | mulConst (c : Negacyclic ℤ d)
  /-- Homomorphic multiplication with relinearization at the same level. -/
  | mulRelin
  /-- Level-down rescaling from level `ℓ + 1` to level `ℓ`. -/
  | rescale
  /-- Four-stage CKKS bootstrapping refresh from level `0` back to level `ℓOut`. -/
  | bootstrap

/-- Canonical top-level metadata for a fresh encryption: level `Fin.last B.ℓOut`, plaintext bound
`B.freshMsgBd`, and error bound `B.freshErrBd`. -/
@[expose] def freshBootstrapMeta {m : ℕ} (B : BootstrapFloodParams m) : TrackedMeta B.ℓOut :=
  ⟨Fin.last B.ℓOut, B.freshMsgBd, B.freshErrBd⟩

/-- Check that metadata respects `B.freshErrBd ≤ errBd ≤ B.maxErrBd` and has no wrap-around modulo
`B.P.q info.level.val`. -/
@[expose] def admissibleBootstrapMeta {m : ℕ} (B : BootstrapFloodParams m)
    (info : TrackedMeta B.ℓOut) : Bool :=
  decide (B.freshErrBd ≤ info.errBd ∧ info.errBd ≤ B.maxErrBd ∧
    2 * (info.msgBd + info.errBd) < B.P.q info.level.val)

/-- A plaintext polynomial certified to match its admissible level and `ℓ_∞` budget metadata. -/
structure BootstrapMsg {m : ℕ} (B : BootstrapFloodParams m) where
  /-- Public level and `ℓ_∞` message/error metadata. -/
  info : TrackedMeta B.ℓOut
  /-- Underlying integer negacyclic plaintext polynomial. -/
  poly : Negacyclic ℤ (2 ^ m)
  /-- Coefficientwise `ℓ_∞` bound matching `info.msgBd`. -/
  bound : ∀ i : Fin (2 ^ m), |poly.coeffs i| ≤ (info.msgBd : ℤ)
  /-- Error-budget and no-wrap admissibility guard. -/
  admissible : admissibleBootstrapMeta B info = true

instance {m : ℕ} {B : BootstrapFloodParams m} : DecidableEq (BootstrapMsg B) :=
  fun a b => decidable_of_iff (a.info = b.info ∧ a.poly = b.poly)
    ⟨fun ⟨hi, hp⟩ => by
      cases a
      cases b
      cases hi
      cases hp
      rfl,
     fun h => ⟨congrArg BootstrapMsg.info h, congrArg BootstrapMsg.poly h⟩⟩

/-- Metadata transition before budget and no-wrap gating for `BootstrapOp`. -/
@[expose] def rawBootstrapStepMeta {m : ℕ} (B : BootstrapFloodParams m)
    (op : BootstrapOp (2 ^ m)) (inputs : List (TrackedMeta B.ℓOut)) :
    Option (TrackedMeta B.ℓOut) :=
  let d := 2 ^ m
  match op, inputs with
  | .add, [u₁, u₂] | .sub, [u₁, u₂] =>
      if u₁.level = u₂.level then
        some ⟨u₁.level, u₁.msgBd + u₂.msgBd, u₁.errBd + u₂.errBd⟩
      else none
  | .neg, [u] => some u
  | .mulConst c, [u] =>
      let cBd := polyNormInf c
      some ⟨u.level, d * cBd * u.msgBd, max B.freshErrBd (d * cBd * u.errBd)⟩
  | .mulRelin, [u₁, u₂] =>
      if u₁.level = u₂.level then
        let ksBd := B.P.ksLen u₁.level.val * d * (2 ^ B.P.b - 1) * B.P.kskBound
        some ⟨u₁.level, d * u₁.msgBd * u₂.msgBd,
          max B.freshErrBd
            (d * (u₁.msgBd * u₂.errBd + u₂.msgBd * u₁.errBd + u₁.errBd * u₂.errBd) + ksBd)⟩
      else none
  | .rescale, [u] =>
      if h : 0 < u.level.val then
        let ℓ : Fin (B.ℓOut + 1) := ⟨u.level.val - 1, by omega⟩
        let q := B.P.q u.level.val
        let q' := B.P.q ℓ.val
        some ⟨ℓ,
          (2 * q' * u.msgBd + q) / (2 * q),
          max B.freshErrBd ((2 * q' * u.errBd + q * (2 + d * B.P.secretBound)) / (2 * q))⟩
      else none
  | .bootstrap, [u] =>
      if u.level.val = 0 ∧ u.msgBd + u.errBd ≤ B.bootInBd then
        some ⟨Fin.last B.ℓOut, B.bootScale * u.msgBd,
          max B.freshErrBd (B.bootScale * u.errBd + B.bootErrBd)⟩
      else none
  | _, _ => none

/-- Budget- and no-wrap-gated metadata transition for `BootstrapOp`. -/
@[expose] def bootstrapStepMeta {m : ℕ} (B : BootstrapFloodParams m)
    (op : BootstrapOp (2 ^ m)) (inputs : List (TrackedMeta B.ℓOut)) :
    Option (TrackedMeta B.ℓOut) :=
  (rawBootstrapStepMeta B op inputs).filter (admissibleBootstrapMeta B)

/-- Semantic characterization of `bootstrapStepMeta B op us = some info`. -/
@[simp] theorem bootstrapStepMeta_some_iff {m : ℕ} {B : BootstrapFloodParams m}
    {op : BootstrapOp (2 ^ m)} {us : List (TrackedMeta B.ℓOut)} {info : TrackedMeta B.ℓOut} :
    bootstrapStepMeta B op us = some info ↔
      rawBootstrapStepMeta B op us = some info ∧ admissibleBootstrapMeta B info = true :=
  Option.filter_eq_some_iff

/-- Plaintext semantics of a bootstrapped CKKS operation on `Option`-wrapped admissible messages.
Returns `none` on `none` inputs, wrong arity, level mismatch, level-`0` rescaling, non-level-`0`
or over-range bootstrapping, budget overflow, or modulus wrap-around. -/
@[expose] def bootstrapEvalPlain {m : ℕ} (B : BootstrapFloodParams m)
    (op : BootstrapOp (2 ^ m)) (inputs : List (Option (BootstrapMsg B))) :
    Option (BootstrapMsg B) :=
  let mkPlain (op' : BootstrapOp (2 ^ m)) (us : List (TrackedMeta B.ℓOut))
      (p : TrackedMeta B.ℓOut → Negacyclic ℤ (2 ^ m))
      (hp : ∀ info, rawBootstrapStepMeta B op' us = some info →
        ∀ i : Fin (2 ^ m), |(p info).coeffs i| ≤ (info.msgBd : ℤ)) : Option (BootstrapMsg B) :=
    match h : bootstrapStepMeta B op' us with
    | some info =>
        have ⟨hr, hadm⟩ := bootstrapStepMeta_some_iff.mp h
        some ⟨info, p info, hp info hr, hadm⟩
    | none => none
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      mkPlain .add [x₁.info, x₂.info] (fun _ => x₁.poly + x₂.poly) fun info hr i => by
        dsimp only [rawBootstrapStepMeta] at hr
        split at hr
        · cases hr
          rw [Nat.cast_add, Negacyclic.coeffs_add, Pi.add_apply]
          exact (abs_add_le _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
        · cases hr
  | .sub, [some x₁, some x₂] =>
      mkPlain .sub [x₁.info, x₂.info] (fun _ => x₁.poly - x₂.poly) fun info hr i => by
        dsimp only [rawBootstrapStepMeta] at hr
        split at hr
        · cases hr
          rw [Nat.cast_add, Negacyclic.coeffs_sub, Pi.sub_apply]
          exact (abs_sub _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
        · cases hr
  | .neg, [some x] =>
      mkPlain .neg [x.info] (fun _ => -x.poly) fun info hr i => by
        cases hr
        simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using x.bound i
  | .mulConst c, [some x] =>
      mkPlain (.mulConst c) [x.info] (fun _ => c * x.poly) fun info hr i => by
        cases hr
        exact Negacyclic.abs_mul_coeffs_le (abs_polyNormInf_le c) x.bound i
  | .mulRelin, [some x₁, some x₂] =>
      mkPlain .mulRelin [x₁.info, x₂.info] (fun _ => x₁.poly * x₂.poly) fun info hr i => by
        dsimp only [rawBootstrapStepMeta] at hr
        split at hr
        · cases hr
          exact Negacyclic.abs_mul_coeffs_le x₁.bound x₂.bound i
        · cases hr
  | .rescale, [some x] =>
      mkPlain .rescale [x.info]
        (fun info => roundScalePoly (B.P.q info.level.val) (B.P.q x.info.level.val) x.poly)
        fun info hr i => by
        dsimp only [rawBootstrapStepMeta] at hr
        split at hr
        · cases hr
          exact abs_roundScalePoly_le (B.P.q_pos x.info.level.val) i (x.bound i)
        · cases hr
  | .bootstrap, [some x] =>
      mkPlain .bootstrap [x.info] (fun _ => (B.bootScale : ℤ) • x.poly) fun info hr i => by
        dsimp only [rawBootstrapStepMeta] at hr
        split at hr
        · cases hr
          rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg (Int.natCast_nonneg B.bootScale), Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (x.bound i) (Int.natCast_nonneg B.bootScale)
        · cases hr
  | _, _ => none

/-- Public bootstrapping evaluation keys restricted to the active levels `k ≤ L_top`, omitting the
unused noiseless `s ^ 2` padding entries of `BootstrapKeys` at `k > L_top`. -/
@[ext]
structure BootstrapPublicKeys {m : ℕ} (P : LeveledParams m) (L_top ℓ_out : ℕ)
    (ksC2s ksS2c : KeySwitchSpec) where
  /-- Active relinearization keys for levels `0, …, L_top`. -/
  rlk : (k : Fin (L_top + 1)) → KeySwitchKey (2 ^ m) (P.q k.val) (P.ksLen k.val)
  /-- Power-of-5 rotation keys at `L_top` for `CoeffToSlot`. -/
  rotC2s : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q L_top) ksC2s.ℓ
  /-- Conjugation key at `L_top` for `CoeffToSlot`. -/
  ckC2s : KeySwitchKey (2 ^ m) (P.q L_top) ksC2s.ℓ
  /-- Power-of-5 rotation keys at `ℓ_out` for `SlotToCoeff`. -/
  rotS2c : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q ℓ_out) ksS2c.ℓ

/-- Embed `BootstrapPublicKeys` into `BootstrapKeys` by padding unused levels `k > L_top` with the
secret-independent zero key-switching key `⟨fun _ => ⟨0, 0⟩⟩`. -/
@[expose] def BootstrapPublicKeys.toBootstrapKeys {m L_top ℓ_out : ℕ}
    {P : LeveledParams m} {ksC2s ksS2c : KeySwitchSpec}
    (pk : BootstrapPublicKeys P L_top ℓ_out ksC2s ksS2c) :
    BootstrapKeys P L_top ℓ_out ksC2s ksS2c where
  rlk k := if hk : k ≤ L_top then pk.rlk ⟨k, Nat.lt_succ_of_le hk⟩ else ⟨fun _ => ⟨0, 0⟩⟩
  rotC2s := pk.rotC2s
  ckC2s := pk.ckC2s
  rotS2c := pk.rotS2c

/-- Validity predicate for `BootstrapPublicKeys` under integer secret `s_key` on active levels
`k ≤ L_top`. -/
@[expose] def ValidBootstrapPublicKeys {m L_top ℓ_out : ℕ} {P : LeveledParams m}
    {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (pk : BootstrapPublicKeys P L_top ℓ_out ksC2s ksS2c) : Prop :=
  (∀ i : Fin (2 ^ m), |s_key.coeffs i| ≤ (P.secretBound : ℤ)) ∧
  (∀ k : Fin (L_top + 1), ∃ e : Fin (P.ksLen k.val) → Negacyclic ℤ (2 ^ m),
    IsKSK P.b (castPoly (q := P.q k.val) s_key) ((castPoly (q := P.q k.val) s_key) ^ 2)
      (pk.rlk k) e ∧ ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ)) ∧
  ksC2s.ValidRotKeys (castPoly (q := P.q L_top) s_key) pk.rotC2s ∧
  ksC2s.ValidConjKey (pow_ne_zero m two_ne_zero) (castPoly (q := P.q L_top) s_key) pk.ckC2s ∧
  ksS2c.ValidRotKeys (castPoly (q := P.q ℓ_out) s_key) pk.rotS2c

/-- Homomorphic ciphertext evaluation under active-level bootstrapping keys `pk`, applying the exact
same `bootstrapStepMeta` gate as `bootstrapEvalPlain` and padding `k > L_top` with zero keys inside
`.bootstrap`. -/
@[expose] noncomputable def bootstrapEvalCt {m : ℕ} (B : BootstrapFloodParams m)
    (pk : BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
    (op : BootstrapOp (2 ^ m))
    (inputs : List (Option (LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)))) :
    Option (LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)) :=
  match op, inputs with
  | .add, [some c₁, some c₂] =>
      match bootstrapStepMeta B .add [c₁.info, c₂.info] with
      | some info =>
          if h₁ : c₁.info.level = info.level then
            if h₂ : c₂.info.level = info.level then
              some ⟨info, (h₁ ▸ c₁.ct) + (h₂ ▸ c₂.ct)⟩
            else none
          else none
      | none => none
  | .sub, [some c₁, some c₂] =>
      match bootstrapStepMeta B .sub [c₁.info, c₂.info] with
      | some info =>
          if h₁ : c₁.info.level = info.level then
            if h₂ : c₂.info.level = info.level then
              some ⟨info, (h₁ ▸ c₁.ct) - (h₂ ▸ c₂.ct)⟩
            else none
          else none
      | none => none
  | .neg, [some c] =>
      match bootstrapStepMeta B .neg [c.info] with
      | some info =>
          if h : c.info.level = info.level then
            some ⟨info, -(h ▸ c.ct)⟩
          else none
      | none => none
  | .mulConst c0, [some c] =>
      match bootstrapStepMeta B (.mulConst c0) [c.info] with
      | some info =>
          if h : c.info.level = info.level then
            some ⟨info, Ciphertext.mulConst (castPoly c0) (h ▸ c.ct)⟩
          else none
      | none => none
  | .mulRelin, [some c₁, some c₂] =>
      match bootstrapStepMeta B .mulRelin [c₁.info, c₂.info] with
      | some info =>
          if h₁ : c₁.info.level = info.level then
            if h₂ : c₂.info.level = info.level then
              some ⟨info, mulRelin B.P.b (B.P.ksLen info.level.val)
                (pk.rlk ⟨info.level.val, Nat.lt_of_lt_of_le info.level.isLt (by omega)⟩)
                (h₁ ▸ c₁.ct) (h₂ ▸ c₂.ct)⟩
            else none
          else none
      | none => none
  | .rescale, [some c] =>
      match bootstrapStepMeta B .rescale [c.info] with
      | some info =>
          some ⟨info, CKKS.rescale (B.P.q c.info.level.val) (B.P.q info.level.val) c.ct⟩
      | none => none
  | .bootstrap, [some c] =>
      match bootstrapStepMeta B .bootstrap [c.info] with
      | some info =>
          if h0 : c.info.level.val = 0 then
            if h1 : info.level.val = B.ℓOut then
              let ct0 : Ciphertext (2 ^ m) (B.P.q 0) := h0 ▸ c.ct
              let ctOut : Ciphertext (2 ^ m) (B.P.q info.level.val) :=
                h1.symm ▸ ckksBootstrap B.P pk.toBootstrapKeys B.diags B.chebCoeffs ct0
              some ⟨info, ctOut⟩
            else none
          else none
      | none => none
  | _, _ => none

/-! ### 3. Scheme Definition and Decryption Simulator -/

/-- Unbounded-depth noise-flooded bootstrapped CKKS `ApproxHEScheme` over `Option (BootstrapMsg B)`.
Encryption is symmetric-key (`PK` holds only the active-level slice `BootstrapPublicKeys` projected
from `bootstrapKeysLaw`, omitting unused noiseless `s ^ 2` padding entries at `k > L_top`).
Decryption applies `ckksFloodedDecComp B.smudgeBd` and returns `none` on rejected `none`
ciphertexts. -/
@[expose] noncomputable def ckksBootstrapFloodedScheme {m : ℕ} (B : BootstrapFloodParams m)
    (secretLaw freshErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (B.ℓOut + B.r + B.b + B.s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Option (BootstrapMsg B))
      (Option (LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)))
      (BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
      (Negacyclic ℤ (2 ^ m)) (BootstrapOp (2 ^ m)) (Option (Negacyclic ℤ (2 ^ m))) where
  keyGen :=
    secretLaw.bind fun s =>
      (bootstrapKeysLaw B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c s
        rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw).map fun pk =>
          ⟨⟨fun k => pk.rlk k.val, pk.rotC2s, pk.ckC2s, pk.rotS2c⟩, s⟩
  enc _ s msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        let _ : NeZero (B.P.q x.info.level.val) := ⟨(B.P.q_pos x.info.level.val).ne'⟩
        let sℓ : Negacyclic (ZMod (B.P.q x.info.level.val)) (2 ^ m) := castPoly s
        (PMF.uniformOfFintype (Negacyclic (ZMod (B.P.q x.info.level.val)) (2 ^ m))).bind fun a =>
          freshErrLaw.map fun e => some ⟨x.info, CKKS.encrypt sℓ a x.poly e⟩
  evalPlain := bootstrapEvalPlain B
  evalCt := bootstrapEvalCt B
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some lct => (ProbComp.eval (ckksFloodedDecComp B.smudgeBd (castPoly s) lct.ct)).map some

/-- Plaintext-only flooded decryption simulator for `ckksBootstrapFloodedScheme`. -/
@[expose] noncomputable def ckksBootstrapIdealDec {m : ℕ} (B : BootstrapFloodParams m)
    (_pk : BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
    (msg : Option (BootstrapMsg B)) : PMF (Option (Negacyclic ℤ (2 ^ m))) :=
  match msg with
  | none => PMF.pure none
  | some x => (ProbComp.eval (ckksIdealDecComp B.smudgeBd ⟨x.poly, x.bound⟩)).map some

/-- Phase-error tracking invariant pairing an optional admissible message with an optional leveled
ciphertext under secret key `s`. -/
@[expose] def ValidBootstrapPair {m : ℕ} (B : BootstrapFloodParams m) (s : Negacyclic ℤ (2 ^ m))
    (msg : Option (BootstrapMsg B))
    (ct : Option (LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val))) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some lct =>
      lct.info = x.info ∧
      ∃ e : Negacyclic ℤ (2 ^ m),
        lct.ct.phase (castPoly s) = castPoly (x.poly + e) ∧
        ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (x.info.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

/-! ### 4. Invariant Preservation, Approximate Correctness, and IND-CPA^D Bound -/

private theorem validBootstrapKeys_of_mem_support {m : ℕ} (B : BootstrapFloodParams m)
    {secretLaw freshErrLaw : PMF (Negacyclic ℤ (2 ^ m))}
    {rlkErrLaw : Fin (B.ℓOut + B.r + B.b + B.s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m))}
    {rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m))}
    {ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m))}
    {rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m))}
    (hs : ∀ s ∈ secretLaw.support, ∀ i, |s.coeffs i| ≤ (B.P.secretBound : ℤ))
    (hrlk : ∀ k e, e ∈ (rlkErrLaw k).support → ∀ i, |e.coeffs i| ≤ (B.P.kskBound : ℤ))
    (hrotC : ∀ j e, e ∈ (rotC2sErrLaw j).support → ∀ i, |e.coeffs i| ≤ (B.ksC2s.noiseBound : ℤ))
    (hckC : ∀ e ∈ ckC2sErrLaw.support, ∀ i, |e.coeffs i| ≤ (B.ksC2s.noiseBound : ℤ))
    (hrotS : ∀ j e, e ∈ (rotS2cErrLaw j).support → ∀ i, |e.coeffs i| ≤ (B.ksS2c.noiseBound : ℤ))
    {kp : KeyPair (BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
      (Negacyclic ℤ (2 ^ m))}
    (hkp : kp ∈ (ckksBootstrapFloodedScheme B secretLaw freshErrLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw).keyGen.support) :
    ValidBootstrapPublicKeys kp.sk kp.pk := by
  simp only [ckksBootstrapFloodedScheme, bootstrapKeysLaw, pmf_norm] at hkp
  supp_cases hkp with ⟨s, hs_mem, rlkFin, hrlk_mem, rotC2s, hrotC_mem, ckC2s, hck_mem, rotS2c,
    hrotS_mem, rfl⟩
  let _ : ∀ k : ℕ, NeZero (B.P.q k) := fun k => ⟨(B.P.q_pos k).ne'⟩
  rw [mem_support_pi_iff] at hrlk_mem hrotC_mem hrotS_mem
  refine ⟨hs s hs_mem, fun k => ?_, ⟨B.hq_c2s, fun j => ?_⟩, ⟨B.hq_c2s, ?_⟩,
    ⟨B.hq_s2c, fun j => ?_⟩⟩
  · obtain ⟨e, hph, hm⟩ := exists_isKSK_of_mem_support_kskLaw (hrlk_mem k)
    exact ⟨e, by simpa only [dite_eq_left (Nat.le_of_lt_succ k.isLt)] using hph,
      fun j i => hrlk k (e j) (hm j) i⟩
  · obtain ⟨e, hph, hm⟩ := exists_isKSK_of_mem_support_kskLaw (hrotC_mem j)
    exact ⟨e, hph, fun l i => hrotC j (e l) (hm l) i⟩
  · obtain ⟨e, hph, hm⟩ := exists_isKSK_of_mem_support_kskLaw hck_mem
    exact ⟨e, hph, fun l i => hckC (e l) (hm l) i⟩
  · obtain ⟨e, hph, hm⟩ := exists_isKSK_of_mem_support_kskLaw (hrotS_mem j)
    exact ⟨e, hph, fun l i => hrotS j (e l) (hm l) i⟩

private theorem validBoot_same_bin {m : ℕ} {B : BootstrapFloodParams m}
    {s : Negacyclic ℤ (2 ^ m)} {info : TrackedMeta B.ℓOut}
    {x₁ x₂ : BootstrapMsg B}
    {c₁ c₂ : LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)}
    {h₁ : c₁.info.level = info.level} {h₂ : c₂.info.level = info.level}
    {p : Negacyclic ℤ (2 ^ m)} {hp hadm}
    {f : Ciphertext (2 ^ m) (B.P.q info.level.val) →
      Ciphertext (2 ^ m) (B.P.q info.level.val) → Ciphertext (2 ^ m) (B.P.q info.level.val)}
    (hv₁ : ValidBootstrapPair B s (some x₁) (some c₁))
    (hv₂ : ValidBootstrapPair B s (some x₂) (some c₂))
    (hbody : ∀ (a b : Ciphertext (2 ^ m) (B.P.q info.level.val)) (e₁ e₂ : Negacyclic ℤ (2 ^ m)),
      a.phase (castPoly s) = castPoly (x₁.poly + e₁) →
      b.phase (castPoly s) = castPoly (x₂.poly + e₂) →
      (∀ i, |e₁.coeffs i| ≤ (x₁.info.errBd : ℤ)) →
      (∀ i, |e₂.coeffs i| ≤ (x₂.info.errBd : ℤ)) →
      ∃ e, (f a b).phase (castPoly s) = castPoly (p + e) ∧
        ∀ i, |e.coeffs i| ≤ (info.errBd : ℤ)) :
    ValidBootstrapPair B s (some ⟨info, p, hp, hadm⟩)
      (some ⟨info, f (h₁ ▸ c₁.ct) (h₂ ▸ c₂.ct)⟩) := by
  obtain ⟨_, e₁, hp₁, he₁⟩ := hv₁
  obtain ⟨_, e₂, hp₂, he₂⟩ := hv₂
  exact ⟨rfl, hbody _ _ e₁ e₂
    (cast_ct_phase (moduli := fun ℓ => B.P.q ℓ.val) h₁ s c₁.ct _ hp₁)
    (cast_ct_phase (moduli := fun ℓ => B.P.q ℓ.val) h₂ s c₂.ct _ hp₂) he₁ he₂⟩

private theorem validBoot_eval_rescale {m : ℕ} (B : BootstrapFloodParams m)
    (pk : BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
    {s : Negacyclic ℤ (2 ^ m)} (hs_bd : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ (B.P.secretBound : ℤ))
    {x : BootstrapMsg B} {c : LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)}
    (hv : ValidBootstrapPair B s (some x) (some c)) :
    ValidBootstrapPair B s (bootstrapEvalPlain B .rescale [some x])
      (bootstrapEvalCt B pk .rescale [some c]) := by
  obtain ⟨hc, e, hph, he⟩ := hv
  rcases c with ⟨ci, cct⟩
  dsimp only [bootstrapEvalPlain, bootstrapEvalCt] at hc hph ⊢
  cases hc
  split
  next info hs =>
    simp only [hs, ValidBootstrapPair, true_and]
    exact validPair_rescale_step (freshErrBd := B.freshErrBd) (moduli := fun ℓ => B.P.q ℓ.val)
      (B.P.q_pos _) s x.poly e cct hs_bd hph he
      (Option.dite_none_right_eq_some.mp (bootstrapStepMeta_some_iff.mp hs).1)
  next hs => simp only [hs, ValidBootstrapPair]

private theorem validBoot_eval_bootstrap {m : ℕ} (B : BootstrapFloodParams m)
    (pk : BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
    {s : Negacyclic ℤ (2 ^ m)} (hpk : ValidBootstrapPublicKeys s pk)
    {x : BootstrapMsg B} {c : LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)}
    (hv : ValidBootstrapPair B s (some x) (some c)) :
    ValidBootstrapPair B s (bootstrapEvalPlain B .bootstrap [some x])
      (bootstrapEvalCt B pk .bootstrap [some c]) := by
  obtain ⟨hc, e, hph, he⟩ := hv
  rcases c with ⟨ci, cct⟩
  dsimp only [bootstrapEvalPlain, bootstrapEvalCt] at hc hph ⊢
  cases hc
  split
  next info hs =>
    obtain ⟨⟨h0, hbd⟩, hinfo⟩ :=
      Option.ite_none_right_eq_some.mp (bootstrapStepMeta_some_iff.mp hs).1
    cases Option.some.inj hinfo
    have h1 : (Fin.last B.ℓOut).val = B.ℓOut := Fin.val_last B.ℓOut
    simp only [hs, h0, h1, ↓reduceDIte, ValidBootstrapPair, true_and]
    let pkFull : BootstrapKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c :=
      ⟨fun k => if hk : k ≤ B.ℓOut + B.r + B.b + B.s + 1 then pk.rlk ⟨k, Nat.lt_succ_of_le hk⟩
        else kskEncrypt B.P.b (castPoly s) (castPoly s ^ 2) 0 0, pk.rotC2s, pk.ckC2s, pk.rotS2c⟩
    have hfull : ValidBootstrapKeys s pkFull := ⟨⟨hpk.1, fun k => by
      by_cases hk : k ≤ B.ℓOut + B.r + B.b + B.s + 1
      · simpa [pkFull, hk] using hpk.2.1 ⟨k, Nat.lt_succ_of_le hk⟩
      · exact ⟨0, by simpa [pkFull, hk] using isKSK_kskEncrypt B.P.b _ _ 0 0, fun _ _ => by simp⟩⟩,
      hpk.2.2⟩
    obtain ⟨e_out, hph_out, hbd_out⟩ := ckksBootstrap_phase_coeff_error_le B.hm B.hBv
      B.P s pkFull hfull B.diags B.chebCoeffs B.hBr B.hK B.hdiags B.happrox B.hbootErr (h0 ▸ cct)
      x.poly e hbd x.bound he (cast_ct_phase (moduli := B.P.q) h0 s cct _ hph)
    have hcongr := ckksBootstrap_congr_rlk B.P (k₁ := pk.toBootstrapKeys) (k₂ := pkFull)
      (fun k hk => by simp only [BootstrapPublicKeys.toBootstrapKeys, pkFull, dite_eq_left hk])
      rfl rfl rfl B.diags B.chebCoeffs (h0 ▸ cct)
    rw [← hcongr] at hph_out
    exact ⟨e_out, cast_ct_phase (moduli := B.P.q) h1.symm s _ _ hph_out, fun i =>
      (hbd_out i).trans (by exact_mod_cast le_max_right _ _)⟩
  next hnone => simp only [hnone, ValidBootstrapPair]

private theorem validBoot_eval_un {m : ℕ} (B : BootstrapFloodParams m)
    (pk : BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
    {s : Negacyclic ℤ (2 ^ m)} (hpk : ValidBootstrapPublicKeys s pk) (op : BootstrapOp (2 ^ m))
    {x : BootstrapMsg B} {c : LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)}
    (hv : ValidBootstrapPair B s (some x) (some c)) :
    ValidBootstrapPair B s (bootstrapEvalPlain B op [some x])
      (bootstrapEvalCt B pk op [some c]) := by
  cases op with
  | rescale => exact validBoot_eval_rescale B pk hpk.1 hv
  | bootstrap => exact validBoot_eval_bootstrap B pk hpk hv
  | neg | mulConst _ =>
    rcases c with ⟨ci, cct⟩
    obtain ⟨hc, e, hph, he⟩ := hv
    cases hc
    dsimp only [bootstrapEvalPlain, bootstrapEvalCt]
    split
    · next info hs =>
      cases Option.some.inj (bootstrapStepMeta_some_iff.mp hs).1
      simp only [hs, ↓reduceDIte, ValidBootstrapPair, true_and]
      first
        | exact ⟨-e, by rw [Ciphertext.phase_neg, hph, ← map_neg, neg_add],
            fun i => by simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using he i⟩
        | exact ⟨_ * e, by rw [Ciphertext.phase_mulConst, hph, ← map_mul, mul_add],
            fun i => (Negacyclic.abs_mul_coeffs_le (abs_polyNormInf_le _) he i).trans
              (Int.ofNat_le.mpr (le_max_right _ _))⟩
    · next hs => simp only [hs, ValidBootstrapPair]
  | _ => trivial

/-- Preservation of `ValidBootstrapPair` across every homomorphic operation `op : BootstrapOp`,
including `bootstrap` (`0 → ℓOut`). -/
theorem validBootstrapPair_eval {m : ℕ} (B : BootstrapFloodParams m)
    {pk : BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c}
    {s : Negacyclic ℤ (2 ^ m)} (hpk : ValidBootstrapPublicKeys s pk) (op : BootstrapOp (2 ^ m))
    (ms : List (Option (BootstrapMsg B)))
    (cts : List (Option (LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val))))
    (h : List.Forall₂ (ValidBootstrapPair B s) ms cts) :
    ValidBootstrapPair B s (bootstrapEvalPlain B op ms) (bootstrapEvalCt B pk op cts) := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    exact validBoot_eval_un B pk hpk op h1
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rename_i x₁ x₂ c₁ c₂
    cases op <;> dsimp only [bootstrapEvalPlain, bootstrapEvalCt] <;> first | trivial | split
    all_goals first
      | (next hs => simp only [h1.1, h2.1, hs, ValidBootstrapPair])
      | (next hs =>
          obtain ⟨hl, hinfo⟩ :=
            Option.ite_none_right_eq_some.mp (bootstrapStepMeta_some_iff.mp hs).1
          cases Option.some.inj hinfo
          simp only [h1.1, h2.1, hs, hl.symm, ↓reduceDIte]
          first
            | exact validBoot_same_bin h1 h2 fun _ _ e₁ e₂ hp₁ hp₂ he₁ he₂ => ⟨e₁ + e₂,
                by rw [Ciphertext.phase_add, hp₁, hp₂, ← map_add, add_add_add_comm],
                fun i => (abs_add_le _ _).trans (by exact_mod_cast add_le_add (he₁ i) (he₂ i))⟩
            | exact validBoot_same_bin h1 h2 fun _ _ e₁ e₂ hp₁ hp₂ he₁ he₂ => ⟨e₁ - e₂,
                by rw [Ciphertext.phase_sub, hp₁, hp₂, ← map_sub, add_sub_add_comm],
                fun i => (abs_sub _ _).trans (by exact_mod_cast add_le_add (he₁ i) (he₂ i))⟩
            | refine validBoot_same_bin h1 h2 fun _ _ e₁ e₂ hp₁ hp₂ he₁ he₂ => by
                let _ : NeZero (B.P.q x₁.info.level.val) := ⟨(B.P.q_pos x₁.info.level.val).ne'⟩
                obtain ⟨e_r, hrlk, hre⟩ := hpk.2.1
                  ⟨x₁.info.level.val, Nat.lt_of_lt_of_le x₁.info.level.isLt (by omega)⟩
                obtain ⟨e, hph, hbd⟩ := mulRelin_phase_coeff_error_le (B.P.q_le_gadget _) s
                  (pk.rlk _) e_r hrlk hre hp₁ hp₂ x₁.bound x₂.bound he₁ he₂
                exact ⟨e, hph, fun i => (hbd i).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩)
  · cases op <;> simp only [bootstrapEvalPlain, bootstrapEvalCt, ValidBootstrapPair]

private theorem boot_admissible_nowrap_real {m : ℕ} {B : BootstrapFloodParams m}
    (x : BootstrapMsg B) {ℓ : Fin (B.ℓOut + 1)} (hlv : ℓ = x.info.level)
    {e : Negacyclic ℤ (2 ^ m)} (he : ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (x.info.errBd : ℤ))
    (i : Fin (2 ^ m)) :
    |((x.poly + e).coeffs i : ℝ)| < (B.P.q ℓ.val : ℝ) / 2 := by
  have hadm := of_decide_eq_true x.admissible
  rw [hlv, Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
  cast_linarith [x.bound i, he i, hadm.2.2, abs_add_le (x.poly.coeffs i : ℝ) (e.coeffs i : ℝ)]

/-- Paired approximate correctness for `ckksBootstrapFloodedScheme`: for any tracked admissible
message `x` and ciphertext `lct` satisfying `ValidBootstrapPair`, every supported flooded decryption
output `y` has coefficientwise error `≤ x.info.errBd + B.smudgeBd` and, for `0 < Δ`, complex-slot
`CKKS.decode` error `≤ 2 ^ m * (x.info.errBd + B.smudgeBd) / Δ`. -/
theorem ckksBootstrapFlooded_dec_error_le {m : ℕ} (B : BootstrapFloodParams m)
    (secretLaw freshErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (B.ℓOut + B.r + B.b + B.s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (s : Negacyclic ℤ (2 ^ m)) (x : BootstrapMsg B)
    (lct : LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val))
    (hv : ValidBootstrapPair B s (some x) (some lct))
    {y : Option (Negacyclic ℤ (2 ^ m))}
    (hy : y ∈ ((ckksBootstrapFloodedScheme B secretLaw freshErrLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw).dec s (some lct)).support) :
    ∃ yp : Negacyclic ℤ (2 ^ m), y = some yp ∧
      (∀ i : Fin (2 ^ m), |(yp - x.poly).coeffs i| ≤ (x.info.errBd : ℤ) + (B.smudgeBd : ℤ)) ∧
      (∀ {Δ : ℝ}, 0 < Δ → ∀ j : Fin (2 ^ m / 2),
        ‖CKKS.decode (pow_ne_zero m two_ne_zero) Δ yp j -
          CKKS.decode (pow_ne_zero m two_ne_zero) Δ x.poly j‖ ≤
          ((2 ^ m : ℕ) : ℝ) * ((x.info.errBd : ℝ) + (B.smudgeBd : ℝ)) / Δ) := by
  obtain ⟨hlv, e, hph, he⟩ := hv
  dsimp only [ckksBootstrapFloodedScheme] at hy
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨yp, hyp, rfl⟩ := hy
  have hnw := boot_admissible_nowrap_real x (congrArg TrackedMeta.level hlv) he
  exact ⟨yp, rfl,
    ckksFloodedDecComp_coeff_error_le (castPoly s) lct.ct x.poly e hph hnw he hyp,
    fun hΔ j => ckksFloodedDecComp_decode_error_le (pow_ne_zero m two_ne_zero) hΔ
      (castPoly s) lct.ct x.poly e hph hnw he hyp j⟩

/-- Noise-flooding `IND-CPA^D` statistical-simulation bound for the bootstrapped CKKS scheme
`ckksBootstrapFloodedScheme`: for any `q_D`-decryption-query adversary `A`, the two-world
`IND-CPA^D` advantage is bounded by `indCPADSimAdvantage` plus
`2 * q_D * (2 ^ m * B.maxErrBd / (2 * B.smudgeBd + 1))`. This is a statistical-simulation step, not
an end-to-end computational `IND-CPA^D` theorem (see `## Scope`). -/
theorem indCPADAdvantage_ckksBootstrapFlooded_le {m : ℕ} (B : BootstrapFloodParams m)
    (secretLaw freshErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (B.ℓOut + B.r + B.b + B.s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (hs : ∀ s ∈ secretLaw.support, ∀ i, |s.coeffs i| ≤ (B.P.secretBound : ℤ))
    (hfresh : ∀ e ∈ freshErrLaw.support, ∀ i, |e.coeffs i| ≤ (B.freshErrBd : ℤ))
    (hrlk : ∀ k e, e ∈ (rlkErrLaw k).support → ∀ i, |e.coeffs i| ≤ (B.P.kskBound : ℤ))
    (hrotC : ∀ j e, e ∈ (rotC2sErrLaw j).support → ∀ i, |e.coeffs i| ≤ (B.ksC2s.noiseBound : ℤ))
    (hckC : ∀ e ∈ ckC2sErrLaw.support, ∀ i, |e.coeffs i| ≤ (B.ksC2s.noiseBound : ℤ))
    (hrotS : ∀ j e, e ∈ (rotS2cErrLaw j).support → ∀ i, |e.coeffs i| ≤ (B.ksS2c.noiseBound : ℤ))
    (A : INDCPADAdversary (Option (BootstrapMsg B))
      (Option (LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)))
      (BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
      (BootstrapOp (2 ^ m)) (Option (Negacyclic ℤ (2 ^ m))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (ckksBootstrapFloodedScheme B secretLaw freshErrLaw rlkErrLaw rotC2sErrLaw
        ckC2sErrLaw rotS2cErrLaw) A ≤
      indCPADSimAdvantage (ckksBootstrapFloodedScheme B secretLaw freshErrLaw rlkErrLaw
        rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw) (ckksBootstrapIdealDec B) A +
      2 * (q_D : ℝ≥0) * (((2 ^ m : ℝ≥0) * B.maxErrBd) / (2 * B.smudgeBd + 1 : ℝ≥0)) := by
  let sch := ckksBootstrapFloodedScheme B secretLaw freshErrLaw rlkErrLaw rotC2sErrLaw
    ckC2sErrLaw rotS2cErrLaw
  have h := indCPADAdvantage_option_le sch (ckksBootstrapIdealDec B)
    (fun pk s => ValidBootstrapPublicKeys s pk) (ValidBootstrapPair B)
    (fun x => x.info.errBd) (2 ^ m) B.maxErrBd (2 * B.smudgeBd + 1 : ℝ≥0)
    (fun _ hkp => validBootstrapKeys_of_mem_support B hs hrlk hrotC hckC hrotS hkp)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ s x ct _ hct => by
      dsimp only [sch, ckksBootstrapFloodedScheme] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      exact ⟨rfl, e, CKKS.phase_encrypt _ _ _ _,
        fun i => (hfresh e he i).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk hf => validBootstrapPair_eval B hpk op ms cts hf)
    (fun _ _ => CloseTo.refl _)
    (fun _ s x lct _ hvp => by
      obtain ⟨hlv, e, hph, he⟩ := hvp
      have hnw := boot_admissible_nowrap_real x (congrArg TrackedMeta.level hlv) he
      dsimp only [sch, ckksBootstrapFloodedScheme, ckksBootstrapIdealDec]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (closeTo_ckksFloodedDec_ideal (B_sm := B.smudgeBd) (castPoly s) lct.ct
          ⟨x.poly, x.bound⟩ e hph hnw he).map some)
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

/-! ### 5. Unflooded `smudgeBd = 0` Key-Recovery Separation -/

private def bootZeroMsg {m : ℕ} {B : BootstrapFloodParams m} (m₀ : BootstrapMsg B) :
    BootstrapMsg B :=
  ⟨m₀.info, 0, fun _ => by simp, m₀.admissible⟩

/-- Unbounded 2-Enc/1-Dec equal-metadata key-recovery adversary against `ckksBootstrapFloodedScheme`
when `smudgeBd = 0`: queries `Enc(zeroMsg, zeroMsg)` (metadata `m₀.info`), decrypts entry `0` to
obtain the exact centered-lift phase, recovers the secret key via `tryRecoverSecret` whenever the
mask is invertible, queries `Enc(m₀, m₁)`, and checks proximity via `matchesTarget`. Carries no
`IsOraclePPT` witness. -/
noncomputable def bootstrapUnfloodedAdversary {m : ℕ} {B : BootstrapFloodParams m}
    (m₀ m₁ : BootstrapMsg B) :
    INDCPADAdversary (Option (BootstrapMsg B))
      (Option (LeveledCt (2 ^ m) B.ℓOut (fun ℓ => B.P.q ℓ.val)))
      (BootstrapPublicKeys B.P (B.ℓOut + B.r + B.b + B.s + 1) B.ℓOut B.ksC2s B.ksS2c)
      (BootstrapOp (2 ^ m)) (Option (Negacyclic ℤ (2 ^ m))) :=
  fun _ => liMicciancioProgram (some (bootZeroMsg m₀)) (some m₀) (some m₁) fun ct₀ yOpt ct₁ =>
    match ct₀, yOpt, ct₁ with
    | some c₀, some (some y), some c₁ =>
        if hlv : c₁.info.level = c₀.info.level then
          match tryRecoverSecret c₀.ct y with
          | some sHat => matchesTarget m₀.info.errBd m₁.poly sHat (hlv ▸ c₁.ct)
          | none => false
        else false
    | _, _, _ => false

/-- `bootstrapUnfloodedAdversary` makes at most `1` decryption query (`DecQueryBounded _ 1`). -/
theorem decQueryBounded_bootstrapUnfloodedAdversary {m : ℕ} {B : BootstrapFloodParams m}
    (m₀ m₁ : BootstrapMsg B) :
    DecQueryBounded (bootstrapUnfloodedAdversary m₀ m₁) 1 :=
  fun _ => isCostBounded_liMicciancioProgram (some (bootZeroMsg m₀)) (some m₀) (some m₁) _

private theorem ckksFloodedDecComp_zero_eq_pure {d q : ℕ}
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    ProbComp.eval (ckksFloodedDecComp 0 s ct) = PMF.pure (centerLiftPoly (ct.phase s)) := by
  have h0 : polyUniformPMF d 0 = PMF.pure 0 := by
    ext p
    rw [polyUniformPMF_apply, PMF.pure_apply]
    by_cases hp : p = 0
    · simp [hp]
    · rw [Nat.cast_zero, ite_eq_right (fun h =>
        hp (Negacyclic.ext (funext fun i => abs_nonpos_iff.mp (h i)))), ite_eq_right hp]
  have hmap : ProbComp.eval (ckksFloodedDecComp 0 s ct) =
      (polyUniformPMF d 0).map (fun x => centerLiftPoly (ct.phase s) + x) := by
    simp only [ckksFloodedDecComp, polyUniformPMF, pmf_norm, PMF.map, Function.comp_def]
  rw [hmap, h0]
  simp only [PMF.map, PMF.pure_bind, Function.comp_def, add_zero]

private theorem boot_unflooded_dec_pair {m : ℕ} {B : BootstrapFloodParams m}
    (b : Bool) (m₀ m₁ : BootstrapMsg B) (hm_eq : m₀.info.level = m₁.info.level)
    (hsep : ∃ i : Fin (2 ^ m), 2 * (m₀.info.errBd : ℤ) < |m₁.poly.coeffs i - m₀.poly.coeffs i|)
    (s a₀ : Negacyclic (ZMod (B.P.q m₀.info.level.val)) (2 ^ m)) (e₀ : Negacyclic ℤ (2 ^ m))
    (a₁ : Negacyclic (ZMod (B.P.q m₀.info.level.val)) (2 ^ m)) (e₁ : Negacyclic ℤ (2 ^ m))
    (he₁ : ∀ i : Fin (2 ^ m), |e₁.coeffs i| ≤ (m₀.info.errBd : ℤ))
    (he₁_m₁ : ∀ i : Fin (2 ^ m), |e₁.coeffs i| ≤ (m₁.info.errBd : ℤ))
    [DecidablePred (IsUnit : Negacyclic (ZMod (B.P.q m₀.info.level.val)) (2 ^ m) → Prop)] :
    let c₀ := CKKS.encrypt s a₀ 0 e₀
    let c₁ := CKKS.encrypt s a₁ (if b then m₁ else m₀).poly e₁
    (match tryRecoverSecret c₀ (centerLiftPoly (c₀.phase s)) with
      | some sHat => matchesTarget m₀.info.errBd m₁.poly sHat c₁
      | none => false) = (decide (IsUnit a₀) && b) := by
  by_cases ha : IsUnit a₀
  · obtain ⟨u, rfl⟩ := ha
    dsimp only
    rw [tryRecoverSecret_unit_encrypt]
    have hnw₀ := boot_admissible_nowrap_real m₀ rfl he₁
    have hnw₁ := boot_admissible_nowrap_real m₁ hm_eq he₁_m₁
    cases b <;> simp [matchesTarget_encrypt_false he₁ hnw₀ hsep,
      matchesTarget_encrypt_true he₁ hnw₁, u.isUnit]
  · simp [tryRecoverSecret, CKKS.encrypt_eq, ha]

/-- Exact advantage of `bootstrapUnfloodedAdversary` on `ckksBootstrapFloodedScheme` when
`B.smudgeBd = 0`: for any two same-level admissible messages `m₀, m₁`
(`m₀.info.level = m₁.info.level`) separated by more than `2 * m₀.info.errBd` in some coordinate,
the 2-Enc/1-Dec unbounded adversary achieves advantage exactly
`unitFraction (Negacyclic (ZMod (B.P.q m₀.info.level.val)) (2 ^ m))` (strictly positive for every
`q > 0`), showing that nonzero smudging is necessary. -/
theorem indCPADAdvantage_ckksBootstrap_unflooded_eq {m : ℕ} (B : BootstrapFloodParams m)
    (hsm : B.smudgeBd = 0)
    (secretLaw freshErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (B.ℓOut + B.r + B.b + B.s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (m₀ m₁ : BootstrapMsg B) (hm_eq : m₀.info.level = m₁.info.level)
    (hfresh : ∀ e ∈ freshErrLaw.support, ∀ i, |e.coeffs i| ≤ (B.freshErrBd : ℤ))
    (hsep : ∃ i : Fin (2 ^ m), 2 * (m₀.info.errBd : ℤ) < |m₁.poly.coeffs i - m₀.poly.coeffs i|) :
    indCPADAdvantage (ckksBootstrapFloodedScheme B secretLaw freshErrLaw rlkErrLaw rotC2sErrLaw
        ckC2sErrLaw rotS2cErrLaw) (bootstrapUnfloodedAdversary m₀ m₁) =
      letI : NeZero (B.P.q m₀.info.level.val) := ⟨(B.P.q_pos m₀.info.level.val).ne'⟩
      unitFraction (Negacyclic (ZMod (B.P.q m₀.info.level.val)) (2 ^ m)) := by
  classical
  let _ : NeZero (B.P.q m₀.info.level.val) := ⟨(B.P.q_pos m₀.info.level.val).ne'⟩
  let sch := ckksBootstrapFloodedScheme B secretLaw freshErrLaw rlkErrLaw rotC2sErrLaw
    ckC2sErrLaw rotS2cErrLaw
  let A := bootstrapUnfloodedAdversary m₀ m₁
  have hdec0 : ∀ s (ct : Ciphertext (2 ^ m) (B.P.q m₀.info.level.val)),
      ProbComp.eval (ckksFloodedDecComp B.smudgeBd s ct) = PMF.pure (centerLiftPoly (ct.phase s)) :=
    hsm ▸ ckksFloodedDecComp_zero_eq_pure
  have herr_m : ∀ e ∈ freshErrLaw.support, ∀ i, |e.coeffs i| ≤ (m₀.info.errBd : ℤ) :=
    fun e he i => (hfresh e he i).trans (Int.ofNat_le.mpr (of_decide_eq_true m₀.admissible).1)
  have herr_m₁ : ∀ e ∈ freshErrLaw.support, ∀ i, |e.coeffs i| ≤ (m₁.info.errBd : ℤ) :=
    fun e he i => (hfresh e he i).trans (Int.ofNat_le.mpr (of_decide_eq_true m₁.admissible).1)
  have hrun (b : Bool) (kp : KeyPair _ (Negacyclic ℤ (2 ^ m))) :
      (ProbOracleComp.runWith (indCPADOracle sch kp.pk kp.sk b) (A kp.pk) ⟨[]⟩).map Prod.fst =
        (PMF.uniformOfFintype (Negacyclic (ZMod (B.P.q m₀.info.level.val)) (2 ^ m))).map
          fun a₀ => decide (IsUnit a₀) && b := by
    have hstep := fun a₀ e₀ a₁ e₁ (he₁ : e₁ ∈ freshErrLaw.support) =>
      boot_unflooded_dec_pair b m₀ m₁ hm_eq hsep (castPoly kp.sk) a₀ e₀ a₁ e₁
        (herr_m e₁ he₁) (herr_m₁ e₁ he₁)
    rcases m₀ with ⟨⟨lv₀, mb₀, eb₀⟩, p₀, b₀, a₀'⟩
    rcases m₁ with ⟨⟨lv₁, mb₁, eb₁⟩, p₁, b₁, a₁'⟩
    dsimp only at hm_eq
    subst hm_eq
    cases b <;>
    · simp only [A, bootstrapUnfloodedAdversary, liMicciancioProgram, indCPADOracle, sch,
        ckksBootstrapFloodedScheme, bootZeroMsg, hdec0, runWith_norm, pmf_norm, List.nil_append,
        List.getElem?_cons_zero, ↓reduceIte, Bool.false_eq_true, ↓reduceDIte, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun a₀ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₀ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ => congrArg PMF.pure ?_)
      have h := hstep a₀ e₀ a₁ e₁ he₁
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true] at h
      refine Eq.trans ?_ (h.trans (by simp only [Bool.and_false, Bool.and_true]))
      cases tryRecoverSecret (CKKS.encrypt (castPoly kp.sk) a₀ 0 e₀)
        (centerLiftPoly (Ciphertext.phase (castPoly kp.sk)
          (CKKS.encrypt (castPoly kp.sk) a₀ 0 e₀))) <;> rfl
  have hfalse : Game.succProbability (indCPADRealGame sch false A) = 0 :=
    Game.succProbability_eq_zero_of_support fun x hx => by
      simp only [indCPADRealGame, pmf_norm, hrun false] at hx
      supp_cases hx with ⟨_, _, a₀, _, rfl⟩
      simp
  have htrue : indCPADRealGame sch true A =
      (PMF.uniformOfFintype (Negacyclic (ZMod (B.P.q m₀.info.level.val)) (2 ^ m))).map
        fun a₀ => decide (IsUnit a₀) := by
    simp only [indCPADRealGame, pmf_norm, hrun true, Bool.and_true, PMF.bind_const]
  rw [indCPADAdvantage, Game.advantage, hfalse, htrue, NNReal.nnDist_eq, zero_tsub, tsub_zero,
    max_eq_right zero_le, uniform_map_decide_isUnit_true]

/-! ### 6. Concrete Closed Witnesses -/

private theorem bootInd_step_ratio (k : ℕ) :
    ((2 ^ (80 + 180 * k) : ℕ) : ℝ) / ((2 ^ (80 + 180 * (k + 1)) : ℕ) : ℝ) =
      1 / (2 : ℝ) ^ 180 := by
  have he : 80 + 180 * (k + 1) = (80 + 180 * k) + 180 := by omega
  rw [he, pow_add 2 (80 + 180 * k) 180, Nat.cast_mul, div_mul_eq_div_div,
    div_self (by positivity), Nat.cast_pow, Nat.cast_ofNat]

private noncomputable def bootIndCheb : Fin (2 ^ (2 + 0)) → ℝ :=
  let α := Real.pi / (2 : ℝ) ^ 17
  let β := -Real.pi / (2 : ℝ) ^ 21
  ![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]

private theorem bootIndCheb_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum bootIndCheb y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 20)| ≤ 1 / (2 : ℝ) ^ 64 := by
  have hθ : (2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 20 =
      (Real.pi / (2 : ℝ) ^ 17) * y + (-Real.pi / (2 : ℝ) ^ 21) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hθ]
  exact (chebSum_deg2_cos_sub_le (Real.pi / (2 : ℝ) ^ 17) (-Real.pi / (2 : ℝ) ^ 21)
    (1 / (2 : ℝ) ^ 15) y hy (by
      rw [abs_of_pos (by positivity), abs_of_neg (by nlinarith [Real.pi_pos])]
      nlinarith [Real.pi_lt_d2]) (by norm_num)).trans (by norm_num)

private theorem bootInd_cheb_coeffs_le :
    |bootIndCheb 0| ≤ 1 ∧ |bootIndCheb 1| ≤ 1 / 16 ∧ |bootIndCheb 2| ≤ 1 / 16 ∧
      bootIndCheb 3 = 0 := by
  have h1 := Real.pi_pos
  have h2 := Real.pi_lt_four
  refine ⟨?_, ?_, ?_, rfl⟩ <;>
    simp only [bootIndCheb, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, abs_le] <;>
    constructor <;> nlinarith

private theorem bootInd_da_step (P : LeveledParams 1)
    (hq : ∀ k, P.q k = 2 ^ (80 + 180 * k)) (hΔ : ∀ j, P.Δ j = (2 : ℝ) ^ 180)
    (hlen : ∀ j, P.ksLen j = 80 + 180 * j) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) (k : ℕ) (hk : k < 20) (x : ℝ)
    (hx1 : (2 : ℝ) ^ 110 ≤ x) (hx2 : x ≤ (2 : ℝ) ^ 160) :
    x ≤ 2 * mulRescaleErr P (1 + k) 1 1 x x + 1 / 2 ∧
      2 * mulRescaleErr P (1 + k) 1 1 x x + 1 / 2 ≤ (17 / 4 : ℝ) * x := by
  have hrat : (P.q (1 + k) : ℝ) / (P.q (1 + k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180 := by
    simpa only [hq] using bootInd_step_ratio (1 + k)
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, hrat, hΔ, hlen, hb, hks, hs,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.reducePow, Nat.reduceSub]
  have hkR : (k : ℝ) ≤ 20 := by exact_mod_cast hk.le
  constructor <;> nlinarith [sq_nonneg x]

private theorem bootInd_bsgs_bounds (P : LeveledParams 1)
    (hq : ∀ k, P.q k = 2 ^ (80 + 180 * k)) (hΔ : ∀ j, P.Δ j = (2 : ℝ) ^ 180)
    (hlen : ∀ j, P.ksLen j = 80 + 180 * j) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) :
    let E_c2s := 2 * (((2 ^ 1 / 2 : ℕ) : ℝ) * 2 * (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
      (|P.Δ 24 / (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 1 / 2 : ℕ) : ℝ) +
        ((2 ^ 1 / 2 : ℕ) : ℝ) * 2) *
        (((2 ^ 1 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 1 : ℕ) : ℝ) *
          ((2 ^ 1 - 1 : ℕ) : ℝ) * 1)) +
      ((2 ^ 1 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 1 : ℕ) : ℝ) *
        ((2 ^ 1 - 1 : ℕ) : ℝ) * 1
    (2 : ℝ) ^ 110 ≤ ckksChebBSGSErr P 2 0 21 E_c2s bootIndCheb +
        P.Δ 21 * (1 / (2 : ℝ) ^ 64) ∧
      ckksChebBSGSErr P 2 0 21 E_c2s bootIndCheb +
        P.Δ 21 * (1 / (2 : ℝ) ^ 64) ≤ 3 * (2 : ℝ) ^ 116 := by
  have hrat : ∀ j, (P.q j : ℝ) / (P.q (j + 1) : ℝ) = 1 / (2 : ℝ) ^ 180 := fun j => by
    simpa only [hq] using bootInd_step_ratio j
  obtain ⟨hc0, hc1, hc2, hc3⟩ := bootInd_cheb_coeffs_le
  have hc3' : |bootIndCheb 3| ≤ 0 := by rw [hc3, abs_zero]
  simp only [ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, dropErr, mulRescaleErr,
    rescaleNoise, rescaleNoiseOfBound, hrat, hΔ, hlen, hb, hks, hs, Finset.sum_fin_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.reducePow, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat]
  norm_num
  constructor <;> linarith [hc0, hc1, hc2, hc3', abs_nonneg (bootIndCheb 0),
    abs_nonneg (bootIndCheb 1), abs_nonneg (bootIndCheb 2), abs_nonneg (bootIndCheb 3)]

private theorem bootInd_err_le (P : LeveledParams 1)
    (hq : ∀ k, P.q k = 2 ^ (80 + 180 * k)) (hΔ : ∀ j, P.Δ j = (2 : ℝ) ^ 180)
    (hlen : ∀ j, P.ksLen j = 80 + 180 * j) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) :
    ckksBootstrapErr P 2 0 20 1 (P.q 0) (2 ^ 68)
      ⟨1, P.ksLen 24, 1⟩ ⟨1, P.ksLen 1, 1⟩
      bootIndCheb ((2 : ℝ) ^ 82) ((2 ^ 180 : ℕ) : ℝ) 2 2 (1 / (2 : ℝ) ^ 64) ≤
      ((2 ^ 238 : ℕ) : ℝ) := by
  have hq0 : P.q 0 = 2 ^ 80 := hq 0
  obtain ⟨hE0_lo, hE0_hi⟩ := bootInd_bsgs_bounds P hq hΔ hlen hb hks hs
  simp only [hΔ, hlen, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv,
    Nat.cast_one, Nat.cast_ofNat] at hE0_lo hE0_hi
  norm_num at hE0_lo hE0_hi
  have hda : doubleAngleErr P 20 1
      (ckksChebBSGSErr P 2 0 21 5577662679689835594253627694340032 bootIndCheb +
        83076749736557242056487941267521536) ≤ (17 / 4 : ℝ) ^ 20 * (3 * (2 : ℝ) ^ 116) :=
    (doubleAngleErr_le_pow_mul P (α := 17 / 4) (E_max := (2 : ℝ) ^ 160) (by norm_num)
      20 1 (by linarith) (by nlinarith [hE0_hi]) fun k hk x h1 h2 =>
        bootInd_da_step P hq hΔ hlen hb hks hs k hk x (by linarith) h2).trans
      (mul_le_mul_of_nonneg_left (by linarith : _ ≤ 3 * (2 : ℝ) ^ 116) (by positivity))
  have hsc_pos : 0 < (((2 ^ 180 : ℕ) : ℝ) * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 : ℝ) :=
    by positivity
  have hsc_le : (((2 ^ 180 : ℕ) : ℝ) * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 : ℝ) ≤
      (2 : ℝ) ^ 80 / 6 := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 ^ 80) (by norm_num)
      (by linarith [Real.pi_gt_three] : (6 : ℝ) ≤ 2 * Real.pi)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hdiv ⊢
    linarith
  have hsc_abs : |(((2 ^ 180 : ℕ) : ℝ) * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 : ℝ)| ≤
      (2 : ℝ) ^ 80 / 6 := (abs_of_pos hsc_pos).le.trans hsc_le
  have hprod := (mul_le_mul_of_nonneg_left hda hsc_pos.le).trans
    (mul_le_mul_of_nonneg_right hsc_le (by positivity))
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  simp only [ckksBootstrapErr, hq0, hΔ, hlen, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
    Nat.reduceSub, Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat] at hda hprod hsc_abs ⊢
  nlinarith

private noncomputable def bootIndParams : BootstrapFloodParams 1 :=
  let P : LeveledParams 1 :=
    { q := fun k => 2 ^ (80 + 180 * k)
      q_pos := fun _ => by positivity
      Δ := fun _ => (2 : ℝ) ^ 180
      Δ_pos := fun _ => by positivity
      scale_step := fun k => by
        rw [bootInd_step_ratio k, one_div]
        ring
      b := 1
      ksLen := fun k => 80 + 180 * k
      q_le_gadget := fun _ => by simp
      kskBound := 1
      secretBound := 1
      freshBound := 2 }
  let Δ_c2s := P.Δ 24 / (2 * (2 : ℝ) ^ 82)
  let Δ_s2c := ((2 ^ 180 : ℕ) : ℝ) * ((P.q 0 : ℝ) / (2 * Real.pi)) / P.Δ 1
  { P := P
    b := 2
    s := 0
    r := 20
    ℓOut := 1
    ksC2s := ⟨1, P.ksLen 24, 1⟩
    ksS2c := ⟨1, P.ksLen 1, 1⟩
    diags :=
      ⟨fun hi k => encode (by decide) Δ_c2s fun j => (slotToCoeffMat 1 hi).conjTranspose j (j + k),
       fun hi k => encode (by decide) Δ_s2c fun j => slotToCoeffMat 1 hi j (j + k)⟩
    chebCoeffs := bootIndCheb
    rangeBd := (2 : ℝ) ^ 82
    epsC2s := 2
    epsS2c := 2
    epsApprox := 1 / (2 : ℝ) ^ 64
    bootInBd := 2 ^ 68
    bootScale := 2 ^ 180
    bootErrBd := 2 ^ 238
    freshErrBd := 1
    freshMsgBd := 2 ^ 247
    maxErrBd := 2 ^ 239
    smudgeBd := 2 ^ 243
    hm := by decide
    hbootScale := by positivity
    hq_c2s := le_of_eq (congrArg (2 ^ ·) (mul_one _).symm)
    hq_s2c := le_of_eq (congrArg (2 ^ ·) (mul_one _).symm)
    hBr := by positivity
    hBv := by norm_num [P]
    hK := by norm_num [P]
    hdiags :=
      ⟨fun hi j k => (norm_embedInt_encode_sub_le (by decide) _ _ j).trans (by norm_num),
       fun hi j k => (norm_embedInt_encode_sub_le (by decide) _ _ j).trans (by norm_num)⟩
    happrox := bootIndCheb_approx
    hbootErr := bootInd_err_le P (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl }

private theorem bootIndParams_step_chain :
    let u0 := freshBootstrapMeta bootIndParams
    let u1 := bootstrapStepMeta bootIndParams .rescale [u0]
    let u2 := u1.bind fun a => bootstrapStepMeta bootIndParams .bootstrap [a]
    let u3 := u2.bind fun a => bootstrapStepMeta bootIndParams .rescale [a]
    u1 = some ⟨0, 2 ^ 67, 2⟩ ∧
    u2 = some ⟨1, 2 ^ 247, 2 * 2 ^ 180 + 2 ^ 238⟩ ∧
    u3 = some ⟨0, 2 ^ 67, 2 ^ 58 + 4⟩ := by
  have h260 : (2 : ℕ) ^ 260 = 2 ^ 200 * 2 ^ 60 := by rw [← pow_add]
  have h1 : bootstrapStepMeta bootIndParams .rescale [freshBootstrapMeta bootIndParams] =
      some ⟨0, 2 ^ 67, 2⟩ := by
    norm_num [bootstrapStepMeta, rawBootstrapStepMeta, admissibleBootstrapMeta, freshBootstrapMeta,
      bootIndParams, h260]
  have h2 : bootstrapStepMeta bootIndParams .bootstrap [⟨0, 2 ^ 67, 2⟩] =
      some ⟨1, 2 ^ 247, 2 * 2 ^ 180 + 2 ^ 238⟩ := by
    norm_num [bootstrapStepMeta, rawBootstrapStepMeta, admissibleBootstrapMeta, bootIndParams,
      h260]
    rfl
  have h3 : bootstrapStepMeta bootIndParams .rescale [⟨1, 2 ^ 247, 2 * 2 ^ 180 + 2 ^ 238⟩] =
      some ⟨0, 2 ^ 67, 2 ^ 58 + 4⟩ := by
    norm_num [bootstrapStepMeta, rawBootstrapStepMeta, admissibleBootstrapMeta, bootIndParams,
      h260]
  have h2' : (bootstrapStepMeta bootIndParams .rescale [freshBootstrapMeta bootIndParams]).bind
      (fun a => bootstrapStepMeta bootIndParams .bootstrap [a]) =
      some ⟨1, 2 ^ 247, 2 * 2 ^ 180 + 2 ^ 238⟩ := by
    rw [h1, Option.bind_some]
    exact h2
  have h3' : ((bootstrapStepMeta bootIndParams .rescale [freshBootstrapMeta bootIndParams]).bind
      (fun a => bootstrapStepMeta bootIndParams .bootstrap [a])).bind
      (fun a => bootstrapStepMeta bootIndParams .rescale [a]) =
      some ⟨0, 2 ^ 67, 2 ^ 58 + 4⟩ := by
    rw [h2', Option.bind_some]
    exact h3
  exact ⟨h1, h2', h3'⟩

-- W1a: closed `m = 1` (`d = 2, h = 1` slot) precision-preserving witness exercising a depth-2 cycle
-- `rescale (1 → 0) → bootstrap (0 → 1) → rescale (1 → 0)` at `bootScale = 2 ^ 180`, certifying
-- `u2.errBd + smudgeBd < u2.msgBd`, `0 < u3.msgBd ∧ u3.errBd < u3.msgBd`, slack `< 1`,
-- `indCPADAdvantage_ckksBootstrapFlooded_le`, and `ckksBootstrapFlooded_dec_error_le`.
private example :
    let law := polyUniformPMF 2 1
    let sch := ckksBootstrapFloodedScheme bootIndParams law law (fun _ => law) (fun _ => law) law
      (fun _ => law)
    let m₀ : BootstrapMsg bootIndParams :=
      ⟨⟨0, 2 ^ 67, 1⟩, 1, fun i => by fin_cases i <;> decide, by
        simp [admissibleBootstrapMeta, bootIndParams]⟩
    let m₁ : BootstrapMsg bootIndParams :=
      ⟨⟨0, 2 ^ 67, 1⟩, Negacyclic.ofCoeffs ![4, 0], fun i => by fin_cases i <;> decide, by
        simp [admissibleBootstrapMeta, bootIndParams]⟩
    let A := bootstrapUnfloodedAdversary m₀ m₁
    m₀ ≠ m₁ ∧
    (let u2 : TrackedMeta bootIndParams.ℓOut := ⟨1, 2 ^ 247, 2 * 2 ^ 180 + 2 ^ 238⟩
     let u3 : TrackedMeta bootIndParams.ℓOut := ⟨0, 2 ^ 67, 2 ^ 58 + 4⟩
     let u0 := freshBootstrapMeta bootIndParams
     let u1 := bootstrapStepMeta bootIndParams .rescale [u0]
     u1 = some ⟨0, 2 ^ 67, 2⟩ ∧
     (u1.bind fun a => bootstrapStepMeta bootIndParams .bootstrap [a]) = some u2 ∧
     ((u1.bind fun a => bootstrapStepMeta bootIndParams .bootstrap [a]).bind fun a =>
       bootstrapStepMeta bootIndParams .rescale [a]) = some u3 ∧
     u2.errBd < u2.msgBd ∧ u2.errBd + bootIndParams.smudgeBd < u2.msgBd ∧
     0 < u3.msgBd ∧ u3.errBd < u3.msgBd) ∧
    (2 : ℝ≥0) * 1 * (((2 ^ 1 : ℝ≥0) * bootIndParams.maxErrBd) /
      (2 * bootIndParams.smudgeBd + 1 : ℝ≥0)) < 1 ∧
    indCPADAdvantage sch A ≤
      indCPADSimAdvantage sch (ckksBootstrapIdealDec bootIndParams) A +
      2 * (1 : ℝ≥0) * (((2 ^ 1 : ℝ≥0) * bootIndParams.maxErrBd) /
        (2 * bootIndParams.smudgeBd + 1 : ℝ≥0)) ∧
    (∀ kp ∈ sch.keyGen.support, ∀ c ∈ (sch.enc kp.pk kp.sk (some m₀)).support,
      ∀ y ∈ (sch.dec kp.sk c).support, ∃ yp, y = some yp ∧
        ∀ i : Fin 2, |(yp - m₀.poly).coeffs i| ≤ (m₀.info.errBd : ℤ) + (bootIndParams.smudgeBd : ℤ))
      := by
  intro law sch m₀ m₁ A
  have hne : m₀ ≠ m₁ := fun h => by
    have := congrArg (fun x => x.poly.coeffs 0) h
    simp [m₀, m₁, Negacyclic.coeffs_one] at this
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have ⟨hs1, hs2, hs3⟩ := bootIndParams_step_chain
  have hnum : (2 * 2 ^ 180 + 2 ^ 238 < 2 ^ 247) ∧
      (2 * 2 ^ 180 + 2 ^ 238 + bootIndParams.smudgeBd < 2 ^ 247) ∧
      (0 < 2 ^ 67) ∧ (2 ^ 58 + 4 < 2 ^ 67) := by
    simp only [bootIndParams]
    norm_num
  have hslack : (2 : ℝ≥0) * 1 * (((2 ^ 1 : ℝ≥0) * bootIndParams.maxErrBd) /
      (2 * bootIndParams.smudgeBd + 1 : ℝ≥0)) < 1 := by
    simp only [bootIndParams]
    norm_num
  refine ⟨hne, ⟨hs1, hs2, hs3, hnum⟩, hslack, ?_, fun kp _ c hc y hy => ?_⟩
  · simpa only [Nat.cast_one] using indCPADAdvantage_ckksBootstrapFlooded_le bootIndParams
      law law (fun _ => law) (fun _ => law) law (fun _ => law)
      hlaw hlaw (fun _ => hlaw) (fun _ => hlaw) hlaw (fun _ => hlaw) A
      (decQueryBounded_bootstrapUnfloodedAdversary m₀ m₁)
  · dsimp only [sch, ckksBootstrapFloodedScheme] at hc
    supp_cases hc with ⟨a, e, he, rfl⟩
    have hv : ValidBootstrapPair bootIndParams kp.sk (some m₀)
        (some ⟨m₀.info, CKKS.encrypt (castPoly kp.sk) a m₀.poly e⟩) :=
      ⟨rfl, e, CKKS.phase_encrypt _ _ _ _, hlaw e he⟩
    obtain ⟨yp, hyp, hbd, _⟩ := ckksBootstrapFlooded_dec_error_le bootIndParams law law
      (fun _ => law) (fun _ => law) law (fun _ => law) kp.sk m₀
      ⟨m₀.info, CKKS.encrypt (castPoly kp.sk) a m₀.poly e⟩ hv hy
    exact ⟨yp, hyp, hbd⟩

-- W1b: unflooded `smudgeBd = 0` separation witness on `{ bootIndParams with smudgeBd := 0 }`,
-- showing `bootstrapUnfloodedAdversary` achieves exact strictly positive `unitFraction` advantage
-- in `1` decryption query with identical metadata `m₀.info = m₁.info`.
private example :
    let B0 : BootstrapFloodParams 1 := { bootIndParams with smudgeBd := 0 }
    let law := polyUniformPMF 2 1
    let m₀ : BootstrapMsg B0 :=
      ⟨⟨0, 4, 1⟩, 0, fun _ => by simp, by
        simp [B0, admissibleBootstrapMeta, bootIndParams]⟩
    let m₁ : BootstrapMsg B0 :=
      ⟨⟨0, 4, 1⟩, Negacyclic.ofCoeffs ![4, 0], fun i => by fin_cases i <;> decide, by
        simp [B0, admissibleBootstrapMeta, bootIndParams]⟩
    0 < indCPADAdvantage
      (ckksBootstrapFloodedScheme B0 law law (fun _ => law) (fun _ => law) law (fun _ => law))
      (bootstrapUnfloodedAdversary m₀ m₁) := by
  intro B0 law m₀ m₁
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have heq := indCPADAdvantage_ckksBootstrap_unflooded_eq B0 rfl law law (fun _ => law)
    (fun _ => law) law (fun _ => law) m₀ m₁ rfl hlaw
    ⟨0, by simp [m₀, m₁]⟩
  rw [heq]
  let _ : NeZero (B0.P.q m₀.info.level.val) := ⟨(B0.P.q_pos m₀.info.level.val).ne'⟩
  have hU : 0 < Fintype.card (Negacyclic (ZMod (B0.P.q m₀.info.level.val)) 2)ˣ :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  have hR : 0 < Fintype.card (Negacyclic (ZMod (B0.P.q m₀.info.level.val)) 2) :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  exact show (0 : ℝ≥0) < (Fintype.card _ : ℝ≥0) / (Fintype.card _ : ℝ≥0) from
    div_pos (Nat.cast_pos.mpr hU) (Nat.cast_pos.mpr hR)

-- W2: boundary witness showing zero statistical slack at `q_D = 0` and rejection (`none`) when
-- invoking `bootstrap` on a non-level-`0` ciphertext.
private example :
    let law := polyUniformPMF 2 1
    let A : INDCPADAdversary (Option (BootstrapMsg bootIndParams))
        (Option (LeveledCt 2 1 (fun ℓ => bootIndParams.P.q ℓ.val)))
        (BootstrapPublicKeys bootIndParams.P 24 1 bootIndParams.ksC2s bootIndParams.ksS2c)
        (BootstrapOp 2) (Option (Negacyclic ℤ 2)) :=
      fun _ => return false
    indCPADAdvantage
        (ckksBootstrapFloodedScheme bootIndParams law law (fun _ => law) (fun _ => law) law
          (fun _ => law)) A ≤
      indCPADSimAdvantage
        (ckksBootstrapFloodedScheme bootIndParams law law (fun _ => law) (fun _ => law) law
          (fun _ => law)) (ckksBootstrapIdealDec bootIndParams) A + 0 ∧
    bootstrapStepMeta bootIndParams .bootstrap [freshBootstrapMeta bootIndParams] = none := by
  intro law A
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq0 : DecQueryBounded A 0 := fun _ => OracleComp.IsCostBounded.pure false 0
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_zero, mul_zero, zero_mul] using
      indCPADAdvantage_ckksBootstrapFlooded_le bootIndParams law law (fun _ => law)
        (fun _ => law) law (fun _ => law) hlaw hlaw (fun _ => hlaw) (fun _ => hlaw) hlaw
        (fun _ => hlaw) A hq0
  · simp [bootstrapStepMeta, rawBootstrapStepMeta, freshBootstrapMeta, bootIndParams]

end Cslib.Crypto.RLWE.CKKS
