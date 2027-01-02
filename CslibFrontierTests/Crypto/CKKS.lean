/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Crypto.Computational.RLWE.CKKS.Argmax
import CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev -- shake: keep
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNoise
import CslibFrontier.Crypto.Computational.RLWE.CKKS.Concrete
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpInvSqrtNative
import CslibFrontier.Crypto.Computational.RLWE.CKKS.InverseApprox -- shake: keep
import CslibFrontier.Crypto.Computational.RLWE.CKKS.LayerNormNoise
import CslibFrontier.Crypto.Computational.RLWE.CKKS.LogisticRegression
import CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMulNative
import CslibFrontier.Crypto.Computational.RLWE.CKKS.MaxSortNative
import CslibFrontier.Crypto.Computational.RLWE.CKKS.MaxSortNoise
import CslibFrontier.Crypto.Computational.RLWE.CKKS.SignApproxNative
import CslibFrontier.Crypto.Computational.RLWE.CKKS.SoftmaxNoise
import CslibFrontier.Crypto.Computational.RLWE.CKKS.TransformerBlock
import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.LiMicciancio
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.MatMul
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.CKKS
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

set_option linter.privateModule false

/-!
# Concrete Non-Vacuity Witnesses for CKKS Approximate Arithmetic FHE

Exercises the CKKS API on concrete parameters:
1. Centered lift wrap-around check (`centerLiftPoly` modulo `17`).
2. `d = 2` (`m = 1`, 1 complex slot): `decode_encode_error_le` at `Δ = 100` (`≤ 1 / 100`).
3. `d = 4` (`m = 2`, 2 complex slots): verifies cyclic slot swap under `τ_5`, encode-decode bound
   `≤ 1 / 500` at `Δ = 1000`, and end-to-end `(z₀ + z₁) * z₂` add + mul + relin + rescale
   decryption error `≤ 1 / 20` with ternary secret and non-zero fresh/KSK noise.
4. `IND-CPA^D` & Li-Micciancio witnesses (`section INDCPADAndLiMicciancio`): exercises the stateful
   `indCPADOracle` `m₀ = m₁` gate and `Eval` tracking, precision-preserving noise-flooding
   simulation and approximate-correctness bounds alongside a `B_sm > M_max` precision-loss witness,
   splitting-prime `d = 2 ^ 1, q = 17` non-unit fraction and attack witnesses, a strict-PPT `d = 1`
   ternary-secret/error 1D Module-LWE distinguisher refutation, unconditional `d = 2, q = 17`
   algebraic key recovery, and a 2-Enc/0-Dec passive break on zero-noise symmetric unit-mask CKKS.
5. Shared dyadic `m = 2` leveled approximate arithmetic witnesses
   (`section LeveledApproxWitnesses`): exercises `ckksInv`, `ckksDiv`, `ckksChebBSGS` +
   `bootstrap_modReduce_of_chebyshev`, `ckksSoftmax`, `ckksAbs`, `ckksCompareSwap`,
   `ckksTournamentMax`, and `ckksBitonicSort` (including `r = 0` / `r_inv = 0` boundaries) on a
   single shared fixture.
6. Shared unit-slot `m = 1` approximate activation and root witnesses
   (`section UnitSlotApproxWitnesses`): exercises `ckksSqrt`, `ckksInvSqrt`, `ckksSigmoid`,
   `ckksTanh`, and `ckksSilu` (including `r = 0` / `r_inv = 0` boundaries) on a single
   parameterized fixture (`unitParams q0 Δs`).
7. Multi-key packed CKKS matrix multiplication witnesses (`section MultiKeyMatMulWitnesses`):
   exercises `mkMatMul`, `mkCKKSDecrypt_matMul_error_le`, and
   `mkMatMul_multiCombine_closeTo_of_ne_univ` for `2 × 2` (`m = 3, r = 2`) non-commuting matrices
   and `r = 1` (`m = 1`) rotation-free / `Q = 0` boundaries (with `B_diag := 0`).
8. Shared `m = 2` probabilistic max/min/abs and bitonic-sort decoding-error witnesses
   (`section MaxSortNoiseWitnesses`): exercises sub-Gaussian `< 1` tails, exact `= 1` shift
   failures, and `r = 0` boundaries for `ckksAbsDecodeErrorGame`,
   `ckksCompareSwapDecodeErrorGame`, `ckksTournamentMaxDecodeErrorGame`, and
   `ckksBitonicSortDecodeErrorGame` (reusing the shared `Pow2ErrCfg` error-bound helpers).
9. Shared `m = 2` probabilistic softmax, RMSNorm, and LayerNorm decoding-error witnesses
   (`section SoftmaxAndLayerNormNoiseWitnesses`): reuses `witCoin`, `witMaxSortCoinLaw`, and
   `witCoin_subgaussian` together with one shared `snParams` / `snU` fixture to verify
   sub-Gaussian `< 1` tails, exact `= 1` real-embedded shift failures, and `r = 0` / `m = 1`
   rotation-free boundaries for `ckksSoftmaxDecodeErrorGame`, `ckksRmsNormDecodeErrorGame`, and
   `ckksLayerNormDecodeErrorGame`.
10. Concrete `m = 3` (`4`-slot, 2-rotation-step) packed-slot argmax and top-1 selection witness
   (`section SlotArgmaxWitnesses`): exercises `decrypt_ckksSlotMax_error_le`,
   `decrypt_ckksSlotArgmax_error_le`, and `decrypt_ckksSlotArgmaxSelect_error_le` with `< 1 / 4`
   slot error on a unique winner (`i* = 1`, `γ = 3 / 8`), reusing `Pow2ErrCfg 3`.
11. Concrete `m = 2` (`2`-feature, `2`-sample, `2`-step) encrypted mini-batch logistic
   regression witness (`section LogisticRegressionWitnesses`): exercises
   `decrypt_ckksLogRegGD_error_le` with `< 1 / 10` error against exact `logRegGD` and strict
   weight sign separation (`0 < wT 0 ∧ wT 1 < 0`), reusing `dyadicParams` and `Pow2ErrCfg 2`.
12. Concrete `m = 3`, `r = 2` (`2 × 2` packed token matrix) Pre-RMSNorm Transformer encoder block
   witness (`section TransformerBlockWitnesses`): exercises `decrypt_ckksRowRmsNorm_error_le` and
   `decrypt_ckksTransformerBlock_error_le` with `< 1 / 4` slot error against exact
   `exactRowRmsNorm` and `exactTransformerBlock` (`r_rms = r_exp = r_inv = 1`), reusing
   `Pow2ErrCfg 3`, `argmaxWitKey`, and `argmaxWitNoise`.
13. Native residue-list CKKS matrix multiplication witnesses (`section MatMulNativeWitnesses`):
   pins the computed `m = 3`, `r = 2`, `d = 8` output of `ckksMatMulResidues` against
   `CKKS.ckksMatMul` via `ckksMatMulResidues_eq`, and checks `q_i = 1` individual-level boundaries
   at `m = 1`, `r = 1`.
14. Canonical public-key CKKS word decryption witnesses (`section PublicKeyCanonicalCKKSWordTests`):
   verifies fail-closed rejection (`none`) of malformed or non-canonical ciphertexts, secret keys,
   and phase words in `ckksPhaseWord` and `ckksDecodePhaseWord` alongside canonical round-trip.
15. Parameterized native leveled CKKS fixture and sign/comparison/ReLU/exp/inv/div/sqrt/invSqrt
   witnesses (`section NativeLeveledWitnesses`): instantiates a `LeveledParams 1` fixture
   parameterized by table length `top : ℕ` (used at `top = 7` and `top = 5`, with canonical
   `leveledWitKeys (top - 1)` separations) and exercises active evaluations, `d = 0` / `q = 1` /
   `top < ℓ` / clamping boundaries, isolated input separations, and semantic/decode links for
   `ckksIterSignResidues`, `ckksCompareResidues`, `ckksReluResidues`, `ckksRepeatSquareResidues`,
   `ckksExpResidues`, `ckksInvResidues`, `ckksDivResidues`, `ckksSqrtResidues`,
   `ckksInvSqrtResidues`, and their decrypt pipelines.
-/

namespace CslibFrontierTests.Crypto.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS

/-- Executable sanity check on `centerLiftPoly` centered wrap-around modulo `17`. -/
example : (centerLiftPoly (q := 17) (Negacyclic.ofCoeffs ![0, 1, 16, 8])).coeffs =
    ![0, 1, -1, 8] := by decide

/-- Concrete `d = 4` (`m = 2`, 2 complex slots) leveled CKKS parameters with constant scale
`Δ = 1000`, modulus chain `q ℓ = 10 ^ 7 * 1000 ^ ℓ`, base `2 ^ 6 = 64`, `ksLen ℓ = 4 + 2 * ℓ`,
`secretBound = 1`, `kskBound = 1`, and fresh noise bound `freshBound = 4`. -/
private noncomputable def witnessParams : LeveledParams 2 where
  q ℓ := 10 ^ 7 * 1000 ^ ℓ
  q_pos _ := by positivity
  Δ _ := 1000
  Δ_pos _ := by norm_num
  scale_step ℓ := by
    have hpos : (0 : ℝ) < (10 ^ 7 : ℝ) * (1000 : ℝ) ^ ℓ := by positivity
    push_cast [pow_succ]
    field_simp [hpos.ne']
  b := 6
  ksLen ℓ := 4 + 2 * ℓ
  q_le_gadget ℓ := by
    calc 10 ^ 7 * 1000 ^ ℓ ≤ 2 ^ 24 * (2 ^ 12) ^ ℓ :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) ℓ)
      _ = 2 ^ ((4 + 2 * ℓ) * 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  kskBound := 1
  secretBound := 1
  freshBound := 4

private def witnessS : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessE : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]

private noncomputable def witnessA (ℓ : ℕ) :
    Negacyclic (ZMod (witnessParams.q ℓ)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![3, 5, 7, 11]

private noncomputable def witnessZ₀ : Fin (2 ^ 2 / 2) → ℂ := ![1, Complex.I]
private noncomputable def witnessZ₁ : Fin (2 ^ 2 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
private noncomputable def witnessZ₂ : Fin (2 ^ 2 / 2) → ℂ := ![1, -1]

private noncomputable def witnessInputs (idx : ℕ) : Fin (2 ^ 2 / 2) → ℂ :=
  match idx with | 0 => witnessZ₀ | 1 => witnessZ₁ | _ => witnessZ₂

private noncomputable def witnessInCt :
    (ℓ : ℕ) → ℕ → Ciphertext (2 ^ 2) (witnessParams.q ℓ) := fun ℓ idx =>
  encrypt (castPoly (q := witnessParams.q ℓ) witnessS) (witnessA ℓ)
    (encode (m := 2) (by decide) (witnessParams.Δ ℓ) (witnessInputs idx)) witnessE

private noncomputable def witnessRlk :
    (ℓ : ℕ) → KeySwitchKey (2 ^ 2) (witnessParams.q ℓ) (witnessParams.ksLen ℓ) := fun ℓ =>
  ⟨fun j =>
    let s' := castPoly (q := witnessParams.q ℓ) witnessS
    ⟨witnessA ℓ, witnessA ℓ * s' +
      (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.q ℓ)) • s' ^ 2 +
      castPoly (q := witnessParams.q ℓ) witnessE⟩⟩

private noncomputable def witnessRotk :
    (ℓ : ℕ) → KeySwitchKey (2 ^ 2) (witnessParams.q ℓ) (witnessParams.ksLen ℓ) := fun ℓ =>
  ⟨fun j =>
    let s' := castPoly (q := witnessParams.q ℓ) witnessS
    ⟨witnessA ℓ, witnessA ℓ * s' +
      (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.q ℓ)) •
        galoisAutomorph 5 odd_five s' +
      castPoly (q := witnessParams.q ℓ) witnessE⟩⟩

/-- Concrete non-vacuity witness at `d = 4` (`2` complex slots):
1. `canonicalEmbed_automorph_five` swaps slots `j = 0 ↔ j = 1`;
2. `decode_encode_error_le` bounds encode-decode error at `Δ = 1000` by `1 / 500`;
3. `approx_eval_error_le` evaluates `(z₀ + z₁) * z₂` (add + mul + relin + rescale) with explicit
   ternary secret, non-zero fresh/KSK noise, and final slotwise decryption error `≤ 1 / 20`. -/
theorem witness_d4 :
    let hd := pow_ne_zero 2 two_ne_zero
    let p : Negacyclic ℂ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, -1, 3]
    let c : Circuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    (canonicalEmbed (2 ^ 2) hd (galoisAutomorph 5 odd_five p) ⟨0, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨1, by decide⟩ ∧
      canonicalEmbed (2 ^ 2) hd (galoisAutomorph 5 odd_five p) ⟨1, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨0, by decide⟩) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖decode hd 1000 (encode (m := 2) (by decide) 1000 witnessZ₀) j - witnessZ₀ j‖ ≤ 1 / 500) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖decrypt hd (witnessParams.Δ 0) (castPoly (q := witnessParams.q 0) witnessS)
          (c.evalCt witnessParams witnessRlk witnessRotk witnessInCt) j -
        (witnessZ₀ j + witnessZ₁ j) * witnessZ₂ j‖ ≤ 1 / 20) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) (by decide)
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨0, by decide⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) (by decide)
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨1, by decide⟩
  · exact (decode_encode_error_le (m := 2) (by decide) (by norm_num : (0 : ℝ) < 1000)
      witnessZ₀ j).trans (by norm_num)
  · have hs_bd : ∀ i : Fin (2 ^ 2), |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have he_bd : ∀ i : Fin (2 ^ 2), |witnessE.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have hkeys : witnessParams.ValidKeys witnessS witnessRlk witnessRotk :=
      ⟨⟨hs_bd, fun _ => ⟨fun _ => witnessE,
          fun _ => by simp only [witnessRlk, Ciphertext.phase]; ring, fun _ i => he_bd i⟩⟩,
        fun _ => ⟨fun _ => witnessE,
          fun _ => by simp only [witnessRotk, Ciphertext.phase]; ring, fun _ i => he_bd i⟩⟩
    have hinCt : witnessParams.ValidInputs (m := 2) (by decide) witnessS
        (fun _ => witnessInputs) witnessInCt := fun ℓ idx =>
      ⟨witnessE, phase_encrypt _ _ _ _, fun j' => by
        have h := norm_embedInt_le (pow_ne_zero 2 two_ne_zero) witnessE (B := 1)
          (fun i => by exact_mod_cast he_bd i) j'
        norm_num at h ⊢
        exact h⟩
    have hinMag : ∀ (_ℓ : ℕ) idx (j' : Fin (2 ^ 2 / 2)), ‖witnessInputs idx j'‖ ≤ (1 : ℝ) :=
      fun _ idx j' => match idx with
        | 0 => by fin_cases j' <;> simp [witnessInputs, witnessZ₀]
        | 1 => by fin_cases j' <;> (simp [witnessInputs, witnessZ₁]; norm_num)
        | _ + 2 => by fin_cases j' <;> simp [witnessInputs, witnessZ₂]
    let c : Circuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    have hnowrap : witnessParams.Δ 0 * c.plainBound (fun _ _ => 1) +
        c.errorBound witnessParams (fun _ _ => 1) < (witnessParams.q 0 : ℝ) / 2 := by
      simp only [c, witnessParams, Circuit.plainBound, Circuit.errorBound, mulRescaleErr,
        rescaleNoise]
      norm_num
    have herr_le : c.errorBound witnessParams (fun _ _ => 1) / witnessParams.Δ 0 ≤ 1 / 20 := by
      simp only [c, witnessParams, Circuit.plainBound, Circuit.errorBound, mulRescaleErr,
        rescaleNoise]
      norm_num
    exact (approx_eval_error_le (m := 2) (by decide) witnessParams witnessS witnessRlk
      witnessRotk (fun _ => witnessInputs) (fun _ _ => 1) witnessInCt hkeys hinCt
      hinMag c hnowrap j).trans herr_le

/-- Concrete `d = 2` (`m = 1`, 1 complex slot) witness exercising `decode_encode_error_le` at
`Δ = 100` (`≤ 1 / 100`). -/
example (z : Fin (2 ^ 1 / 2) → ℂ) (j : Fin (2 ^ 1 / 2)) :
    ‖decode (pow_ne_zero 1 two_ne_zero) 100 (encode (m := 1) le_rfl 100 z) j - z j‖ ≤
      1 / 100 :=
  (decode_encode_error_le (m := 1) le_rfl (by norm_num : (0 : ℝ) < 100) z j).trans (by norm_num)

section ConcreteRegimesAndSharpness

open scoped NNReal

/-- Concrete `< 1` fresh CKKS decryption check at `m = 1`, `Δ = 100`, `q = 1009`, zero noise, and
zero secret via `encrypt_decrypt_approx_error_lt`. -/
example :
    ‖decrypt (pow_ne_zero 1 two_ne_zero) 100 (0 : Negacyclic (ZMod 1009) (2 ^ 1))
        (encrypt 0 0 (encode (m := 1) le_rfl 100 (fun _ => 1)) 0) ⟨0, by decide⟩ - 1‖ < 1 := by
  have henc : encode (m := 1) le_rfl 100 (fun _ => (1 : ℂ)) = 100 := by
    have hreal : (canonicalEmbedRealEquiv (m := 1) le_rfl).symm
        (fun _ : Fin (2 ^ 1 / 2) => (1 : ℂ)) =
        algebraMap ℝ (Negacyclic ℝ (2 ^ 1)) 1 := by
      apply (canonicalEmbedRealEquiv (m := 1) le_rfl).injective
      rw [LinearEquiv.apply_symm_apply]
      ext j; fin_cases j
      rw [canonicalEmbedRealEquiv_apply, canonicalEmbed_apply]
      simp
    ext k
    rw [coeffs_encode, hreal, Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_ofNat]
    split_ifs <;> norm_num
  have hbd : ∀ i : Fin (2 ^ 1),
      |((encode (m := 1) le_rfl 100 (fun _ => (1 : ℂ)) + 0).coeffs i : ℝ)| <
        ((1009 : ℕ) : ℝ) / 2 := fun i => by
    rw [henc, add_zero]
    fin_cases i <;> (simp only [Negacyclic.coeffs_ofNat]; norm_num)
  exact encrypt_decrypt_approx_error_lt (m := 1) (q := 1009) le_rfl
    (by norm_num) 0 0 (fun _ => 1) 0 hbd (errBound := 0) (fun _ => by norm_num)
    (by norm_num) ⟨0, by decide⟩

/-- Concrete rational real-input scalar `EvalMod` regime check at `q = 20`, `ε = 1 / 10`, `r = 2`,
`δ₀ = 1 / 1000`, `ε_c2s = 1 / 100`, and `ε_eval = 1 / 100` (`evalModRealScalarUpperApprox < 1`),
paired with an explicit `evalMod_realScalar_error_lt` instantiation. -/
example : evalModRealScalarUpperApprox 20 (1 / 10) 2 (1 / 1000) (1 / 100) (1 / 100) < 1 := by
  unfold evalModRealScalarUpperApprox
  norm_num

/-- Concrete positive witness exercising `evalMod_realScalar_error_lt` in the `q = 20` regime. -/
example :
    let x : ℝ := 1 / 10 + (1 : ℤ) * 20
    let x_c2s : ℝ := x + 1 / 100
    let y₀ : ℝ := Real.cos ((2 * Real.pi * x_c2s / 20 - Real.pi / 2) / 2 ^ 2) + 1 / 1000
    let out_eval : ℂ := ((20 / (2 * Real.pi) * doubleAngleStep^[2] y₀ : ℝ) : ℂ) +
      ((1 / 100 : ℝ) : ℂ) * Complex.I
    ‖out_eval - ((1 / 10 : ℝ) : ℂ)‖ < 1 := by
  intro x x_c2s y₀ out_eval
  refine evalMod_realScalar_error_lt (q := 20) (m := 1 / 10) (ε := 1 / 10) (x := x)
    (x_c2s := x_c2s) (ε_c2s := 1 / 100) (y₀ := y₀) (δ₀ := 1 / 1000) (ε_eval := 1 / 100) (τ := 1)
    (k := 1) (r := 2) (out_eval := out_eval) (by norm_num) rfl (by norm_num)
    (by simp only [x_c2s, add_sub_cancel_left]; norm_num)
    (by simp only [y₀, add_sub_cancel_left]; norm_num) (fun _ => by norm_num) ?_
    (by unfold evalModRealScalarUpperApprox; norm_num)
  simp only [out_eval, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  norm_num

/-- Concrete `evalMod2` parity-at-one attack on `d = 2`, `q = 6` achieves exact two-message
advantage `1 / 2` and refutes any `< 1 / 4` finite-control bound at zero noise. -/
example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ κ, WithinDistinguisherControl κ B ModuleLWE.parityAtOneDistinguisher) ∧
      ¬ Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble (fun _ => 2) (fun _ => 6) (fun _ => PMF.pure 0)
            (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble (fun _ => 2) (fun _ => 6) (fun _ => PMF.pure 0)
            (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  rcases ModuleLWE.exists_withinControlProfile_parityAtOne with ⟨B, hpoly, hB⟩
  refine ⟨B, hpoly, hB, ?_⟩
  exact not_ckksOneTime_controlWithin_of_evenMod_zeroNoise (fun _ => 2) (fun _ => 6)
    (fun _ => PMF.pure 0) (fun _ => 0) (fun _ => 1) 0 (by decide) (by decide)
    (by simp [ModuleLWE.evalMod2]) (by rw [map_one]; decide)
    B (hB 0) (by norm_num)

/-- Concrete client check: the parity-at-one attacker hits `1 / 4` against rank-1 `ModuleLWE` at
`d = 2, q = 6` and `coeffZeroEqZeroDistinguisher` breaks odd modulus `q = 5` at zero secret and
zero noise. -/
example :
    (ModuleLWE.advantage (PMF.pure (0 : Fin 1 → Fin 2 → ZMod 6)) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher (fun _ => 2) (fun _ => 6) 0) = 1 / 4) ∧
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 2) (fun _ => 5) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble (fun _ => 2) (fun _ => 5) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 1)) :=
  ⟨moduleLWE_advantage_parityAtOne_eq_quarter (fun _ => 2) (fun _ => 6)
     (fun _ => PMF.pure 0) 0 (by decide) (by decide),
   not_ckksOneTime_indistinguishable_of_zeroSecret_zeroNoise
     (fun _ => 2) (fun _ => 5) (fun _ => by decide) (fun _ => by decide)⟩

end ConcreteRegimesAndSharpness

section INDCPADAndLiMicciancio

open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-- Concrete `IND-CPA^D` oracle boundary check at `d = 2, q = 17`: `Dec` blocks queries with
`m₀ ≠ m₁` (`none`), reveals `m + e` when `m₀ = m₁`, and `Eval` updates plaintexts and ciphertexts
consistently so `Dec` on the evaluated sum reveals `(m + m) + (e + e)`. -/
example :
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, 0]
    let scheme := standardCKKSScheme (d := 2) (q := 17) (PMF.pure 0) (PMF.pure e)
    let prog : ProbOracleComp
        (indCPADSpec (Negacyclic ℤ 2) (Ciphertext 2 17) Unit (Negacyclic ℤ 2))
        (Option (Negacyclic ℤ 2) × Option (Negacyclic ℤ 2) × Option (Negacyclic ℤ 2)) := do
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
      let dMismatch ← ProbOracleComp.query (INDCPADQuery.dec 0)
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₀)
      let dMatch ← ProbOracleComp.query (INDCPADQuery.dec 1)
      let _ ← ProbOracleComp.query (INDCPADQuery.eval () [1, 1])
      let dEval ← ProbOracleComp.query (INDCPADQuery.dec 2)
      return (dMismatch, dMatch, dEval)
    (ProbOracleComp.runWith (indCPADOracle scheme () 0 false) prog ⟨[]⟩).map Prod.fst =
      PMF.pure (none, some (m₀ + e), some ((m₀ + m₀) + (e + e))) := by
  intro e m₀ m₁ scheme prog
  have hne : m₀ ≠ m₁ := fun h => absurd (congrArg (fun p : Negacyclic ℤ 2 => p.coeffs 0) h)
    (by decide)
  have hnw1 : ∀ i : Fin 2, |((m₀ + e).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m₀, e, Negacyclic.coeffs_add, Pi.add_apply]
       norm_num)
  have hnw2 : ∀ i : Fin 2, |(((m₀ + m₀) + (e + e)).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m₀, e, Negacyclic.coeffs_add, Pi.add_apply]
       norm_num)
  simp only [prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, indCPADOracle,
    scheme, standardCKKSScheme, runWith_norm, pmf_norm, List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hne,
    Bool.false_eq_true, ↓reduceIte, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, zero_add]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ => ?_
  have hph1 : centerLiftPoly ((CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e).phase 0) =
      m₀ + e := by
    rw [CKKS.phase_encrypt]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw1
  have hph2 : centerLiftPoly
      (((0 : Ciphertext 2 17) + CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e +
        CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e).phase 0) = (m₀ + m₀) + (e + e) := by
    rw [Ciphertext.phase_add, Ciphertext.phase_add, Ciphertext.phase_zero, zero_add,
      CKKS.phase_encrypt]
    have hsum : castPoly (q := 17) (m₀ + e) + castPoly (q := 17) (m₀ + e) =
        castPoly (q := 17) ((m₀ + m₀) + (e + e)) := by
      simp only [map_add]
      ring
    rw [hsum]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw2
  rw [hph1, hph2]

/-- Concrete 1-decryption-query adversary used in the CKKS noise-flooding positive witness. -/
private def floodedProbeAdversary (m₀ m₁ : BoundedPoly 2 4000) :
    INDCPADAdversary (BoundedPoly 2 4000) (Ciphertext 2 10007) Unit Empty (Negacyclic ℤ 2) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₀)
    let yOpt ← ProbOracleComp.query (INDCPADQuery.dec 0)
    let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
    return match yOpt with
      | some y => decide (0 ≤ y.coeffs 0)
      | none => false

private noncomputable def ternaryErr (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (PMF.uniformOfFintype (Fin 3)).map fun k =>
    Negacyclic.ofCoeffs fun _ => if k = 0 then (-1 : ℤ) else if k = 1 then 0 else 1

private theorem abs_le_one_of_mem_ternaryErr {d : ℕ} {e : Negacyclic ℤ d}
    (he : e ∈ (ternaryErr d).support) (i : Fin d) : |e.coeffs i| ≤ (1 : ℤ) := by
  simp only [ternaryErr, PMF.support_map, Set.mem_image] at he
  obtain ⟨k, _, rfl⟩ := he
  fin_cases k <;> simp

/-- Paired positive CKKS noise-flooding witness in a precision-preserving regime (`d = 2,
q = 10007, M_max = 4000, B_e = 1, B_sm = 10, q_D = 1, Δ = 1000`, concrete `ternaryErr 2` noise and
concrete 1-Dec adversary `A`): bounds `IND-CPA^D` advantage by `indCPADSimAdvantage + 4 / 21`
(`4 / 21 < 1`) while guaranteeing coefficient error `≤ 11 ≪ 4000` and decoded-slot error
`≤ 22 / 1000` on fresh encryptions. -/
example :
    let m₀ : BoundedPoly 2 4000 := ⟨Negacyclic.ofCoeffs ![2000, -1000], fun i => by
      fin_cases i <;> decide⟩
    let m₁ : BoundedPoly 2 4000 := ⟨Negacyclic.ofCoeffs ![-2000, 1000], fun i => by
      fin_cases i <;> decide⟩
    let secretLaw := PMF.uniformOfFintype (Negacyclic (ZMod 10007) 2)
    let scheme := ckksFloodedFreshScheme (M_max := 4000) 10 secretLaw (ternaryErr 2)
    let A := floodedProbeAdversary m₀ m₁
    DecQueryBounded A 1 ∧
    (indCPADAdvantage scheme A ≤
      indCPADSimAdvantage scheme (fun _ m => ProbComp.eval (ckksIdealDecComp 10 m)) A +
        (4 / 21 : ℝ≥0) ∧ (4 / 21 : ℝ≥0) < 1) ∧
    (∀ s ct, ct ∈ (scheme.enc () s m₀).support → ∀ y, y ∈ (scheme.dec s ct).support →
      (∀ i : Fin 2, |(y - m₀.poly).coeffs i| ≤ 11) ∧
      (∀ j : Fin (2 / 2),
        ‖CKKS.decode (by decide) 1000 y j - CKKS.decode (by decide) 1000 m₀.poly j‖ ≤
          22 / 1000)) := by
  intro m₀ m₁ secretLaw scheme A
  have hA : DecQueryBounded A 1 := fun _ => by
    have h1 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.enc m₀ m₀)
    have h2 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.dec 0)
    have h3 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.enc m₀ m₁)
    simpa [A, floodedProbeAdversary] using h1.bind fun _ => h2.bind fun yOpt => h3.bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  have hbase := indCPADAdvantage_ckksFloodedFreshScheme_le (d := 2) (q := 10007) (M_max := 4000)
    (B_e := 1) (B_sm := 10) secretLaw (ternaryErr 2) (fun _ => abs_le_one_of_mem_ternaryErr)
    (by decide) A hA
  have hval : (2 : ℝ≥0) * ((1 : ℕ) : ℝ≥0) *
      (((2 : ℕ) * (1 : ℕ) : ℝ≥0) / (2 * (10 : ℕ) + 1 : ℝ≥0)) = (4 / 21 : ℝ≥0) := by norm_num
  refine ⟨hA, ⟨by simpa only [hval] using hbase, by norm_num⟩, fun s ct hct y hy => ?_⟩
  obtain ⟨hcoeff, hdec⟩ := ckksFloodedFreshScheme_dec_error_le (d := 2) (q := 10007) (M_max := 4000)
    (B_e := 1) (B_sm := 10) secretLaw (ternaryErr 2) (fun _ => abs_le_one_of_mem_ternaryErr)
    (by decide) s m₀ hct hy
  exact ⟨fun i => by simpa using hcoeff i,
    fun j => (hdec (by decide) (by norm_num : (0 : ℝ) < 1000) j).trans (by norm_num)⟩

/-- Negative CKKS noise-flooding precision-loss witness when `B_sm > M_max` (`d = 2, q = 101,
M_max = 4, B_sm = 10`): even at zero encryption noise, flooded decryption of `m = ![4, 0]` admits
an output `y = ![-6, 0]` with error `10 > 2 * M_max` (flipping the sign), and `0` lies in the
flooded decryption support of both `![4, 0]` and `![-4, 0]`. -/
example :
    let mPlus : BoundedPoly 2 4 := ⟨Negacyclic.ofCoeffs ![4, 0], fun i => by fin_cases i <;> decide⟩
    let mMinus : BoundedPoly 2 4 := ⟨Negacyclic.ofCoeffs ![-4, 0], fun i => by
      fin_cases i <;> decide⟩
    let ctPlus := CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 mPlus.poly 0
    let ctMinus := CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 mMinus.poly 0
    (∃ y ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctPlus)).support,
      (2 * 4 : ℤ) < |(y - mPlus.poly).coeffs 0|) ∧
    0 ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctPlus)).support ∧
    0 ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctMinus)).support := by
  intro mPlus mMinus ctPlus ctMinus
  have hlift (m : BoundedPoly 2 4) :
      centerLiftPoly ((CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 m.poly 0).phase 0) =
        m.poly := by
    rw [CKKS.phase_encrypt, add_zero]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real fun i => by
      have hm : |(m.poly.coeffs i : ℝ)| ≤ 4 := by exact_mod_cast m.bound i
      linarith
  have hmem (m : BoundedPoly 2 4) (v : Fin 2 → ℤ) (hv : ∀ i, |v i| ≤ (10 : ℤ)) :
      m.poly + Negacyclic.ofCoeffs v ∈
        (ProbComp.eval (ckksFloodedDecComp 10 (0 : Negacyclic (ZMod 101) 2)
          (CKKS.encrypt 0 0 m.poly 0))).support := by
    rw [ckksFloodedDecComp]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, hlift m]
    exact ⟨v, mem_support_eval_sampleBox_iff.mpr hv, rfl⟩
  refine ⟨⟨mPlus.poly + Negacyclic.ofCoeffs ![-10, 0], hmem mPlus ![-10, 0] (fun i => by
      fin_cases i <;> decide), by decide⟩, ?_, ?_⟩
  · have h0 : mPlus.poly + Negacyclic.ofCoeffs ![-4, 0] = 0 := by
      ext i; fin_cases i <;> decide
    rw [← h0]
    exact hmem mPlus ![-4, 0] (fun i => by fin_cases i <;> decide)
  · have h0 : mMinus.poly + Negacyclic.ofCoeffs ![4, 0] = 0 := by
      ext i; fin_cases i <;> decide
    rw [← h0]
    exact hmem mMinus ![4, 0] (fun i => by fin_cases i <;> decide)

/-- Concrete unit `1 + 2X ∈ Negacyclic (ZMod 17) 2` with inverse `7 + 3X`. -/
private def unitMask2_17 : (Negacyclic (ZMod 17) 2)ˣ where
  val := Negacyclic.ofCoeffs ![1, 2]
  inv := Negacyclic.ofCoeffs ![7, 3]
  val_inv := by
    ext i
    fin_cases i <;> decide
  inv_val := by
    ext i
    fin_cases i <;> decide

/-- Concrete unconditional Li-Micciancio secret-key recovery at `d = 2, q = 17` for both
centered-lift and complex-slot `CKKS.decrypt` (`Δ = 100`) observations. -/
example :
    let s : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![3, 5]
    let m : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct := CKKS.encrypt s unitMask2_17.val m e
    recoverSecret unitMask2_17 ct (centerLiftPoly (ct.phase s)) = s ∧
    recoverSecret unitMask2_17 ct
      (CKKS.encode (m := 1) le_rfl 100
        (CKKS.decrypt (pow_ne_zero 1 two_ne_zero) 100 s ct)) = s :=
  ⟨recoverSecret_encrypt_eq _ unitMask2_17 _ _,
    recoverSecret_of_decrypt_eq (m := 1) le_rfl (by norm_num : (100 : ℝ) ≠ 0) _ unitMask2_17 _ _⟩

private theorem nowrap17_of_mem_ternaryErr {d : ℕ} {m e : Negacyclic ℤ d}
    (hm : ∀ i : Fin d, |m.coeffs i| ≤ (3 : ℤ))
    (he : e ∈ (ternaryErr d).support) (i : Fin d) :
    |((m + e).coeffs i : ℝ)| < (17 : ℝ) / 2 := by
  have hm' : |(m.coeffs i : ℝ)| ≤ 3 := by exact_mod_cast hm i
  have he' : |(e.coeffs i : ℝ)| ≤ 1 := by exact_mod_cast abs_le_one_of_mem_ternaryErr he i
  rw [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (m.coeffs i : ℝ) (e.coeffs i : ℝ)]

/-- Positive splitting-prime `d = 2 ^ 1` (`m = 1, q = 17`, `4 ∣ 16`) witness:
`nonUnitFraction = 33 / 289 ≤ 2 / 17`, `CloseTo unitMaskLaw uniform (2 / 17)`, and
`indCPADAdvantage = 256 / 289` on unmodified `standardCKKSScheme`. -/
example (secretLaw : PMF (Negacyclic (ZMod 17) (2 ^ 1))) :
    let m₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 0]
    let m₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![3, 0]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) = 33 / 289 ∧
    nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) ≤ ((2 ^ 1 : ℕ) : ℝ≥0) / (17 : ℝ≥0) ∧
    CloseTo (unitMaskLaw (2 ^ 1) 17) (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 1)))
      ((((2 ^ 1 : ℕ) : ℝ≥0) / (17 : ℝ≥0) : ℝ≥0)) ∧
    indCPADAdvantage (standardCKKSScheme secretLaw (ternaryErr (2 ^ 1)))
      (liMicciancioAdversary 1 m₀ m₁) = 256 / 289 := by
  intro m₀ m₁
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hdvd : 2 * 2 ^ 1 ∣ 17 - 1 := by decide
  have hm₀ : ∀ i : Fin (2 ^ 1), |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have hm₁ : ∀ i : Fin (2 ^ 1), |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have h16 : (1 : ℝ≥0) - ((17 : ℕ) : ℝ≥0)⁻¹ = 16 / 17 := by
    apply NNReal.coe_injective
    have hle : (((17 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [NNReal.coe_sub hle]; norm_num
  have hnon : nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) = 33 / 289 := by
    rw [nonUnitFraction_negacyclic_two_pow_prime_eq 1 17 hdvd, h16]
    apply NNReal.coe_injective
    have hle : ((16 / 17 : ℝ≥0) ^ (2 ^ 1)) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [NNReal.coe_sub hle]; norm_num
  have hstd := indCPADAdvantage_standardCKKSScheme_two_pow_prime_eq hdvd 1 secretLaw
    (ternaryErr (2 ^ 1)) m₀ m₁ (fun _ => abs_le_one_of_mem_ternaryErr)
    (fun _ => nowrap17_of_mem_ternaryErr hm₀) (fun _ => nowrap17_of_mem_ternaryErr hm₁)
    ⟨0, by decide⟩
  have h256 : ((16 / 17 : ℝ≥0) ^ (2 ^ 1)) = 256 / 289 := by
    apply NNReal.coe_injective; norm_num
  exact ⟨hnon, nonUnitFraction_negacyclic_two_pow_prime_le 1 17 hdvd,
    closeTo_unitMaskLaw_uniform_two_pow_prime 1 17 hdvd, by rwa [h16, h256] at hstd⟩

private def isNearMod (q x y : ℕ) : Bool :=
  decide (x % q = y % q) || decide (x % q = (y + 1) % q) || decide ((x + 1) % q = y % q)

private def ternary1DDistinguisher (q : ℕ → ℕ) :
    ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) q :=
  fun κ A b =>
    let a0 := (A 0 0 0).val
    let b0 := (b 0 0).val
    pure (isNearMod (q κ) b0 0 || isNearMod (q κ) b0 a0 || isNearMod (q κ) (b0 + a0) 0)

private noncomputable def ternary1DVec (q : ℕ) : PMF (Fin 1 → Fin 1 → ZMod q) :=
  (ternaryErr 1).map fun p _ i => (castPoly (q := q) p).coeffs i

private theorem isNearMod_iff {q : ℕ} (m n : ℕ) :
    isNearMod q m n = true ↔
      (m : ZMod q) = n ∨ (m : ZMod q) = n + 1 ∨ (m : ZMod q) + 1 = n := by
  simp only [isNearMod, Bool.or_eq_true, decide_eq_true_eq, ← ZMod.natCast_eq_natCast_iff',
    Nat.cast_add, Nat.cast_one, or_assoc]

private theorem ternary1DCheck_iff {q : ℕ} [NeZero q] (a b : ZMod q) :
    (isNearMod q b.val 0 || isNearMod q b.val a.val || isNearMod q (b.val + a.val) 0) = true ↔
      b ∈ ({0, 1, -1, a, a + 1, a - 1, -a, -a + 1, -a - 1} : Finset (ZMod q)) := by
  simp only [Bool.or_eq_true, isNearMod_iff, Nat.cast_add, ZMod.natCast_zmod_val,
    Nat.cast_zero, zero_add, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (((h | h | h) | (h | h | h)) | (h | h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_sub_of_add_eq h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_neg_of_add_eq_zero_left h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        linear_combination h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        linear_combination h))))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> grind

private theorem isPPT_ternary1DDistinguisher (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat) :
    (ternary1DDistinguisher q).IsPPT := by
  open Turing.MultiTapeTM in
  let encIn := ModuleLWE.encInput (fun _ => 1) (fun _ => 1) (fun _ => 1) q
  have hκ : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => x.secParam)
      encIn encUnary :=
    ModuleLWE.Input.computableInPolyTime_secParam ComputableInPolyTime.id'
  have _hq' : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => q x.secParam)
      encIn encNat := hq.comp hκ
  have _hmat := ModuleLWE.Input.computableInPolyTime_matrixResidues
    (ComputableInPolyTime.id' (encIn := encIn))
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
  have _htgt := ModuleLWE.Input.computableInPolyTime_targetResidues
    (ComputableInPolyTime.id' (encIn := encIn))
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
  have _ha : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => (x.matrix 0 0 0).val)
      encIn encNat := by
    refine (by realize_ppt : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
        (((List.ofFn fun i => polyVecResidues (x.matrix i)).headD []).headD []).headD 0)
      encIn encNat).of_enc_eq fun x => ?_
    simp [polyVecResidues, polyResidues]
  have _hb : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => (x.target 0 0).val)
      encIn encNat := by
    refine (by realize_ppt : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
        ((polyVecResidues x.target).headD []).headD 0)
      encIn encNat).of_enc_eq fun x => ?_
    simp [polyVecResidues, polyResidues]
  change Probability.IsPPTOn encIn encBool fun x =>
    pure (isNearMod (q x.secParam) (x.target 0 0).val 0 ||
      isNearMod (q x.secParam) (x.target 0 0).val (x.matrix 0 0 0).val ||
      isNearMod (q x.secParam) ((x.target 0 0).val + (x.matrix 0 0 0).val) 0)
  exact (by realize_ppt [isNearMod] : ComputableInPolyTime
    (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
      isNearMod (q x.secParam) (x.target 0 0).val 0 ||
      isNearMod (q x.secParam) (x.target 0 0).val (x.matrix 0 0 0).val ||
      isNearMod (q x.secParam) ((x.target 0 0).val + (x.matrix 0 0 0).val) 0)
    encIn encBool).isPPTOn

private theorem realGame_ternary1D_eq_pure_true (q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
      (ternary1DDistinguisher q κ) = PMF.pure true := by
  simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ternary1DDistinguisher, pmf_norm,
    ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun A _ => ?_
  have hmem {v : Fin 1 → Fin 1 → ZMod (q κ)} (hv : v ∈ (ternary1DVec (q κ)).support) :
      v 0 0 = -1 ∨ v 0 0 = 0 ∨ v 0 0 = 1 := by
    simp only [ternary1DVec, ternaryErr, PMF.support_map, Set.mem_image] at hv
    obtain ⟨_, ⟨k, _, rfl⟩, rfl⟩ := hv
    fin_cases k <;> simp [Negacyclic.castPoly]
  have hsam : ModuleLWE.sample A s e 0 0 = A 0 0 0 * s 0 0 + e 0 0 := by
    have hof := congrFun (congrArg Negacyclic.coeffs
      (congrFun (ModuleLWE.ofCoeffs_comp_sample A s e) 0)) 0
    simpa [Matrix.mulVec, dotProduct, Negacyclic.coeffs_mul, negacyclicMul, rotMatrix] using hof
  refine congrArg PMF.pure ((ternary1DCheck_iff (A 0 0 0) (ModuleLWE.sample A s e 0 0)).mpr ?_)
  rw [hsam]
  rcases hmem hs with hs' | hs' | hs' <;> rcases hmem he with he' | he' | he' <;>
    simp [hs', he', sub_eq_add_neg]

private theorem randomGame_ternary1D_succ_le (q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    Game.succProbability (ModuleLWE.randomGame (ternary1DDistinguisher q κ)) ≤
      9 * (q κ : ℝ≥0)⁻¹ := by
  have hinner (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (q κ))) :
      ((PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod (q κ))).bind fun b =>
        PMF.pure (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
          isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0)) true ≤
      ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by
    let e1 : (Fin 1 → Fin 1 → ZMod (q κ)) ≃ ZMod (q κ) :=
      { toFun := fun b => b 0 0
        invFun := fun z _ _ => z
        left_inv := fun b => funext fun i => funext fun j => by
          rw [Fin.eq_zero i, Fin.eq_zero j]
        right_inv := fun _ => rfl }
    have hcard : (Finset.univ.filter fun b : Fin 1 → Fin 1 → ZMod (q κ) =>
        (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
          isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0) = true).card ≤ 9 := by
      let S : Finset (ZMod (q κ)) :=
        {0, 1, -1, A 0 0 0, A 0 0 0 + 1, A 0 0 0 - 1, -A 0 0 0, -A 0 0 0 + 1, -A 0 0 0 - 1}
      have hsub : (Finset.univ.filter fun b : Fin 1 → Fin 1 → ZMod (q κ) =>
          (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
            isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0) = true).card ≤ S.card :=
        Finset.card_le_card_of_injOn e1
          (fun b hb => (ternary1DCheck_iff (A 0 0 0) (b 0 0)).mp (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h => e1.injective h)
      exact hsub.trans (by
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact (Finset.card_insert_le _ _).trans (by simp))
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_congr e1, ZMod.card,
      mul_ite, mul_one, mul_zero, eq_comm (a := true), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (q κ))), ENNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hprob : ModuleLWE.randomGame (ternary1DDistinguisher q κ) true ≤
      ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by
    simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, ternary1DDistinguisher,
      ProbComp.eval_pure, PMF.bind_apply]
    calc ∑' A, PMF.uniformOfFintype _ A * _
        ≤ ∑' A, PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (q κ))) A *
            ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) :=
          tsum_le_tsum fun A => mul_le_mul_of_nonneg_left (hinner A) (by positivity)
      _ = ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hprob).trans_eq (ENNReal.toNNReal_coe _)

/-- Negative `d = 1` witness: for any poly-time computable modulus family `q` with negligible `q⁻¹`
(matching the premises of the retired degree-`1` prime theorem), rank-1 degree-`1`
`DecisionModuleLWEWith` fails for ternary secrets and ternary errors via the strict-PPT
distinguisher `ternary1DDistinguisher`. -/
private theorem not_decisionModuleLWEWith_degOne_ternary (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat)
    (hq_neg : Negligible fun κ => (q κ : ℝ≥0)⁻¹) :
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun _ => 1) q
        (fun κ => ternary1DVec (q κ)) (fun κ => ternary1DVec (q κ)) := by
  intro hlwe
  have hneg := hlwe (ternary1DDistinguisher q) (isPPT_ternary1DDistinguisher q hq)
  have hsum : Negligible fun κ =>
      Game.advantage (ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
        (ternary1DDistinguisher q κ))
        (ModuleLWE.randomGame (ternary1DDistinguisher q κ)) +
      9 * (q κ : ℝ≥0)⁻¹ :=
    hneg.add (hq_neg.const_mul 9)
  refine Cslib.Crypto.not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero
    (negligible_of_le hsum fun κ => ?_)
  have hreal : Game.succProbability (ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
      (ternary1DDistinguisher q κ)) = 1 := by
    rw [realGame_ternary1D_eq_pure_true q κ, Game.succProbability]
    simp
  have hrand := randomGame_ternary1D_succ_le q κ
  rw [Game.advantage, hreal, NNReal.nnDist_eq]
  exact le_trans (tsub_le_iff_right.mp le_rfl) (add_le_add (le_max_left _ _) hrand)

/-- Concrete parameter-free negative `d = 1` witness at `q κ = 2 ^ κ + 1`: refutes
`DecisionModuleLWEWith` at degree `d = 1` for ternary secrets and errors with zero free
parameters. -/
example :
    let q : ℕ → ℕ := fun κ => 2 ^ κ + 1
    have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun _ => 1) q
        (fun κ => ternary1DVec (q κ)) (fun κ => ternary1DVec (q κ)) := by
  intro q
  have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
  have hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
    have hpow := Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow
    realize_ppt [q]
  have hneg : Negligible fun κ => (q κ : ℝ≥0)⁻¹ :=
    negligible_of_le Cslib.Crypto.negligible_inv_two_pow fun κ => by
      refine inv_anti₀ (by positivity) ?_
      have hle : (2 : ℕ) ^ κ ≤ q κ := Nat.le_succ _
      exact_mod_cast hle
  exact not_decisionModuleLWEWith_degOne_ternary q hq hneg

open Classical in
/-- Explicit 2-Enc, 0-Dec passive `INDCPAAdversary` breaking zero-noise symmetric unit-mask CKKS. -/
private noncomputable def twoEncZeroNoisePassiveBreak {d q : ℕ} (m₀ m₁ : Negacyclic ℤ d) :
    INDCPAAdversary (Negacyclic ℤ d) (Ciphertext d q) Unit Unit :=
  fun _ => do
    let ct₀ ← ProbOracleComp.query (INDCPAQuery.enc 0 0)
    let ct₁ ← ProbOracleComp.query (INDCPAQuery.enc m₀ m₁)
    if h : IsUnit ct₀.mask then
      return decide (ct₁.phase (h.unit⁻¹.val * ct₀.body) = castPoly m₁)
    else
      return false

/-- Negative 2-Enc / 0-Dec passive-break witness on zero-noise symmetric unit-mask CKKS at
`d = 2, q = 17`: single-ciphertext passive advantage is identically `0`
(`unitMaskCiphertextLaw_uniformSecret_eq`), yet `twoEncZeroNoisePassiveBreak` achieves
`indCPAAdvantage = 1` (and `indCPADAdvantage = 1` via `liftPassiveAdversary`) with `0` decryption
queries, confirming that 1-Enc security does not isolate `Dec` or imply 2-Enc passive `IND-CPA`. -/
example :
    let secretLaw := PMF.uniformOfFintype (Negacyclic (ZMod 17) 2)
    let scheme := unitMaskCKKSScheme (d := 2) (q := 17) secretLaw (PMF.pure 0)
    let B := twoEncZeroNoisePassiveBreak (d := 2) (q := 17) 0 1
    unitMaskCiphertextLaw secretLaw (PMF.pure 0) 0 =
      unitMaskCiphertextLaw secretLaw (PMF.pure 0) 1 ∧
    DecQueryBounded (Out := Negacyclic ℤ 2) (liftPassiveAdversary B) 0 ∧
    indCPAAdvantage scheme B = 1 ∧
    indCPADAdvantage scheme (liftPassiveAdversary B) = 1 := by
  intro secretLaw scheme B
  have hgame (b : Bool) : indCPAGame scheme b B = PMF.pure b := by
    unfold indCPAGame
    simp only [scheme, unitMaskCKKSScheme, B, twoEncZeroNoisePassiveBreak, unitMaskLaw,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, indCPAOracle, runWith_norm,
      pmf_norm, ite_self]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun u₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun u₁ _ => ?_
    have hmask : (CKKS.encrypt s u₀.val 0 0).mask = u₀.val := by rw [CKKS.encrypt_eq]
    have hu : IsUnit (CKKS.encrypt s u₀.val 0 0).mask := by rw [hmask]; exact u₀.isUnit
    have hrec : hu.unit⁻¹.val * (CKKS.encrypt s u₀.val 0 0).body = s := by
      have hval : hu.unit.val = u₀.val := hu.unit_spec.trans hmask
      have hbody : (CKKS.encrypt s u₀.val 0 0).body = hu.unit.val * s := by
        rw [hval, CKKS.encrypt_eq]; simp
      rw [hbody, ← mul_assoc, Units.inv_mul, one_mul]
    rw [dite_eq_left hu]
    simp only [runWith_norm, pmf_norm, hrec, CKKS.phase_encrypt, add_zero]
    cases b
    · have hne : (0 : Negacyclic (ZMod 17) 2) ≠ 1 := fun h => by
        have h0 := congrArg (fun p : Negacyclic (ZMod 17) 2 => p.coeffs 0) h
        exact absurd h0 (by decide)
      simp [hne]
    · simp
  have hadv : indCPAAdvantage scheme B = 1 := by
    rw [indCPAAdvantage, hgame false, hgame true, Game.advantage_pure_false_left]
    simp [Game.succProbability]
  exact ⟨unitMaskCiphertextLaw_uniformSecret_eq (PMF.pure 0) 0 1,
    decQueryBounded_liftPassiveAdversary B, hadv,
    (indCPADAdvantage_liftPassiveAdversary scheme B).trans hadv⟩

/-- Degree-`1` prime `q = 17` sanity check exercising `closeTo_unitMaskLaw_uniform_prime`,
`liMicciancioAdversary` (`DecQueryBounded _ 1`), and exact `= 1` / `= 16 / 17` query-level attack
advantages (see the negative `d = 1` witness above for why short-secret 1D Module-LWE fails). -/
example (secretLaw : PMF (Negacyclic (ZMod 17) 1)) :
    let m₀ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![0]
    let m₁ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![3]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    CloseTo (unitMaskLaw 1 17) (PMF.uniformOfFintype (Negacyclic (ZMod 17) 1))
      ((((17 : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞) ∧
    DecQueryBounded (liMicciancioAdversary (q := 17) 1 m₀ m₁) 1 ∧
    indCPADAdvantage (unitMaskCKKSScheme secretLaw (ternaryErr 1))
      (liMicciancioAdversary 1 m₀ m₁) = 1 ∧
    indCPADAdvantage (standardCKKSScheme secretLaw (ternaryErr 1))
      (liMicciancioAdversary 1 m₀ m₁) = 16 / 17 := by
  intro m₀ m₁
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hm₀ : ∀ i : Fin 1, |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by
    rw [Fin.eq_zero i]
    decide
  have hm₁ : ∀ i : Fin 1, |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by
    rw [Fin.eq_zero i]
    decide
  have hsep : ∃ i : Fin 1, 2 * (1 : ℤ) < |m₁.coeffs i - m₀.coeffs i| := ⟨0, by decide⟩
  have hstd := indCPADAdvantage_standardCKKSScheme_prime_eq 1 secretLaw (ternaryErr 1) m₀ m₁
    (fun _ => abs_le_one_of_mem_ternaryErr) (fun _ => nowrap17_of_mem_ternaryErr hm₀)
    (fun _ => nowrap17_of_mem_ternaryErr hm₁) hsep
  have h16 : (1 : ℝ≥0) - (17 : ℝ≥0)⁻¹ = 16 / 17 := by
    apply NNReal.coe_injective
    have hle : ((17 : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    rw [NNReal.coe_sub hle]
    norm_num
  refine ⟨closeTo_unitMaskLaw_uniform_prime 17,
    decQueryBounded_liMicciancioAdversary 1 m₀ m₁,
    indCPADAdvantage_unitMaskCKKSScheme_eq_one 1 secretLaw (ternaryErr 1) m₀ m₁
      (fun _ => abs_le_one_of_mem_ternaryErr) (fun _ => nowrap17_of_mem_ternaryErr hm₀)
      (fun _ => nowrap17_of_mem_ternaryErr hm₁) hsep,
    hstd.trans h16⟩

/-- Exact `IND-CPA^D` advantage `= 1` break witness against the complex-slot `CKKS.decrypt` oracle
at `d = 2` (`m = 1`), `q = 17`, `Δ = 100`, `B_e = 1`. -/
example (secretLaw : PMF (Negacyclic (ZMod 17) (2 ^ 1))) :
    let m₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 0]
    let m₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![3, 0]
    DecQueryBounded (liMicciancioDecodedAdversary (q := 17) (m := 1) le_rfl 100 1 m₀ m₁) 1 ∧
    indCPADAdvantage (unitMaskCKKSDecodedScheme (m := 1) 100 secretLaw (ternaryErr (2 ^ 1)))
      (liMicciancioDecodedAdversary (m := 1) le_rfl 100 1 m₀ m₁) = 1 := by
  intro m₀ m₁
  have hm₀ : ∀ i : Fin 2, |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have hm₁ : ∀ i : Fin 2, |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  exact ⟨decQueryBounded_liMicciancioDecodedAdversary (m := 1) le_rfl 100 1 m₀ m₁,
    indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one (m := 1) le_rfl (by norm_num) 1
      secretLaw (ternaryErr (2 ^ 1)) m₀ m₁ (fun _ => abs_le_one_of_mem_ternaryErr)
      (fun _ => nowrap17_of_mem_ternaryErr hm₀) (fun _ => nowrap17_of_mem_ternaryErr hm₁)
      ⟨0, by decide⟩⟩

end INDCPADAndLiMicciancio

section LeveledApproxWitnesses

open Cslib.ForMathlib Polynomial.Chebyshev

private noncomputable def dyadicParams : LeveledParams 2 where
  q k := 2 ^ (40 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (40 + 30 * (k + 1)) = (2 : ℝ) ^ (40 + 30 * k) * (2 : ℝ) ^ 30 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 4 + 3 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 1
  secretBound := 1
  freshBound := 4

private theorem dyadicEncode_err_le (ℓ : ℕ) (u : Fin (2 ^ 2 / 2) → ℂ)
    (e : Negacyclic ℤ (2 ^ 2)) (he : ∀ i : Fin (2 ^ 2), |e.coeffs i| ≤ (1 : ℕ))
    (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (m := 2) (by decide) (dyadicParams.Δ ℓ) u + e) j -
      (dyadicParams.Δ ℓ : ℂ) * u j‖ ≤ 6 :=
  (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 2) (by decide) (dyadicParams.Δ ℓ) u e
    (B := 1) (fun i => by exact_mod_cast he i) j).trans (by norm_num)

private noncomputable def dyadicKey : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]

private noncomputable def dyadicErr : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]

private noncomputable def dyadicMask (k : ℕ) : Negacyclic (ZMod (dyadicParams.q k)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![3, 5, 7, 11]

private theorem abs_dyadicKey_le : ∀ i : Fin (2 ^ 2), |dyadicKey.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private theorem abs_dyadicErr_le : ∀ i : Fin (2 ^ 2), |dyadicErr.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private noncomputable def dyadicRlk (k : ℕ) :
    KeySwitchKey (2 ^ 2) (dyadicParams.q k) (dyadicParams.ksLen k) :=
  kskEncrypt dyadicParams.b (castPoly dyadicKey) (castPoly dyadicKey ^ 2) (fun _ => dyadicMask k)
    (fun _ => dyadicErr)

private theorem dyadicRlk_valid : dyadicParams.ValidRelinKeys dyadicKey dyadicRlk :=
  ⟨abs_dyadicKey_le, fun _ => ⟨fun _ => dyadicErr, isKSK_kskEncrypt _ _ _ _ _,
    fun _ => abs_dyadicErr_le⟩⟩

private noncomputable def dyadicRotKeys (k : ℕ) :
    Fin (2 - 1) → KeySwitchKey (2 ^ 2) (dyadicParams.q k) (dyadicParams.ksLen k) := fun r =>
  let s' := castPoly (q := dyadicParams.q k) dyadicKey
  let target := galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 2))
    (odd_powMod_five 2 (2 ^ r.val)) s'
  kskEncrypt dyadicParams.b s' target (fun _ => dyadicMask k) (fun _ => dyadicErr)

private theorem dyadicSoftmaxErr_lt :
    ckksSoftmaxErr dyadicParams 2 2 0 1 (1 / 3) 6 < 2 ^ 23 := by
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, ckksInvLoopErr, dropLevelsErr, dropErr,
    ckksTotalSumsErr, ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr,
    rescaleNoise, Fin.sum_univ_one, Fin.prod_univ_two, dyadicParams]
  norm_num
  linarith

-- Homomorphic reciprocal `ckksInv` (`r = 2`): non-constant slots `(1/2, 3/2)`, ternary secret,
-- nonzero KSK and fresh noise (`E_in = 6`), both slots strictly `< 1 / 5`.
private example :
    let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else (3 / 2 : ℂ)
    let ct_x := encrypt (castPoly (q := dyadicParams.q 2) dyadicKey) (dyadicMask 2)
      (encode (m := 2) (by decide) (dyadicParams.Δ 2) z) dyadicErr
    z ⟨0, by decide⟩ ≠ z ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksInv dyadicParams dyadicRlk 2 0 ct_x) j - (z j)⁻¹‖ < 1 / 5 := by
  intro z ct_x
  have hM_y j : ‖1 - z j‖ ≤ (1 / 2 : ℝ) := by fin_cases j <;> norm_num [z]
  have hE_le : ckksInvErr dyadicParams (1 / 2) 2 0 6 < 2 ^ 15 := by
    simp only [ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise, dyadicParams]
    norm_num
  have hnowrap : dyadicParams.Δ 0 * (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) +
      ckksInvErr dyadicParams (1 / 2) 2 0 6 < (dyadicParams.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [dyadicParams] at hE_le ⊢
    norm_num
    linarith
  refine ⟨by norm_num [z], fun j => ?_⟩
  have hz : z j ≠ 0 := by fin_cases j <;> norm_num [z]
  have hdec := decrypt_ckksInv_error_le dyadicParams (fun _ => dyadicRlk_valid) ct_x _ z
    (fun _ => hM_y) (fun _ => phase_encrypt _ _ _ _)
    (fun _ => dyadicEncode_err_le 2 z dyadicErr abs_dyadicErr_le) hnowrap j hz
  refine hdec.trans_lt ?_
  have hana : ‖1 - z j‖ ^ (2 ^ 2) / ‖z j‖ ≤ 1 / 8 := by fin_cases j <;> norm_num [z]
  simp only [dyadicParams] at hE_le ⊢
  linarith

-- Homomorphic division `ckksDiv` (`r = 2`): non-constant slots with distinct quotients
-- `a / b = (2, 4 / 3)`, both slots strictly `< 1 / 5`.
private example :
    let a : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 : ℂ) else (2 : ℂ)
    let b : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else (3 / 2 : ℂ)
    let ct_a := encrypt (castPoly (q := dyadicParams.q 1) dyadicKey) (dyadicMask 1)
      (encode (m := 2) (by decide) (dyadicParams.Δ 1) a) dyadicErr
    let ct_b := encrypt (castPoly (q := dyadicParams.q 3) dyadicKey) (dyadicMask 3)
      (encode (m := 2) (by decide) (dyadicParams.Δ 3) b) dyadicErr
    a ⟨0, by decide⟩ / b ⟨0, by decide⟩ ≠ a ⟨1, by decide⟩ / b ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksDiv dyadicParams dyadicRlk 2 0 ct_a ct_b) j - a j / b j‖ < 1 / 5 := by
  intro a b ct_a ct_b
  have hM_a j : ‖a j‖ ≤ (2 : ℝ) := by fin_cases j <;> norm_num [a]
  have hM_y j : ‖1 - b j‖ ≤ (1 / 2 : ℝ) := by fin_cases j <;> norm_num [b]
  have hE_le : ckksDivErr dyadicParams 2 (1 / 2) 2 0 6 6 < 2 ^ 15 := by
    simp only [ckksDivErr, ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise,
      Fin.prod_univ_two, dyadicParams]
    norm_num
  have hnowrap : dyadicParams.Δ 0 * (2 * ∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) +
      ckksDivErr dyadicParams 2 (1 / 2) 2 0 6 6 < (dyadicParams.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [dyadicParams] at hE_le ⊢
    norm_num
    linarith
  refine ⟨by norm_num [a, b], fun j => ?_⟩
  have hb : b j ≠ 0 := by fin_cases j <;> norm_num [b]
  have hdec := decrypt_ckksDiv_error_le dyadicParams dyadicRlk_valid ct_a ct_b _ _ a b hM_a
    (fun _ => hM_y) (phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _)
    (dyadicEncode_err_le 1 a dyadicErr abs_dyadicErr_le)
    (fun _ => dyadicEncode_err_le 3 b dyadicErr abs_dyadicErr_le) hnowrap j hb
  refine hdec.trans_lt ?_
  have hana : ‖a j‖ * (‖1 - b j‖ ^ (2 ^ 2) / ‖b j‖) ≤ 1 / 8 := by fin_cases j <;> norm_num [a, b]
  simp only [dyadicParams] at hE_le ⊢
  linarith

-- `ckksInv` `r = 0` boundary: universally quantified over all `rlk`, `s_key`, and `ct_x`,
-- requiring no key-validity, domain-radius, or input-phase hypotheses.
private example (rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (dyadicParams.q k) (dyadicParams.ksLen k))
    (s_key : Negacyclic ℤ (2 ^ 2)) (ct_x : Ciphertext (2 ^ 2) (dyadicParams.q 0))
    (j : Fin (2 ^ 2 / 2)) :
    (∃ v' : Negacyclic ℤ (2 ^ 2),
      (ckksInv dyadicParams rlk 0 0 ct_x).phase (castPoly (q := dyadicParams.q 0) s_key) =
        castPoly (q := dyadicParams.q 0) v' ∧
      ∀ j', ‖embedInt (pow_ne_zero 2 two_ne_zero) v' j' - (dyadicParams.Δ 0 : ℂ) * 1‖ ≤ 1 / 2) ∧
    ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
        (castPoly (q := dyadicParams.q 0) s_key)
        (ckksInv dyadicParams rlk 0 0 ct_x) j - (1 : ℂ)⁻¹‖ ≤ (1 / 2) / dyadicParams.Δ 0 := by
  refine ⟨ckksInv_phase_and_error_le dyadicParams (M_y := 0) (E_in := 0)
    (fun h => absurd rfl h) ct_x 0 (fun _ => 1) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h), ?_⟩
  have hdec := decrypt_ckksInv_error_le dyadicParams (s := s_key) (rlk := rlk)
    (fun h => absurd rfl h) ct_x 0 (fun _ => 1) (M_y := 0) (E_in := 0)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp [ckksInvErr, dyadicParams]
      norm_num) j one_ne_zero
  simpa only [ckksInvErr, sub_self, norm_zero, pow_zero, zero_pow (by decide : (1 : ℕ) ≠ 0),
    zero_div, add_zero] using hdec

-- BSGS Chebyshev + bootstrap joint-satisfiability witness (`m = 2`, `b = 1`, `s = 2`, `ℓ = 0`,
-- `N = 8`, distinct real slots `u = (1 / 2, -1 / 2)`, degree-7 `c`, `< 1`).
private example :
    let u : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let ct_x := encrypt (castPoly (q := dyadicParams.q 4) dyadicKey) (dyadicMask 4)
      (encode (m := 2) (by decide) (dyadicParams.Δ 4) (fun j => (u j : ℂ))) dyadicErr
    let c : Fin (2 ^ (1 + 2)) → ℝ := fun i =>
      if i.val = 0 ∨ i.val = 7 then (1 / 200 : ℝ) else 0
    let E := ckksChebBSGSErr dyadicParams 1 2 0 6 c
    let y₀ := (decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
      (castPoly (q := dyadicParams.q 0) dyadicKey)
      (ckksChebBSGS dyadicParams dyadicRlk 1 2 0 c ct_x) ⟨0, by decide⟩).re
    let out_eval : ℂ := ((4 / (2 * Real.pi)) * doubleAngleStep^[1] y₀ : ℝ)
    dyadicParams.ValidRelinKeys dyadicKey dyadicRlk ∧ E < 2 ^ 15 ∧
      (∀ j : Fin (2 ^ 2 / 2), ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksChebBSGS dyadicParams dyadicRlk 1 2 0 c ct_x) j -
        ((chebSum c (u j) : ℝ) : ℂ)‖ ≤ E / dyadicParams.Δ 0) ∧
      ‖out_eval - ((-1 : ℝ) : ℂ)‖ < 1 := by
  intro u ct_x c E y₀ out_eval
  have herr : E < 2 ^ 15 := by
    simp only [E, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
      mulRescaleErr, rescaleNoise, chebQuot, chebRem, dyadicParams, c,
      Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
    norm_num
  have hc : ∑ i : Fin (2 ^ (1 + 2)), |c i| = 1 / 100 := by
    simp only [c, Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reducePow, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  have hnowrap : dyadicParams.Δ 0 * (∑ i : Fin (2 ^ (1 + 2)), |c i|) + E <
      (dyadicParams.q 0 : ℝ) / 2 := by
    rw [hc]
    simp only [dyadicParams, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hu : ∀ j : Fin (2 ^ 2 / 2), |u j| ≤ 1 := fun j => by
    simp only [u]
    split_ifs <;> norm_num
  have happrox : |chebSum c (u ⟨0, by decide⟩) -
      Real.cos ((2 * Real.pi * 3 / 4 - Real.pi / 2) / 2 ^ 1)| ≤ 1 / 100 := by
    rw [show (2 * Real.pi * 3 / 4 - Real.pi / 2) / 2 ^ 1 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, sub_zero]
    have hsum : chebSum c (1 / 2 : ℝ) =
        (1 / 200) * (1 + (Polynomial.Chebyshev.T ℝ (7 : ℤ)).eval (1 / 2 : ℝ)) := by
      simp only [chebSum, c, Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reducePow,
        Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
        Polynomial.Chebyshev.T_zero, Polynomial.eval_one]
      norm_num
      ring
    have hT7 : (Polynomial.Chebyshev.T ℝ (7 : ℤ)).eval (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) from Real.cos_pi_div_three.symm,
        Polynomial.Chebyshev.T_real_cos]
      rw [show ((7 : ℤ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + 2 * Real.pi by
            simp only [Int.cast_ofNat]
            ring,
        Real.cos_add_two_pi, Real.cos_pi_div_three]
    change |chebSum c (1 / 2 : ℝ)| ≤ 1 / 100
    rw [hsum, hT7]
    norm_num
  have hδ : (1 : ℕ) ≠ 0 → 5 ^ (1 - 1) * ((1 / 100 : ℝ) + E / dyadicParams.Δ 0) ≤ 1 / 2 :=
    fun _ => by
      simp only [dyadicParams]
      linarith
  have hE_in := dyadicEncode_err_le 4 (fun i => (u i : ℂ)) dyadicErr abs_dyadicErr_le
  have hboot := bootstrap_modReduce_of_chebyshev dyadicParams dyadicKey dyadicRlk dyadicRlk_valid
    c ct_x _ u (phase_encrypt _ _ _ _) hu hE_in hnowrap ⟨0, by decide⟩ (q_boot := 4) (msg := -1)
    (ε := 1) (x := 3) (x_c2s := 3) (ε_c2s := 0) (ε_approx := 1 / 100) (ε_eval := 0) (k := 1)
    (r := 1) (out_eval := out_eval) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    happrox hδ (by simp [out_eval, y₀])
  refine ⟨dyadicRlk_valid, herr, decrypt_ckksChebBSGS_error_le dyadicParams dyadicKey dyadicRlk
    dyadicRlk_valid c ct_x _ u (phase_encrypt _ _ _ _) hu hE_in hnowrap, hboot.trans_lt ?_⟩
  have hfrac : (4 : ℝ) / (2 * Real.pi) < 2 / 3 :=
    (div_lt_iff₀ (by linarith [Real.pi_gt_three])).mpr (by linarith [Real.pi_gt_three])
  have hdiv : ckksChebBSGSErr dyadicParams 1 2 0 6 c / dyadicParams.Δ 0 < 1 / 100 := by
    have : E / dyadicParams.Δ 0 < 1 / 100 := by
      simp only [dyadicParams]
      linarith
    exact this
  nlinarith [Real.pi_gt_three, Real.pi_lt_four, show 0 < (4 : ℝ) / (2 * Real.pi) by positivity]

-- Shifted leveled homomorphic softmax (`r_exp = 2, r_inv = 2, c = 1`): non-constant input
-- `x = (0, 1)` with distinct softmax outputs, ternary secret, nonzero KSK/rot/fresh noise,
-- and both slots decrypted strictly within `< 1 / 10` of `softmax x j`.
private example :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then 0 else 1
    let ct_x := encrypt (castPoly (q := dyadicParams.q 6) dyadicKey) (dyadicMask 6)
      (encode (m := 2) (by decide) (dyadicParams.Δ 6) (fun j => (x j : ℂ))) dyadicErr
    softmax x ⟨0, by decide⟩ ≠ softmax x ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksSoftmax dyadicParams dyadicRlk 2 2 0 (dyadicRotKeys 3) 1 ct_x) j -
            (softmax x j : ℂ)‖ <
          1 / 10 := by
  intro x ct_x
  have hrot (r : Fin (2 - 1)) :
      IsKSK dyadicParams.b (castPoly (q := dyadicParams.q 3) dyadicKey)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 2))
          (odd_powMod_five 2 (2 ^ r.val)) (castPoly (q := dyadicParams.q 3) dyadicKey))
        (dyadicRotKeys 3 r) (fun _ => dyadicErr) :=
    isKSK_kskEncrypt _ _ _ _ _
  have hx i : |x i - 1| ≤ 1 := by fin_cases i <;> norm_num [x]
  have hlow i : -(2 ^ 2 : ℝ) ≤ x i - 1 := by fin_cases i <;> norm_num [x]
  have hSa : ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1) = 337 / 256 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, expApprox, x]
    norm_num
  have hMy : |1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)| ≤ 1 / 3 := by
    rw [hSa]
    norm_num
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hE_soft : ckksSoftmaxErr dyadicParams 2 2 0 1 (1 / 3) 6 < 2 ^ 23 := dyadicSoftmaxErr_lt
  have hnowrap : dyadicParams.Δ 0 * (Real.exp 1 * ∏ i : Fin 2, (1 + (1 / 3 : ℝ) ^ (2 ^ i.val))) +
      ckksSoftmaxErr dyadicParams 2 2 0 1 (1 / 3) 6 < (dyadicParams.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [dyadicParams] at hE_soft ⊢
    norm_num at he1 ⊢
    linarith
  have hdistinct : softmax x ⟨0, by decide⟩ ≠ softmax x ⟨1, by decide⟩ := by
    intro heq
    have hpos : 0 < ∑ i : Fin (2 ^ 2 / 2), Real.exp (x i) :=
      Finset.sum_pos (fun i _ => Real.exp_pos (x i)) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    have h01 : Real.exp (x ⟨0, by decide⟩) = Real.exp (x ⟨1, by decide⟩) :=
      (div_left_inj₀ hpos.ne').mp heq
    have hval := Real.exp_injective h01
    norm_num [x] at hval
  refine ⟨hdistinct, fun j => ?_⟩
  have hdec := decrypt_ckksSoftmax_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0)
    dyadicParams dyadicRlk_valid (dyadicRotKeys 3) (fun _ _ => dyadicErr)
    (fun _ => hrot) (fun _ _ _ => abs_dyadicErr_le) 1 ct_x _ x hx hlow (fun _ => hMy)
    (phase_encrypt _ _ _ _)
    (dyadicEncode_err_le 6 (fun i => (x i : ℂ)) dyadicErr abs_dyadicErr_le) hnowrap j
  refine lt_of_le_of_lt hdec ?_
  have hinv_ana : expApprox 2 (x j - 1) *
      (|1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)| ^ (2 ^ 2) /
        ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)) < 1 / 130 := by
    rw [hSa]
    fin_cases j <;> norm_num [expApprox, x]
  have hexp_ana :
      (∑ i : Fin (2 ^ 2 / 2), ((x i - 1) ^ 2 / 2 ^ 2) * Real.exp (x i - 1)) /
        ∑ i : Fin (2 ^ 2 / 2), Real.exp (x i - 1) < 1 / 12 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, Nat.reduceLT, ↓reduceDIte, zero_add]
    have h0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hx0 : x ⟨0, by decide⟩ - 1 = -1 := by norm_num [x]
    have hx1 : x ⟨1, by decide⟩ - 1 = 0 := by norm_num [x]
    simp only [hx0, hx1, Real.exp_zero, zero_pow two_ne_zero, zero_div, zero_mul, add_zero]
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.exp_neg_one_lt_half]
  have hdiv_bound : ckksSoftmaxErr dyadicParams 2 2 0 1 (1 / 3) 6 / dyadicParams.Δ 0 < 1 / 128 := by
    simp only [dyadicParams] at hE_soft ⊢
    norm_num
    linarith
  linarith

-- `ckksSoftmax` `r_exp = 0, r_inv = 0` boundary: universally quantified over all `rotKeys`,
-- proving rotation keys and denominator-radius bounds are unused at `r_inv = 0`.
private example
    (rotKeys : Fin (2 - 1) → KeySwitchKey (2 ^ 2) (dyadicParams.q 1) (dyadicParams.ksLen 1))
    (j : Fin (2 ^ 2 / 2)) :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun _ => 0
    let ct_x := encrypt (castPoly (q := dyadicParams.q 2) dyadicKey) (dyadicMask 2)
      (encode (m := 2) (by decide) (dyadicParams.Δ 2) (fun i => (x i : ℂ))) dyadicErr
    ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
        (castPoly (q := dyadicParams.q 0) dyadicKey)
        (ckksSoftmax dyadicParams dyadicRlk 0 0 0 rotKeys 0 ct_x) j - (softmax x j : ℂ)‖ ≤
      ckksSoftmaxErr dyadicParams 0 0 0 0 0 6 / dyadicParams.Δ 0 + 1 / 2 := by
  intro x ct_x
  have hnowrap : dyadicParams.Δ 0 * (Real.exp 0 * ∏ i : Fin 0, (1 + (0 : ℝ) ^ (2 ^ i.val))) +
      ckksSoftmaxErr dyadicParams 0 0 0 0 0 6 < (dyadicParams.q 0 : ℝ) / 2 := by
    simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, dropLevelsErr, ckksExpErr, repeatSquareErr,
      expBaseErr, linCombErr, mulRescaleErr, rescaleNoise, Fin.sum_univ_one, Fin.prod_univ_zero,
      Real.exp_zero, dyadicParams]
    norm_num
  have hdec := decrypt_ckksSoftmax_error_le (r_exp := 0) (r_inv := 0) (ℓ := 0)
    dyadicParams dyadicRlk_valid rotKeys (fun _ _ => 0)
    (fun h => absurd rfl h) (fun h => absurd rfl h) 0 ct_x _ x (B := 0) (M_y := 0) (E_in := 6)
    (fun i => by norm_num [x]) (fun i => by norm_num [x]) (fun h => absurd rfl h)
    (phase_encrypt _ _ _ _)
    (dyadicEncode_err_le 2 (fun i => (x i : ℂ)) dyadicErr abs_dyadicErr_le) hnowrap j
  refine le_trans hdec ?_
  have hSa : ∑ i : Fin (2 ^ 2 / 2), expApprox 0 (x i - 0) = 2 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, expApprox, x]
    norm_num
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [hSa]
  norm_num [expApprox, x]

private structure Pow2ErrCfg (m : ℕ) where
  P : LeveledParams m
  a : ℕ
  s : ℕ
  maxℓ : ℕ
  rn : ℝ
  Emax : ℝ
  hq : ∀ ℓ, P.q ℓ = 2 ^ (a + s * ℓ)
  hΔ : ∀ ℓ, P.Δ ℓ = 2 ^ s
  hrn_eq : rescaleNoise P = rn
  hrn0 : 0 ≤ rn
  hks : ∀ ℓ' ≤ maxℓ,
    ((2 ^ m : ℕ) : ℝ) * (P.ksLen (ℓ' + 1) : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ P.b - 1 : ℕ) : ℝ) * (P.kskBound : ℝ) ≤ (2 : ℝ) ^ s
  hEmax_half : 1 / 2 ≤ Emax
  hEmax : 200 * Emax ≤ (2 : ℝ) ^ s
  hcap_b : (5 + 1 / 100) * (Emax + 1 / 2) + (3 * rn + 4) ≤ (2 : ℝ) ^ s / 40
  hrn_cap : rn + 2 ≤ (2 : ℝ) ^ s / 640
  hs30 : 30 ≤ s

private theorem pow2_q_div {m : ℕ} (cfg : Pow2ErrCfg m) (ℓ : ℕ) :
    (cfg.P.q ℓ : ℝ) / (cfg.P.q (ℓ + 1) : ℝ) = 1 / (2 : ℝ) ^ cfg.s := by
  have hpow : (2 : ℝ) ^ (cfg.a + cfg.s * (ℓ + 1)) =
      (2 : ℝ) ^ (cfg.a + cfg.s * ℓ) * (2 : ℝ) ^ cfg.s := by
    rw [← pow_add]
    congr 1
    ring
  rw [cfg.hq ℓ, cfg.hq (ℓ + 1)]
  push_cast
  rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]

private theorem pow2_dropErr_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ : ℕ} {M E : ℝ}
    (hM : 0 ≤ M) (hE0 : 0 ≤ E) (hE : E ≤ (2 : ℝ) ^ cfg.s) :
    0 ≤ dropErr cfg.P ℓ M E ∧ dropErr cfg.P ℓ M E ≤ E + M / 2 + (cfg.rn + 1) := by
  unfold dropErr
  rw [pow2_q_div cfg, cfg.hΔ, cfg.hrn_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ cfg.s := by positivity
  have hfrac : E / (2 : ℝ) ^ cfg.s ≤ 1 := (div_le_one hpos).mpr hE
  have hrn0 := cfg.hrn0
  have hcalc : 1 / (2 : ℝ) ^ cfg.s * (((2 : ℝ) ^ cfg.s + 1 / 2) * E +
        (2 : ℝ) ^ cfg.s * M / 2) + cfg.rn =
      E + M / 2 + E / (2 * (2 : ℝ) ^ cfg.s) + cfg.rn := by
    field_simp
    ring
  have hfrac2 : E / (2 * (2 : ℝ) ^ cfg.s) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  refine ⟨by positivity, ?_⟩
  rw [hcalc]
  linarith

private theorem pow2_dropLevelsErr_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ : ℕ} (k : ℕ) {M E : ℝ}
    (hM : 0 ≤ M) (hE0 : 0 ≤ E) (hE : E + (k : ℝ) * (M / 2 + (cfg.rn + 1)) ≤ (2 : ℝ) ^ cfg.s) :
    0 ≤ dropLevelsErr cfg.P M k ℓ E ∧
      dropLevelsErr cfg.P M k ℓ E ≤ E + (k : ℝ) * (M / 2 + (cfg.rn + 1)) := by
  induction k generalizing ℓ E with
  | zero =>
    simp only [dropLevelsErr, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hE0, le_rfl⟩
  | succ k ih =>
    have hrn0 := cfg.hrn0
    have hd := pow2_dropErr_le cfg (ℓ := ℓ + k) hM hE0 (by
      have : 0 ≤ ((k + 1 : ℕ) : ℝ) * (M / 2 + (cfg.rn + 1)) := by positivity
      linarith)
    have hrest := ih (ℓ := ℓ) hd.1 (by
      push_cast at hE
      linarith)
    refine ⟨hrest.1, hrest.2.trans ?_⟩
    push_cast
    linarith

private theorem pow2_mulRescaleErr_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ : ℕ} (hℓ : ℓ ≤ cfg.maxℓ)
    {M₁ M₂ E₁ E₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hE₁0 : 0 ≤ E₁) (hE₂0 : 0 ≤ E₂) :
    0 ≤ mulRescaleErr cfg.P ℓ M₁ M₂ E₁ E₂ ∧
      mulRescaleErr cfg.P ℓ M₁ M₂ E₁ E₂ ≤
        M₁ * E₂ + M₂ * E₁ + E₁ * E₂ / (2 : ℝ) ^ cfg.s + (cfg.rn + 1) := by
  unfold mulRescaleErr
  dsimp only
  rw [pow2_q_div cfg, cfg.hΔ, cfg.hrn_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ cfg.s := by positivity
  have hks : 1 / (2 : ℝ) ^ cfg.s *
      (((2 ^ m : ℕ) : ℝ) * (cfg.P.ksLen (ℓ + 1) : ℝ) * ((2 ^ m : ℕ) : ℝ) *
        ((2 ^ cfg.P.b - 1 : ℕ) : ℝ) * (cfg.P.kskBound : ℝ)) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hpos]
    exact cfg.hks ℓ hℓ
  have hrn0 := cfg.hrn0
  have hcalc : 1 / (2 : ℝ) ^ cfg.s *
      ((2 : ℝ) ^ cfg.s * M₁ * E₂ + (2 : ℝ) ^ cfg.s * M₂ * E₁ + E₁ * E₂ +
        ((2 ^ m : ℕ) : ℝ) * (cfg.P.ksLen (ℓ + 1) : ℝ) * ((2 ^ m : ℕ) : ℝ) *
          ((2 ^ cfg.P.b - 1 : ℕ) : ℝ) * (cfg.P.kskBound : ℝ)) + cfg.rn =
      M₁ * E₂ + M₂ * E₁ + E₁ * E₂ / (2 : ℝ) ^ cfg.s +
        1 / (2 : ℝ) ^ cfg.s * (((2 ^ m : ℕ) : ℝ) * (cfg.P.ksLen (ℓ + 1) : ℝ) *
          ((2 ^ m : ℕ) : ℝ) * ((2 ^ cfg.P.b - 1 : ℕ) : ℝ) * (cfg.P.kskBound : ℝ)) + cfg.rn := by
    field_simp
  refine ⟨?_, by
    rw [hcalc]
    linarith⟩
  have : (0 : ℝ) ≤ ((2 ^ cfg.P.b - 1 : ℕ) : ℝ) := by positivity
  positivity

private theorem pow2_linCombErr_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ N : ℕ} (c : Fin N → ℝ) {M E : ℝ}
    (hM : 0 ≤ M) (hE0 : 0 ≤ E) :
    0 ≤ linCombErr cfg.P ℓ c M E ∧
      linCombErr cfg.P ℓ c M E ≤
        (∑ i, |c i|) * E + (N : ℝ) * (E / (2 : ℝ) ^ (cfg.s + 1) + M / 2) + cfg.rn := by
  unfold linCombErr
  rw [pow2_q_div cfg, cfg.hΔ, cfg.hrn_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ cfg.s := by positivity
  have hrn0 := cfg.hrn0
  refine ⟨add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)) hrn0,
    ?_⟩
  have hsum : ∑ i : Fin N, (((2 : ℝ) ^ cfg.s * |c i| + 1 / 2) * E +
        (2 : ℝ) ^ cfg.s * M / 2) =
      (2 : ℝ) ^ cfg.s * (∑ i : Fin N, |c i|) * E +
        (N : ℝ) * (E / 2 + (2 : ℝ) ^ cfg.s * M / 2) := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]
  have hcalc : 1 / (2 : ℝ) ^ cfg.s *
      ((2 : ℝ) ^ cfg.s * (∑ i, |c i|) * E + (N : ℝ) * (E / 2 + (2 : ℝ) ^ cfg.s * M / 2)) +
      cfg.rn = (∑ i, |c i|) * E + (N : ℝ) * (E / (2 : ℝ) ^ (cfg.s + 1) + M / 2) + cfg.rn := by
    rw [pow_succ]
    field_simp
  rw [hcalc]

private theorem pow2_cheb_step_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ : ℕ} (hℓ : ℓ + 2 ≤ cfg.maxℓ)
    (c : Fin (2 ^ (1 + 1)) → ℝ) {sq sr E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ cfg.Emax)
    (hsq : ∑ i : Fin 2, |chebQuot 2 (fun j => c (Fin.cast (by decide) j)) i| = sq)
    (hsr : ∑ i : Fin 2, |chebRem 2 (fun j => c (Fin.cast (by decide) j)) i| = sr)
    (hsq0 : 0 ≤ sq) (hsq1 : sq ≤ 1 / 4) (hsr0 : 0 ≤ sr) (hsr1 : sr ≤ 5 / 4) :
    0 ≤ ckksChebBSGSErr cfg.P 1 1 ℓ E c ∧
      ckksChebBSGSErr cfg.P 1 1 ℓ E c ≤
        (5 + 1 / 100) * (2 * sq + sr + 1 / 100) * (E + 1 / 2) +
          ((2 * sq + sr + 1 / 100) * (3 * cfg.rn + 4) +
            (sq + 1 / 128) * (cfg.rn + 3 / 2) + 4 * cfg.rn + 4 + sr / 2) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ cfg.s := by positivity
  have h2s : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ cfg.s := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) cfg.hs30
  have hrn0 := cfg.hrn0
  have hcap_b := cfg.hcap_b
  have hrn_cap := cfg.hrn_cap
  set e0 := max (1 / 2) E
  have hE0' : e0 ≤ cfg.Emax := max_le cfg.hEmax_half hE
  have hE00 : 0 ≤ e0 := le_trans (by norm_num) (le_max_left _ _)
  have hdb := pow2_dropErr_le cfg (ℓ := ℓ + 2) zero_le_one hE00 (by linarith [cfg.hEmax])
  have hmb := pow2_mulRescaleErr_le cfg (ℓ := ℓ + 2) hℓ zero_le_one zero_le_one hE00 hE00
  have hsqd : e0 * e0 / (2 : ℝ) ^ cfg.s ≤ e0 / 200 := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hE0' hE00, mul_le_mul_of_nonneg_left cfg.hEmax hE00]
  set eb := babyTableErr cfg.P E 1 (ℓ + 2)
  have hEb0 : 0 ≤ eb := by
    have : 0 ≤ max (1 / 2) (dropErr cfg.P (ℓ + 2) 1 e0) :=
      le_trans (by norm_num) (le_max_left _ _)
    exact add_nonneg this (mul_nonneg (by norm_num) hmb.1)
  have hEb : eb ≤ (5 + 1 / 100) * (E + 1 / 2) + (3 * cfg.rn + 4) := by
    have hdm : max (1 / 2) (dropErr cfg.P (ℓ + 2) 1 e0) ≤ e0 + (cfg.rn + 3 / 2) :=
      max_le (by linarith) (by linarith [hdb.2])
    have hmax : e0 ≤ E + 1 / 2 := max_le (by linarith) (by linarith)
    change max (1 / 2) (dropErr cfg.P (ℓ + 2) 1 e0) +
      2 * mulRescaleErr cfg.P (ℓ + 2) 1 1 e0 e0 ≤ _
    linarith [hmb.2, hsqd, hdm]
  have hEb_cap : eb ≤ (2 : ℝ) ^ cfg.s / 40 := by linarith
  have hEg := pow2_dropErr_le cfg (ℓ := ℓ + 1) zero_le_one hEb0 (by linarith)
  have hEq := pow2_linCombErr_le cfg (ℓ := ℓ + 1)
    (chebQuot 2 (fun j => c (Fin.cast (by decide) j))) zero_le_one hEb0
  have hEr := pow2_linCombErr_le cfg (ℓ := ℓ + 1)
    (chebRem 2 (fun j => c (Fin.cast (by decide) j))) zero_le_one hEb0
  rw [hsq] at hEq
  rw [hsr] at hEr
  have h2eb : 2 * (eb / (2 : ℝ) ^ (cfg.s + 1)) = eb / (2 : ℝ) ^ cfg.s := by
    rw [pow_succ]
    field_simp
  have hdiv_eb : 2 * (eb / (2 : ℝ) ^ cfg.s) ≤ (1 / 100 - 1 / 128) * eb := by
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith
  have hEb_d : eb / (2 : ℝ) ^ cfg.s ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hEq_cap : linCombErr cfg.P (ℓ + 1) (chebQuot 2 (fun j => c (Fin.cast (by decide) j))) 1 eb ≤
      (2 : ℝ) ^ cfg.s / 128 := by nlinarith [hEq.2, h2eb, mul_le_mul_of_nonneg_right hsq1 hEb0]
  have hEr_cap : linCombErr cfg.P (ℓ + 1) (chebRem 2 (fun j => c (Fin.cast (by decide) j))) 1 eb ≤
      (2 : ℝ) ^ cfg.s := by nlinarith [hEr.2, h2eb, mul_le_mul_of_nonneg_right hsr1 hEb0]
  have hmu := pow2_mulRescaleErr_le cfg (ℓ := ℓ) (by omega) zero_le_one (hsq ▸ hsq0) hEg.1 hEq.1
  have hdp := pow2_dropErr_le cfg (ℓ := ℓ) (hsr ▸ hsr0) hEr.1 hEr_cap
  have hmul : dropErr cfg.P (ℓ + 1) 1 eb *
      linCombErr cfg.P (ℓ + 1) (chebQuot 2 (fun j => c (Fin.cast (by decide) j))) 1 eb /
        (2 : ℝ) ^ cfg.s ≤ dropErr cfg.P (ℓ + 1) 1 eb / 128 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 128)]
    nlinarith [hEq_cap, hEg.1]
  simp only [ckksChebBSGSErr, bsgsRecErr, giantHeadErr, Nat.reducePow, Nat.add_zero]
  simp only [Fin.cast_eq_self, Nat.cast_ofNat] at hsq hsr hEq hEr hmu hdp hmul ⊢
  rw [show ℓ + 1 + 1 = ℓ + 2 from rfl, hsq, hsr]
  rw [hsq] at hmu
  rw [hsr] at hdp
  refine ⟨add_nonneg hmu.1 hdp.1, ?_⟩
  linarith [hmu.2, hdp.2, hEq.2, hEr.2, hEg.2, h2eb, hdiv_eb, hmul,
    mul_le_mul_of_nonneg_left hEg.2 hsq0,
    mul_le_mul_of_nonneg_left hEb (by linarith : 0 ≤ 2 * sq + sr + 1 / 100)]

private theorem pow2_sign_step_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ : ℕ} (hℓ : ℓ + 2 ≤ cfg.maxℓ)
    {E c0 : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ cfg.Emax)
    (hc0 : (885 / 100) * (1 / 2) + (176 / 100) * (3 * cfg.rn + 4) +
      (33 / 128) * (cfg.rn + 3 / 2) + 4 * cfg.rn + 4 + 5 / 8 ≤ c0) :
    0 ≤ ckksChebBSGSErr cfg.P 1 1 ℓ E signStepCoeffs ∧
      ckksChebBSGSErr cfg.P 1 1 ℓ E signStepCoeffs ≤ (885 / 100) * E + c0 := by
  have h := pow2_cheb_step_le cfg hℓ signStepCoeffs (sq := 1 / 4) (sr := 5 / 4) hE0 hE
    (by
      simp only [chebQuot, signStepCoeffs, Fin.sum_univ_two]
      norm_num)
    (by
      simp only [chebRem, signStepCoeffs, Fin.sum_univ_two]
      norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.trans (by linarith)⟩

private theorem pow2_comp_step_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ : ℕ} (hℓ : ℓ + 2 ≤ cfg.maxℓ)
    {E c0 : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ cfg.Emax)
    (hc0 : (695 / 100) * (1 / 2) + (1385 / 1000) * (3 * cfg.rn + 4) +
      (17 / 128) * (cfg.rn + 3 / 2) + 4 * cfg.rn + 4 + 9 / 16 ≤ c0) :
    0 ≤ ckksChebBSGSErr cfg.P 1 1 ℓ E compStepCoeffs ∧
      ckksChebBSGSErr cfg.P 1 1 ℓ E compStepCoeffs ≤ (695 / 100) * E + c0 := by
  have h := pow2_cheb_step_le cfg hℓ compStepCoeffs (sq := 1 / 8) (sr := 9 / 8) hE0 hE
    (by
      simp only [chebQuot, compStepCoeffs, Fin.sum_univ_two]
      norm_num)
    (by
      simp only [chebRem, compStepCoeffs, Fin.sum_univ_two]
      norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.trans (by linarith)⟩

private theorem pow2_reluErr_one_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ : ℕ} (hℓ : ℓ + 6 ≤ cfg.maxℓ)
    {E cS0 cC0 c0 : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ cfg.Emax)
    (hS0 : (885 / 100) * (1 / 2) + (176 / 100) * (3 * cfg.rn + 4) +
      (33 / 128) * (cfg.rn + 3 / 2) + 4 * cfg.rn + 4 + 5 / 8 ≤ cS0)
    (hC0 : (695 / 100) * (1 / 2) + (1385 / 1000) * (3 * cfg.rn + 4) +
      (17 / 128) * (cfg.rn + 3 / 2) + 4 * cfg.rn + 4 + 9 / 16 ≤ cC0)
    (hS_cap : (885 / 100) * E + cS0 ≤ cfg.Emax)
    (hC_cap : (695 / 100) * ((885 / 100) * E + cS0) + cC0 ≤ (2 : ℝ) ^ cfg.s / 32)
    (hc0 : (1 + 1 / 32) * (6 * (cfg.rn + 3 / 2)) + (695 / 100) * cS0 + cC0 + (cfg.rn + 1) ≤ c0) :
    0 ≤ ckksReluErr cfg.P 1 ℓ E ∧ ckksReluErr cfg.P 1 ℓ E ≤ 63 * E + c0 := by
  have hs := pow2_sign_step_le cfg (ℓ := ℓ + 4) (by omega) hE0 hE hS0
  have hc := pow2_comp_step_le cfg (ℓ := ℓ + 1) (by omega) hs.1 (by linarith [hs.2]) hC0
  have hdl := pow2_dropLevelsErr_le cfg (ℓ := ℓ + 1) 6 zero_le_one hE0 (by
    have h2s : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ cfg.s := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) cfg.hs30
    linarith [cfg.hEmax, cfg.hrn_cap])
  have hm := pow2_mulRescaleErr_le cfg (ℓ := ℓ) (by omega) zero_le_one zero_le_one hdl.1 hc.1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ cfg.s := by positivity
  have hprod : dropLevelsErr cfg.P 1 6 (ℓ + 1) E *
      ckksChebBSGSErr cfg.P 1 1 (ℓ + 1)
        (ckksChebBSGSErr cfg.P 1 1 (ℓ + 4) E signStepCoeffs) compStepCoeffs /
        (2 : ℝ) ^ cfg.s ≤ dropLevelsErr cfg.P 1 6 (ℓ + 1) E / 32 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 32)]
    nlinarith [hc.2, hs.2, hC_cap, hdl.1]
  simp only [ckksReluErr, ckksCompareErr, ckksIterSignErr, Nat.reduceAdd, Nat.reduceMul]
  refine ⟨hm.1, ?_⟩
  linarith [hm.2, hc.2, hs.2, hdl.2, hprod]

private theorem pow2_csErr_one_le {m : ℕ} (cfg : Pow2ErrCfg m) {ℓ : ℕ} (hℓ : ℓ + 6 ≤ cfg.maxℓ)
    {E cS0 cC0 cR0 c0 : ℝ} (hE0 : 0 ≤ E) (h2E : E + E ≤ cfg.Emax)
    (hS0 : (885 / 100) * (1 / 2) + (176 / 100) * (3 * cfg.rn + 4) +
      (33 / 128) * (cfg.rn + 3 / 2) + 4 * cfg.rn + 4 + 5 / 8 ≤ cS0)
    (hC0 : (695 / 100) * (1 / 2) + (1385 / 1000) * (3 * cfg.rn + 4) +
      (17 / 128) * (cfg.rn + 3 / 2) + 4 * cfg.rn + 4 + 9 / 16 ≤ cC0)
    (hS_cap : (885 / 100) * (E + E) + cS0 ≤ cfg.Emax)
    (hC_cap : (695 / 100) * ((885 / 100) * (E + E) + cS0) + cC0 ≤ (2 : ℝ) ^ cfg.s / 32)
    (hR0 : (1 + 1 / 32) * (6 * (cfg.rn + 3 / 2)) + (695 / 100) * cS0 + cC0 + (cfg.rn + 1) ≤ cR0)
    (hc0 : 7 * (cfg.rn + 3 / 2) + cR0 ≤ c0) :
    0 ≤ ckksCompareSwapErr cfg.P 1 ℓ E E ∧ ckksCompareSwapErr cfg.P 1 ℓ E E ≤ 127 * E + c0 := by
  have hr := pow2_reluErr_one_le cfg hℓ (by linarith : 0 ≤ E + E) h2E hS0 hC0 hS_cap hC_cap hR0
  have hdl := pow2_dropLevelsErr_le cfg (ℓ := ℓ) 7 zero_le_one hE0 (by
    have h2s : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ cfg.s := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) cfg.hs30
    linarith [cfg.hEmax, cfg.hrn_cap])
  simp only [ckksCompareSwapErr, Nat.reduceAdd, Nat.reduceMul, max_self]
  refine ⟨by linarith [hdl.1, hr.1], ?_⟩
  linarith [hdl.2, hr.2]

private theorem pow2_nowrap {m : ℕ} (cfg : Pow2ErrCfg m) {m_val E : ℝ}
    (hE : (2 : ℝ) ^ cfg.s * m_val + E < (2 : ℝ) ^ cfg.a / 2) :
    cfg.P.Δ 0 * m_val + E < (cfg.P.q 0 : ℝ) / 2 := by
  rw [cfg.hΔ 0, cfg.hq 0]
  push_cast
  simpa only [mul_zero, add_zero] using hE

private noncomputable def dyadicCfg : Pow2ErrCfg 2 where
  P := dyadicParams
  a := 40
  s := 30
  maxℓ := 28
  rn := 10
  Emax := 4500000
  hq _ := rfl
  hΔ _ := rfl
  hrn_eq := by
    simp only [rescaleNoise, rescaleNoiseOfBound, dyadicParams]
    norm_num
  hrn0 := by norm_num
  hks ℓ' hℓ' := by
    simp only [dyadicParams]
    have h1 : 4 + 3 * (ℓ' + 1) ≤ 91 := by omega
    have h2 : ((4 + 3 * (ℓ' + 1) : ℕ) : ℝ) ≤ 91 := by exact_mod_cast h1
    push_cast at h2
    norm_num
    linarith
  hEmax_half := by norm_num
  hEmax := by norm_num
  hcap_b := by norm_num
  hrn_cap := by norm_num
  hs30 := by decide

private theorem dyadic_sign_step_le {ℓ : ℕ} (hℓ : ℓ ≤ 25) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : E ≤ 2 ^ 19) :
    0 ≤ ckksChebBSGSErr dyadicParams 1 1 ℓ E signStepCoeffs ∧
      ckksChebBSGSErr dyadicParams 1 1 ℓ E signStepCoeffs ≤ (885 / 100) * E + 120 :=
  pow2_sign_step_le dyadicCfg (by
    change ℓ + 2 ≤ 28
    omega) hE0 (by
    norm_num [dyadicCfg]
    linarith) (by norm_num [dyadicCfg])

private theorem dyadic_reluErr_one_le {ℓ : ℕ} (hℓ : ℓ ≤ 21) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : E ≤ 488000) :
    0 ≤ ckksReluErr dyadicParams 1 ℓ E ∧ ckksReluErr dyadicParams 1 ℓ E ≤ 63 * E + 1060 :=
  pow2_reluErr_one_le dyadicCfg (cS0 := 120) (cC0 := 110) (by
    change ℓ + 6 ≤ 28
    omega) hE0 (by
    norm_num [dyadicCfg]
    linarith) (by norm_num [dyadicCfg]) (by norm_num [dyadicCfg]) (by
    norm_num [dyadicCfg]
    linarith) (by
    norm_num [dyadicCfg]
    linarith) (by norm_num [dyadicCfg])

private theorem dyadic_csErr_one_le {ℓ : ℕ} (hℓ : ℓ ≤ 21) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : E ≤ 244000) :
    0 ≤ ckksCompareSwapErr dyadicParams 1 ℓ E E ∧
      ckksCompareSwapErr dyadicParams 1 ℓ E E ≤ 127 * E + 1150 :=
  pow2_csErr_one_le dyadicCfg (cS0 := 120) (cC0 := 110) (cR0 := 1060) (by
    change ℓ + 6 ≤ 28
    omega) hE0 (by
    norm_num [dyadicCfg]
    linarith) (by norm_num [dyadicCfg]) (by norm_num [dyadicCfg]) (by
    norm_num [dyadicCfg]
    linarith) (by
    norm_num [dyadicCfg]
    linarith) (by norm_num [dyadicCfg]) (by norm_num [dyadicCfg])

private theorem dyadic_dropLevelsErr_le {ℓ : ℕ} (s : ℕ) {M E : ℝ} (hM : 0 ≤ M) (hE0 : 0 ≤ E)
    (hE : E + (s : ℝ) * (M / 2 + 11) ≤ 2 ^ 25) :
    0 ≤ dropLevelsErr dyadicParams M s ℓ E ∧
      dropLevelsErr dyadicParams M s ℓ E ≤ E + (s : ℝ) * (M / 2 + 11) := by
  have h := pow2_dropLevelsErr_le dyadicCfg (ℓ := ℓ) s hM hE0 (by
    change E + (s : ℝ) * (M / 2 + (10 + 1)) ≤ (2 : ℝ) ^ 30
    linarith)
  change 0 ≤ dropLevelsErr dyadicParams M s ℓ E ∧
    dropLevelsErr dyadicParams M s ℓ E ≤ E + (s : ℝ) * (M / 2 + (10 + 1)) at h
  rw [show (10 : ℝ) + 1 = 11 by norm_num] at h
  exact h

private theorem dyadic_mulRescaleErr_le {ℓ : ℕ} (hℓ : ℓ ≤ 28) {M₁ M₂ E₁ E₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hE₁0 : 0 ≤ E₁) (hE₂0 : 0 ≤ E₂) :
    0 ≤ mulRescaleErr dyadicParams ℓ M₁ M₂ E₁ E₂ ∧
      mulRescaleErr dyadicParams ℓ M₁ M₂ E₁ E₂ ≤ M₁ * E₂ + M₂ * E₁ + E₁ * E₂ / 2 ^ 30 + 11 := by
  have h := pow2_mulRescaleErr_le dyadicCfg hℓ hM₁ hM₂ hE₁0 hE₂0
  change 0 ≤ mulRescaleErr dyadicParams ℓ M₁ M₂ E₁ E₂ ∧
    mulRescaleErr dyadicParams ℓ M₁ M₂ E₁ E₂ ≤ M₁ * E₂ + M₂ * E₁ + E₁ * E₂ / 2 ^ 30 + (10 + 1) at h
  rw [show (10 : ℝ) + 1 = 11 by norm_num] at h
  exact h

private theorem dyadic_ct_phase (ℓ : ℕ) (x : Fin (2 ^ 2 / 2) → ℝ) :
    (encrypt (castPoly (q := dyadicParams.q ℓ) dyadicKey) (dyadicMask ℓ)
      (encode (m := 2) (by decide) (dyadicParams.Δ ℓ) (fun j => (x j : ℂ)))
      dyadicErr).phase (castPoly (q := dyadicParams.q ℓ) dyadicKey) =
    castPoly (q := dyadicParams.q ℓ)
      (encode (m := 2) (by decide) (dyadicParams.Δ ℓ) (fun j => (x j : ℂ)) + dyadicErr) :=
  phase_encrypt _ _ _ _

private theorem dyadic_nowrap {E : ℝ} (hE : E < 2 ^ 26) :
    dyadicParams.Δ 0 * (1 / 2) + E < (dyadicParams.q 0 : ℝ) / 2 :=
  pow2_nowrap dyadicCfg (by
    norm_num [dyadicCfg]
    linarith)

private theorem dyadic_nowrap_one {E : ℝ} (hE : E < 2 ^ 26) :
    dyadicParams.Δ 0 + E < (dyadicParams.q 0 : ℝ) / 2 := by
  have h := pow2_nowrap dyadicCfg (m_val := 1) (E := E) (by
    norm_num [dyadicCfg]
    linarith)
  change dyadicParams.Δ 0 * 1 + E < (dyadicParams.q 0 : ℝ) / 2 at h
  linarith

private noncomputable def dyadicSlots (u w : ℝ) : Fin (2 ^ 2 / 2) → ℝ :=
  fun j => if j.val = 0 then u else w

-- Non-degenerate `ckksAbs` (`k = 2`, `x = (-3 / 4, 1 / 2)`) and `ckksCompareSwap` (`k = 1`,
-- `a = (1 / 4, -1 / 4)`, `b = (-1 / 4, 1 / 4)`) with `k₁ = 1`, `δ = 4 / 11`.
private example :
    let dec (ct : Ciphertext (2 ^ 2) (dyadicParams.q 0)) :=
      decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
        (castPoly (q := dyadicParams.q 0) dyadicKey) ct
    let mkCt (ℓ : ℕ) (x : Fin (2 ^ 2 / 2) → ℝ) :=
      encrypt (castPoly (q := dyadicParams.q ℓ) dyadicKey) (dyadicMask ℓ)
        (encode (m := 2) (by decide) (dyadicParams.Δ ℓ) (fun j => (x j : ℂ))) dyadicErr
    let yAbs := dec (ckksAbs dyadicParams dyadicRlk 2 0 (mkCt 7 (dyadicSlots (-(3 / 4)) (1 / 2))))
    let cs := ckksCompareSwap dyadicParams dyadicRlk 1 0
      (mkCt 7 (dyadicSlots (1 / 4) (-(1 / 4)))) (mkCt 7 (dyadicSlots (-(1 / 4)) (1 / 4)))
    ‖yAbs ⟨0, by decide⟩ - ((3 / 4 : ℝ) : ℂ)‖ < 2 / 5 ∧
      ‖yAbs ⟨1, by decide⟩ - ((1 / 2 : ℝ) : ℂ)‖ < 2 / 5 ∧
      ‖dec cs.1 ⟨0, by decide⟩ - ((-(1 / 4) : ℝ) : ℂ)‖ < 1 / 5 ∧
      ‖dec cs.2 ⟨0, by decide⟩ - ((1 / 4 : ℝ) : ℂ)‖ < 1 / 5 ∧
      ‖dec cs.1 ⟨1, by decide⟩ - ((-(1 / 4) : ℝ) : ℂ)‖ < 1 / 5 ∧
      ‖dec cs.2 ⟨1, by decide⟩ - ((1 / 4 : ℝ) : ℂ)‖ < 1 / 5 := by
  intro dec mkCt yAbs cs
  have heAbs : ckksAbsErr dyadicParams 2 0 6 < 2 ^ 12 := by
    have hs1 := dyadic_sign_step_le (ℓ := 4) (by decide) (by norm_num : (0 : ℝ) ≤ 6) (by norm_num)
    have hs2 := dyadic_sign_step_le (ℓ := 1) (by decide) hs1.1 (by linarith)
    have hdl := dyadic_dropLevelsErr_le (ℓ := 1) 6 zero_le_one (by norm_num : (0 : ℝ) ≤ 6)
      (by norm_num)
    have hm := dyadic_mulRescaleErr_le (ℓ := 0) (by decide) zero_le_one zero_le_one hdl.1 hs2.1
    have hprod : dropLevelsErr dyadicParams 1 6 1 6 *
        ckksChebBSGSErr dyadicParams 1 1 1
          (ckksChebBSGSErr dyadicParams 1 1 4 6 signStepCoeffs) signStepCoeffs ≤
        dropLevelsErr dyadicParams 1 6 1 6 * 2 ^ 12 :=
      mul_le_mul_of_nonneg_left (by linarith [hs2.2, hs1.2]) hdl.1
    simp only [ckksAbsErr, ckksIterSignErr, Nat.reduceAdd, Nat.reduceMul]
    norm_num at hdl ⊢
    linarith [hm.2, hs2.2, hs1.2, hdl.2]
  have heCS := dyadic_csErr_one_le (ℓ := 0) (by decide) (by norm_num : (0 : ℝ) ≤ 6) (by norm_num)
  have hAbs := decrypt_ckksAbs_error_le dyadicParams dyadicKey dyadicRlk 1 1 0 dyadicRlk_valid
    (mkCt 7 (dyadicSlots (-(3 / 4)) (1 / 2))) _ (dyadicSlots (-(3 / 4)) (1 / 2))
    (dyadic_ct_phase 7 _) (fun j => by fin_cases j <;> norm_num [dyadicSlots])
    (dyadicEncode_err_le 7 _ dyadicErr abs_dyadicErr_le)
    (dyadic_nowrap_one (by linarith)) (δ := 4 / 11) (by norm_num)
  have hCS := decrypt_ckksCompareSwap_error_le dyadicParams dyadicKey dyadicRlk 1 0 0
    dyadicRlk_valid (mkCt 7 (dyadicSlots (1 / 4) (-(1 / 4))))
    (mkCt 7 (dyadicSlots (-(1 / 4)) (1 / 4))) _ _ (dyadicSlots (1 / 4) (-(1 / 4)))
    (dyadicSlots (-(1 / 4)) (1 / 4)) (dyadic_ct_phase 7 _) (dyadic_ct_phase 7 _)
    (fun j => by fin_cases j <;> norm_num [dyadicSlots])
    (fun j => by fin_cases j <;> norm_num [dyadicSlots])
    (fun j => by fin_cases j <;> norm_num [dyadicSlots])
    (dyadicEncode_err_le 7 _ dyadicErr abs_dyadicErr_le)
    (dyadicEncode_err_le 7 _ dyadicErr abs_dyadicErr_le)
    (dyadic_nowrap_one (by linarith)) (by norm_num) (δ := 4 / 11)
  have ha0 := hAbs ⟨0, by decide⟩
  have ha1 := hAbs ⟨1, by decide⟩
  have hc0 := hCS ⟨0, by decide⟩
  have hc1 := hCS ⟨1, by decide⟩
  have hΔ : dyadicParams.Δ 0 = 2 ^ 30 := rfl
  rw [show |dyadicSlots (-(3 / 4)) (1 / 2) ⟨0, by decide⟩| = 3 / 4 by norm_num [dyadicSlots],
    hΔ] at ha0
  rw [show |dyadicSlots (-(3 / 4)) (1 / 2) ⟨1, by decide⟩| = 1 / 2 by norm_num [dyadicSlots],
    hΔ] at ha1
  rw [show min (dyadicSlots (1 / 4) (-(1 / 4)) ⟨0, by decide⟩)
      (dyadicSlots (-(1 / 4)) (1 / 4) ⟨0, by decide⟩) = -(1 / 4) by norm_num [dyadicSlots],
    show max (dyadicSlots (1 / 4) (-(1 / 4)) ⟨0, by decide⟩)
      (dyadicSlots (-(1 / 4)) (1 / 4) ⟨0, by decide⟩) = 1 / 4 by norm_num [dyadicSlots], hΔ] at hc0
  rw [show min (dyadicSlots (1 / 4) (-(1 / 4)) ⟨1, by decide⟩)
      (dyadicSlots (-(1 / 4)) (1 / 4) ⟨1, by decide⟩) = -(1 / 4) by norm_num [dyadicSlots],
    show max (dyadicSlots (1 / 4) (-(1 / 4)) ⟨1, by decide⟩)
      (dyadicSlots (-(1 / 4)) (1 / 4) ⟨1, by decide⟩) = 1 / 4 by norm_num [dyadicSlots], hΔ] at hc1
  have hbd2 : ckksAbsErr dyadicParams 2 0 6 / (2 ^ 30 : ℝ) +
      max (4 / 11 : ℝ) (2 / 3 * (3 / 4) ^ 2 ^ 1) < 2 / 5 := by
    norm_num
    linarith
  have hbd1 : ckksCompareSwapErr dyadicParams 1 0 6 6 / (2 ^ 30 : ℝ) +
      (1 / 2) * max (4 / 11 : ℝ) (2 / 3 * (3 / 4) ^ 2 ^ (0 + 1)) < 1 / 5 := by
    norm_num
    linarith
  exact ⟨ha0.trans_lt hbd2, ha1.trans_lt hbd2, hc0.1.trans_lt hbd1, hc0.2.trans_lt hbd1,
    hc1.1.trans_lt hbd1, hc1.2.trans_lt hbd1⟩

-- Non-degenerate `ckksTournamentMax` (`r = 2`, `k = 1`, `k₁ = 1`, `δ = 4 / 11`) on 4 unsorted
-- inputs in `[-1 / 2, 1 / 2]`, with decryption error `< 2 / 5` per slot.
private example :
    let dec (ct : Ciphertext (2 ^ 2) (dyadicParams.q 0)) :=
      decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
        (castPoly (q := dyadicParams.q 0) dyadicKey) ct
    let mkCt (ℓ : ℕ) (x : Fin (2 ^ 2 / 2) → ℝ) :=
      encrypt (castPoly (q := dyadicParams.q ℓ) dyadicKey) (dyadicMask ℓ)
        (encode (m := 2) (by decide) (dyadicParams.Δ ℓ) (fun j => (x j : ℂ))) dyadicErr
    let xs4 : Fin (BitonicSort.arity 2) → Fin (2 ^ 2 / 2) → ℝ := fun p =>
      if p.val = 0 then dyadicSlots (-(1 / 2)) 0
      else if p.val = 1 then dyadicSlots (1 / 4) (-(1 / 4))
      else if p.val = 2 then dyadicSlots 0 (1 / 2) else dyadicSlots (-(1 / 4)) (1 / 4)
    let out := dec (ckksTournamentMax dyadicParams dyadicRlk (1 + 0) 0 2
      (Vector.ofFn fun p => mkCt (0 + 2 * (1 + 3 * (1 + 0 + 1))) (xs4 p)))
    ‖out ⟨0, by decide⟩ - ((1 / 4 : ℝ) : ℂ)‖ < 2 / 5 ∧
      ‖out ⟨1, by decide⟩ - ((1 / 2 : ℝ) : ℂ)‖ < 2 / 5 := by
  intro dec mkCt xs4 out
  have heTM : ckksTournamentMaxErr dyadicParams 1 0 2 6 < 2 ^ 19 := by
    have h1 := dyadic_reluErr_one_le (ℓ := 7) (by decide) (by norm_num : (0 : ℝ) ≤ 12) (by norm_num)
    have hdl1 := dyadic_dropLevelsErr_le (ℓ := 7) 7 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 6) (by norm_num)
    have hE1 : 0 ≤ ckksTournamentMaxErr dyadicParams 1 7 1 6 ∧
        ckksTournamentMaxErr dyadicParams 1 7 1 6 ≤ 1910 := by
      simp only [ckksTournamentMaxErr, Nat.reduceAdd, Nat.reduceMul]
      refine ⟨by linarith [hdl1.1, h1.1], ?_⟩
      norm_num at hdl1 ⊢
      linarith [hdl1.2, h1.2]
    have h2 := dyadic_reluErr_one_le (ℓ := 0) (by decide)
      (by linarith [hE1.1] : 0 ≤ ckksTournamentMaxErr dyadicParams 1 7 1 6 +
        ckksTournamentMaxErr dyadicParams 1 7 1 6) (by linarith [hE1.2])
    have hdl2 := dyadic_dropLevelsErr_le (ℓ := 0) 7 (by norm_num : (0 : ℝ) ≤ 1 / 2) hE1.1 (by
      norm_num
      linarith [hE1.2])
    rw [show ckksTournamentMaxErr dyadicParams 1 0 2 6 =
        dropLevelsErr dyadicParams (1 / 2) 7 0 (ckksTournamentMaxErr dyadicParams 1 7 1 6) +
          ckksReluErr dyadicParams 1 0
            (ckksTournamentMaxErr dyadicParams 1 7 1 6 + ckksTournamentMaxErr dyadicParams 1 7 1 6)
        from rfl]
    norm_num at hdl2 ⊢
    linarith [hdl2.2, h2.2, hE1.2]
  have hTM := decrypt_ckksTournamentMax_error_le dyadicParams dyadicKey dyadicRlk 1 0 0 2
    (fun _ => dyadicRlk_valid) (Vector.ofFn fun p => mkCt (0 + 2 * (1 + 3 * (1 + 0 + 1))) (xs4 p))
    _ xs4
    (fun p =>
      (congrArg (Ciphertext.phase (castPoly dyadicKey)) (Vector.getElem_ofFn p.isLt)).trans
        (dyadic_ct_phase (0 + 2 * (1 + 3 * (1 + 0 + 1))) (xs4 p)))
    (fun p j => by fin_cases p <;> fin_cases j <;> norm_num [xs4, dyadicSlots])
    (fun p => dyadicEncode_err_le (0 + 2 * (1 + 3 * (1 + 0 + 1))) _ dyadicErr abs_dyadicErr_le)
    (dyadic_nowrap (by linarith)) (δ := 4 / 11) (fun _ => by norm_num)
  have h0 := hTM ⟨0, by decide⟩
  have h1 := hTM ⟨1, by decide⟩
  have hΔ : dyadicParams.Δ 0 = 2 ^ 30 := rfl
  have hsup (j : Fin (2 ^ 2 / 2)) (idx : Fin (BitonicSort.arity 2)) (v : ℝ)
      (hhi : ∀ p, xs4 p j ≤ v) (hlo : v ≤ xs4 idx j) :
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow 2 ▸ Nat.two_pow_pos 2⟩⟩)
        (fun p => xs4 p j) = v :=
    le_antisymm (Finset.sup'_le _ _ fun p _ => hhi p)
      (hlo.trans (Finset.le_sup' (f := fun p => xs4 p j) (Finset.mem_univ idx)))
  rw [hsup ⟨0, by decide⟩ ⟨1, by decide⟩ (1 / 4)
      (fun p => by fin_cases p <;> norm_num [xs4, dyadicSlots])
      (by norm_num [xs4, dyadicSlots]), hΔ] at h0
  rw [hsup ⟨1, by decide⟩ ⟨2, by decide⟩ (1 / 2)
      (fun p => by fin_cases p <;> norm_num [xs4, dyadicSlots])
      (by norm_num [xs4, dyadicSlots]), hΔ] at h1
  have hbd : ckksTournamentMaxErr dyadicParams (1 + 0) 0 2 6 / (2 ^ 30 : ℝ) +
      (2 : ℝ) * (1 / 2 * max (4 / 11 : ℝ) (2 / 3 * (3 / 4) ^ 2 ^ (0 + 1))) < 2 / 5 := by
    norm_num
    linarith
  exact ⟨h0.trans_lt hbd, h1.trans_lt hbd⟩

private theorem bitonicMerge_one_eval (asc : Bool) (x : Fin (BitonicSort.arity 1) → ℝ) :
    BitonicSort.merge id 1 asc x = fun i =>
      if i.val = 0 then (if asc then min (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
        else max (x ⟨0, by decide⟩) (x ⟨1, by decide⟩))
      else (if asc then max (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
        else min (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)) := by
  have hcl := BitonicSort.compareLayer_halves id asc x
  simp only [Function.id_comp] at hcl
  funext i
  fin_cases i
  · have h := congrFun hcl.1 ⟨0, by decide⟩
    cases asc
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sup_apply] at h
      simp only [BitonicSort.merge, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
        show (⟨0, by decide⟩ : Fin (BitonicSort.arity 1)) =
          Fin.castAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
        show (⟨1, by decide⟩ : Fin (BitonicSort.arity 1)) =
          Fin.natAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
        Fin.append_left]
      exact h
    · simp only [↓reduceIte, Pi.inf_apply] at h
      simp only [BitonicSort.merge, ↓reduceIte, Function.comp_apply,
        show (⟨0, by decide⟩ : Fin (BitonicSort.arity 1)) =
          Fin.castAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
        show (⟨1, by decide⟩ : Fin (BitonicSort.arity 1)) =
          Fin.natAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
        Fin.append_left]
      exact h
  · have h := congrFun hcl.2 ⟨0, by decide⟩
    cases asc
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.inf_apply] at h
      simp only [BitonicSort.merge, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero,
        Function.comp_apply,
        show (⟨0, by decide⟩ : Fin (BitonicSort.arity 1)) =
          Fin.castAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
        show (⟨1, by decide⟩ : Fin (BitonicSort.arity 1)) =
          Fin.natAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
        Fin.append_right]
      exact h
    · simp only [↓reduceIte, Pi.sup_apply] at h
      simp only [BitonicSort.merge, ↓reduceIte, Nat.one_ne_zero, Function.comp_apply,
        show (⟨0, by decide⟩ : Fin (BitonicSort.arity 1)) =
          Fin.castAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
        show (⟨1, by decide⟩ : Fin (BitonicSort.arity 1)) =
          Fin.natAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
        Fin.append_right]
      exact h

private theorem bitonicSort_one_eval (asc : Bool) (x : Fin (BitonicSort.arity 1) → ℝ) :
    BitonicSort.sort id 1 asc x = fun i =>
      if i.val = 0 then (if asc then min (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
        else max (x ⟨0, by decide⟩) (x ⟨1, by decide⟩))
      else (if asc then max (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
        else min (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)) := by
  have hm := bitonicMerge_one_eval asc (Fin.append
    (BitonicSort.sort id 0 true (x ∘ Fin.castAdd (BitonicSort.arity 0)))
    (BitonicSort.sort id 0 false (x ∘ Fin.natAdd (BitonicSort.arity 0))))
  simp only [BitonicSort.sort,
    show (⟨0, by decide⟩ : Fin (BitonicSort.arity 1)) =
      Fin.castAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
    show (⟨1, by decide⟩ : Fin (BitonicSort.arity 1)) =
      Fin.natAdd (BitonicSort.arity 0) ⟨0, by decide⟩ from rfl,
    Fin.append_left, Fin.append_right] at hm ⊢
  exact hm

-- Non-degenerate `ckksBitonicSort` at `r = 1, k = 1` (ascending `[1 / 4, -1 / 4]`, `< 1 / 5`) and
-- `r = 2, k = 1` (`BitonicSort.numBitonicLayers 2 = 3`, opposing `true`/`false` recursive sorts +
-- merge on `[1 / 4, -1 / 2, 1 / 2, -1 / 4]`, `< 3 / 5`), plus `r = 0` with universal `rlk` and
-- `δ = 0`.
private example :
    let dec (ct : Ciphertext (2 ^ 2) (dyadicParams.q 0)) :=
      decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
        (castPoly (q := dyadicParams.q 0) dyadicKey) ct
    let mkCt (ℓ : ℕ) (x : Fin (2 ^ 2 / 2) → ℝ) :=
      encrypt (castPoly (q := dyadicParams.q ℓ) dyadicKey) (dyadicMask ℓ)
        (encode (m := 2) (by decide) (dyadicParams.Δ ℓ) (fun j => (x j : ℂ))) dyadicErr
    let xs2 : Fin (BitonicSort.arity 1) → Fin (2 ^ 2 / 2) → ℝ := fun p =>
      if p.val = 0 then dyadicSlots (1 / 4) (-(1 / 4)) else dyadicSlots (-(1 / 4)) 0
    let s1 := ckksBitonicSort dyadicParams dyadicRlk 1 0 1 true
      (Vector.ofFn fun p => mkCt 7 (xs2 p))
    ‖dec (s1.get ⟨0, by decide⟩) ⟨0, by decide⟩ - ((-(1 / 4) : ℝ) : ℂ)‖ < 1 / 5 ∧
      ‖dec (s1.get ⟨1, by decide⟩) ⟨0, by decide⟩ - ((1 / 4 : ℝ) : ℂ)‖ < 1 / 5 ∧
      ∀ (rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (dyadicParams.q k) (dyadicParams.ksLen k)),
        ‖dec ((ckksBitonicSort dyadicParams rlk 0 0 0 true
          (Vector.ofFn fun _ => mkCt 0 (dyadicSlots (1 / 4) 0))).get ⟨0, by decide⟩)
          ⟨0, by decide⟩ - ((1 / 4 : ℝ) : ℂ)‖ < 1 / 1000 := by
  intro dec mkCt xs2 s1
  have he1 := dyadic_csErr_one_le (ℓ := 0) (by decide) (by norm_num : (0 : ℝ) ≤ 6) (by norm_num)
  have hBS := decrypt_ckksBitonicSort_error_le dyadicParams dyadicKey dyadicRlk 1 0 0 1
    (fun _ => dyadicRlk_valid) true (Vector.ofFn fun p => mkCt 7 (xs2 p)) _ xs2
    (fun p => by
      have hp : (Vector.ofFn fun p => mkCt 7 (xs2 p)).get p = mkCt 7 (xs2 p) :=
        Vector.getElem_ofFn p.isLt
      exact hp.symm ▸ dyadic_ct_phase 7 (xs2 p))
    (fun p j => by fin_cases p <;> fin_cases j <;> norm_num [xs2, dyadicSlots])
    (fun p => dyadicEncode_err_le 7 _ dyadicErr abs_dyadicErr_le)
    (dyadic_nowrap (by
      simp only [ckksBitonicSortErr, ckksBitonicMergeErr]
      linarith))
    (fun _ => by norm_num) (δ := 4 / 11)
  have hsort := bitonicSort_one_eval true (fun p => xs2 p ⟨0, by decide⟩)
  have hx0 : xs2 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 4 := by norm_num [xs2, dyadicSlots]
  have hx1 : xs2 ⟨1, by decide⟩ ⟨0, by decide⟩ = -(1 / 4) := by norm_num [xs2, dyadicSlots]
  have hbd : ckksBitonicSortErr dyadicParams (1 + 0) 0 1 6 / dyadicParams.Δ 0 +
      (BitonicSort.numBitonicLayers 1 : ℝ) *
        (1 / 2 * max (4 / 11 : ℝ) (2 / 3 * (3 / 4) ^ 2 ^ (0 + 1))) <
        1 / 5 := by
    have hΔ : dyadicParams.Δ 0 = 2 ^ 30 := rfl
    rw [hΔ]
    simp only [ckksBitonicSortErr, ckksBitonicMergeErr, BitonicSort.numBitonicLayers]
    norm_num
    linarith
  have hs0 := hBS ⟨0, by decide⟩ ⟨0, by decide⟩
  have hs1 := hBS ⟨1, by decide⟩ ⟨0, by decide⟩
  rw [congrFun hsort ⟨0, by decide⟩, hx0, hx1] at hs0
  rw [congrFun hsort ⟨1, by decide⟩, hx0, hx1] at hs1
  have hs0' := hs0.trans_lt (by simpa [min_eq_right (by norm_num : (-(1 / 4) : ℝ) ≤ 1 / 4)]
    using hbd)
  have hs1' := hs1.trans_lt (by simpa [max_eq_left (by norm_num : (-(1 / 4) : ℝ) ≤ 1 / 4)]
    using hbd)
  dsimp only [dec, s1]
  refine ⟨by simpa [min_eq_right (by norm_num : (-(1 / 4) : ℝ) ≤ 1 / 4)] using hs0',
    by simpa [max_eq_left (by norm_num : (-(1 / 4) : ℝ) ≤ 1 / 4)] using hs1', fun rlk => ?_⟩
  have h0 := decrypt_ckksBitonicSort_error_le dyadicParams dyadicKey rlk 0 0 0 0
    (fun h => absurd rfl h) true (Vector.ofFn fun _ => mkCt 0 (dyadicSlots (1 / 4) 0)) _
    (fun _ => dyadicSlots (1 / 4) 0)
    (fun p => by
      have hp : (Vector.ofFn fun _ : Fin (BitonicSort.arity 0) =>
          mkCt 0 (dyadicSlots (1 / 4) 0)).get p = mkCt 0 (dyadicSlots (1 / 4) 0) :=
        Vector.getElem_ofFn p.isLt
      exact hp.symm ▸ dyadic_ct_phase 0 _)
    (fun _ j => by fin_cases j <;> norm_num [dyadicSlots])
    (fun _ => dyadicEncode_err_le 0 _ dyadicErr abs_dyadicErr_le)
    (dyadic_nowrap (by norm_num [ckksBitonicSortErr])) (fun h => absurd rfl h) (δ := 0)
    ⟨0, by decide⟩ ⟨0, by decide⟩
  exact h0.trans_lt (by norm_num [ckksBitonicSortErr, BitonicSort.numBitonicLayers, dyadicParams])

private example :
    let dec (ct : Ciphertext (2 ^ 2) (dyadicParams.q 0)) :=
      decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
        (castPoly (q := dyadicParams.q 0) dyadicKey) ct
    let mkCt (ℓ : ℕ) (x : Fin (2 ^ 2 / 2) → ℝ) :=
      encrypt (castPoly (q := dyadicParams.q ℓ) dyadicKey) (dyadicMask ℓ)
        (encode (m := 2) (by decide) (dyadicParams.Δ ℓ) (fun j => (x j : ℂ))) dyadicErr
    let xs4 : Fin (BitonicSort.arity 2) → Fin (2 ^ 2 / 2) → ℝ := fun p =>
      if p.val = 0 then dyadicSlots (1 / 4) 0 else if p.val = 1 then dyadicSlots (-(1 / 2)) 0
      else if p.val = 2 then dyadicSlots (1 / 2) 0 else dyadicSlots (-(1 / 4)) 0
    let s2 := ckksBitonicSort dyadicParams dyadicRlk (1 + 0) 0 2 true
      (Vector.ofFn fun p =>
        mkCt (0 + BitonicSort.numBitonicLayers 2 * (1 + 3 * (1 + 0 + 1))) (xs4 p))
    ‖dec (s2.get ⟨0, by decide⟩) ⟨0, by decide⟩ - ((-(1 / 2) : ℝ) : ℂ)‖ < 3 / 5 ∧
      ‖dec (s2.get ⟨1, by decide⟩) ⟨0, by decide⟩ - ((-(1 / 4) : ℝ) : ℂ)‖ < 3 / 5 ∧
      ‖dec (s2.get ⟨2, by decide⟩) ⟨0, by decide⟩ - ((1 / 4 : ℝ) : ℂ)‖ < 3 / 5 ∧
      ‖dec (s2.get ⟨3, by decide⟩) ⟨0, by decide⟩ - ((1 / 2 : ℝ) : ℂ)‖ < 3 / 5 := by
  intro dec mkCt xs4 s2
  have he2 : ckksBitonicSortErr dyadicParams 1 0 2 6 < 2 ^ 25 := by
    have hL1 := dyadic_csErr_one_le (ℓ := 14) (by decide) (by norm_num : (0 : ℝ) ≤ 6) (by norm_num)
    have hL2 := dyadic_csErr_one_le (ℓ := 7) (by decide) hL1.1 (by linarith)
    have hL3 := dyadic_csErr_one_le (ℓ := 0) (by decide) hL2.1 (by linarith)
    simp only [ckksBitonicSortErr, ckksBitonicMergeErr, Nat.reduceAdd, Nat.reduceMul]
    linarith [hL3.2, hL2.2, hL1.2]
  have hBS := decrypt_ckksBitonicSort_error_le dyadicParams dyadicKey dyadicRlk 1 0 0 2
    (fun _ => dyadicRlk_valid) true
    (Vector.ofFn fun p =>
      mkCt (0 + BitonicSort.numBitonicLayers 2 * (1 + 3 * (1 + 0 + 1))) (xs4 p)) _ xs4
    (fun p =>
      (congrArg (Ciphertext.phase (castPoly dyadicKey)) (Vector.getElem_ofFn p.isLt)).trans
        (dyadic_ct_phase (0 + BitonicSort.numBitonicLayers 2 * (1 + 3 * (1 + 0 + 1))) (xs4 p)))
    (fun p j => by fin_cases p <;> fin_cases j <;> norm_num [xs4, dyadicSlots])
    (fun p => dyadicEncode_err_le (0 + BitonicSort.numBitonicLayers 2 * (1 + 3 * (1 + 0 + 1))) _
      dyadicErr
      abs_dyadicErr_le)
    (dyadic_nowrap (by linarith)) (fun _ => by norm_num) (δ := 4 / 11)
  have hbd : ckksBitonicSortErr dyadicParams (1 + 0) 0 2 6 / dyadicParams.Δ 0 +
      (BitonicSort.numBitonicLayers 2 : ℝ) *
        (1 / 2 * max (4 / 11 : ℝ) (2 / 3 * (3 / 4) ^ 2 ^ (0 + 1))) <
        3 / 5 := by
    rw [show dyadicParams.Δ 0 = 2 ^ 30 from rfl]
    norm_num [BitonicSort.numBitonicLayers]
    linarith
  have hsorted : BitonicSort.sort id 2 true (fun p => xs4 p ⟨0, by decide⟩) =
      fun i => if i.val = 0 then -(1 / 2) else if i.val = 1 then -(1 / 4)
        else if i.val = 2 then 1 / 4 else 1 / 2 := by
    set x := fun p : Fin (BitonicSort.arity 2) => xs4 p ⟨0, by decide⟩
    set w : Fin (BitonicSort.arity 2) → ℝ := fun i => if i.val = 0 then -(1 / 2)
      else if i.val = 1 then 1 / 4 else if i.val = 2 then 1 / 2 else -(1 / 4)
    have hw : Fin.append (BitonicSort.sort id 1 true (x ∘ Fin.castAdd (BitonicSort.arity 1)))
        (BitonicSort.sort id 1 false (x ∘ Fin.natAdd (BitonicSort.arity 1))) = w := by
      rw [bitonicSort_one_eval, bitonicSort_one_eval]
      funext i
      fin_cases i <;>
        simp [BitonicSort.arity, Fin.append, Fin.addCases, w, x, xs4] <;> norm_num [dyadicSlots]
    have hcl := BitonicSort.compareLayer_halves id true w
    simp only [Function.id_comp, ↓reduceIte] at hcl
    have hw1 : BitonicSort.compareLayer id true w = fun i : Fin (BitonicSort.arity 2) =>
        if i.val = 0 then -(1 / 2) else if i.val = 1 then -(1 / 4)
        else if i.val = 2 then 1 / 2 else 1 / 4 := funext fun i => by
      have hm (j : Fin 2) : _ = min (w (Fin.castAdd 2 j)) (w (Fin.natAdd 2 j)) := congrFun hcl.1 j
      have hM (j : Fin 2) : _ = max (w (Fin.castAdd 2 j)) (w (Fin.natAdd 2 j)) := congrFun hcl.2 j
      fin_cases i
      · exact (hm 0).trans (by norm_num [w, Fin.val_castAdd, Fin.val_natAdd])
      · exact (hm 1).trans (by norm_num [w, Fin.val_castAdd, Fin.val_natAdd])
      · exact (hM 0).trans (by norm_num [w, Fin.val_castAdd, Fin.val_natAdd])
      · exact (hM 1).trans (by norm_num [w, Fin.val_castAdd, Fin.val_natAdd])
    rw [BitonicSort.sort, hw, BitonicSort.merge, hw1]
    funext i
    rw [bitonicMerge_one_eval, bitonicMerge_one_eval]
    fin_cases i <;> simp [BitonicSort.arity, Fin.append, Fin.addCases] <;> norm_num
  have hcheck (i : Fin (BitonicSort.arity 2)) (v : ℝ)
      (hv : (if i.val = 0 then -(1 / 2) else if i.val = 1 then -(1 / 4)
        else if i.val = 2 then 1 / 4 else 1 / 2) = v) :
      ‖dec (s2.get i) ⟨0, by decide⟩ - (v : ℂ)‖ < 3 / 5 :=
    ((congrFun hsorted i).trans hv) ▸ (hBS i ⟨0, by decide⟩).trans_lt hbd
  exact ⟨hcheck ⟨0, by decide⟩ (-(1 / 2)) (by norm_num),
    hcheck ⟨1, by decide⟩ (-(1 / 4)) (by norm_num),
    hcheck ⟨2, by decide⟩ (1 / 4) (by norm_num),
    hcheck ⟨3, by decide⟩ (1 / 2) (by norm_num)⟩

-- Homomorphic RMSNorm `ckksRmsNorm` (`m = 2`, `x = (1, 2)`, `r = 1`, `ε = 1`, `s = 1 / 4`,
-- `s * ms = 7 / 8 ∈ [1 / 4, 2]`): active RLK and rotation keys, both slots `< 1 / 10`.
private example :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun i => if i.val = 0 then 1 else 2
    let ct := encrypt (castPoly (q := dyadicParams.q 5) dyadicKey) (dyadicMask 5)
      (encode (m := 2) (by decide) (dyadicParams.Δ 5) (fun i => (x i : ℂ))) dyadicErr
    ∀ j : Fin (2 ^ 2 / 2),
      ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksRmsNorm dyadicParams dyadicRlk 1 0 (dyadicRotKeys 4) (1 / 4) 1 ct) j -
        (rmsNorm 1 x j : ℂ)‖ < 1 / 10 := by
  intro x ct j
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num)
    (by norm_num)).mpr (by norm_num)
  have hms : (∑ i : Fin (2 ^ 2 / 2), x i ^ 2) / (2 ^ 2 / 2 : ℕ) + 1 = (7 / 2 : ℝ) := by
    change (∑ i : Fin 2, (if i.val = 0 then (1 : ℝ) else 2) ^ 2) / (2 : ℕ) + 1 = 7 / 2
    simp only [Fin.sum_univ_two]
    norm_num
  have herr_bd : ckksRmsNormErr dyadicParams 1 0 (1 / 4) 2 (1 / 4) (1 / 8) 6 < 2 ^ 20 := by
    simp only [ckksRmsNormErr, ckksInvSqrtErr, ckksWilkesLoopErr, ckksTotalSumsErr, dropLevelsErr,
      dropErr, linCombErr, mulRescaleErr, rescaleNoise, Fin.sum_univ_one, Matrix.cons_val_zero,
      dyadicParams, hsq]
    norm_num
  have hdec := decrypt_ckksRmsNorm_error_le dyadicParams (r := 1) (ℓ := 0) dyadicRlk_valid
    (dyadicRotKeys 4) (fun _ _ => dyadicErr) (fun _ _ => isKSK_kskEncrypt _ _ _ _ _)
    (fun _ _ _ => abs_dyadicErr_le) (1 / 4) 1 ct _ x (B := 2) (c_lo := 1 / 4) (M_b := 1 / 8)
    (E_in := 6) (by norm_num) (fun i => by fin_cases i <;> norm_num [x])
    (fun h => absurd h (by decide)) (by norm_num) (fun _ => hms ▸ by norm_num)
    (fun _ => hms ▸ by norm_num) (fun _ => hms ▸ by norm_num) (phase_encrypt _ _ _ _)
    (dyadicEncode_err_le 5 (fun i => (x i : ℂ)) dyadicErr abs_dyadicErr_le)
    (by
      rw [show dyadicParams.Δ 0 = 2 ^ 30 from rfl, show dyadicParams.q 0 = 2 ^ 40 from rfl, hsq]
      linarith [show (2 : ℝ) ^ 30 * (2 * (1 / 2 * (if (1 : ℕ) = 0 then 1 else (1 / 2)⁻¹))) +
        2 ^ 20 < ((2 ^ 40 : ℕ) : ℝ) / 2 by norm_num]) j
  have hrms_le : |rmsNorm 1 x j| ≤ 2 := by
    rw [rmsNorm, hms, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ Real.sqrt (7 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have hxj : |x j| ≤ 2 := by fin_cases j <;> norm_num [x]
    nlinarith
  rw [hms] at hdec
  have hdelta : (2 : ℝ) ^ 20 / dyadicParams.Δ 0 < 1 / 100 := by
    rw [show dyadicParams.Δ 0 = 2 ^ 30 from rfl]
    norm_num
  linarith [div_lt_div_of_pos_right herr_bd (dyadicParams.Δ_pos 0)]

-- Homomorphic LayerNorm `ckksLayerNorm` (`m = 2`, `x = (1, 2)`, `r = 1`, `ε = 1`, `s = 1`,
-- centered `(-1 / 2, 1 / 2)`, `var + ε = 5 / 4 ∈ [1, 2]`): both slots `< 1 / 10`.
private example :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun i => if i.val = 0 then 1 else 2
    let ct := encrypt (castPoly (q := dyadicParams.q 6) dyadicKey) (dyadicMask 6)
      (encode (m := 2) (by decide) (dyadicParams.Δ 6) (fun i => (x i : ℂ))) dyadicErr
    ∀ j : Fin (2 ^ 2 / 2),
      ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksLayerNorm dyadicParams dyadicRlk 1 0 (dyadicRotKeys 6) (dyadicRotKeys 4) 1 1 ct) j -
        (layerNorm 1 x j : ℂ)‖ < 1 / 10 := by
  intro x ct j
  have hmean : (∑ k : Fin (2 ^ 2 / 2), x k) / (2 ^ 2 / 2 : ℕ) = (3 / 2 : ℝ) := by
    change (∑ k : Fin 2, if k.val = 0 then (1 : ℝ) else 2) / (2 : ℕ) = 3 / 2
    simp only [Fin.sum_univ_two]
    norm_num
  have hvar : (∑ i : Fin (2 ^ 2 / 2),
      (x i - (∑ k : Fin (2 ^ 2 / 2), x k) / (2 ^ 2 / 2 : ℕ)) ^ 2) / (2 ^ 2 / 2 : ℕ) + 1 =
      (5 / 4 : ℝ) := by
    rw [hmean]
    change (∑ i : Fin 2, ((if i.val = 0 then (1 : ℝ) else 2) - 3 / 2) ^ 2) / ((2 : ℕ) : ℝ) + 1 =
      5 / 4
    simp only [Fin.sum_univ_two]
    norm_num
  have herr_bd : ckksLayerNormErr dyadicParams 1 0 1 2 1 (1 / 4) 6 < 2 ^ 24 := by
    simp only [ckksLayerNormErr, ckksRmsNormErr, ckksInvSqrtErr, ckksWilkesLoopErr,
      ckksTotalSumsErr, dropLevelsErr, dropErr, linCombErr, mulRescaleErr, rescaleNoise,
      Fin.sum_univ_one, Matrix.cons_val_zero, dyadicParams, Real.sqrt_one]
    norm_num
  have hdec := decrypt_ckksLayerNorm_error_le dyadicParams (r := 1) (ℓ := 0) dyadicRlk_valid
    (dyadicRotKeys 6) (fun _ _ => dyadicErr) (fun _ => isKSK_kskEncrypt _ _ _ _ _)
    (fun _ _ => abs_dyadicErr_le) (dyadicRotKeys 4) (fun _ _ => dyadicErr)
    (fun _ _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ _ => abs_dyadicErr_le) 1 1 ct _ x
    (B := 2) (c_lo := 1) (M_b := 1 / 4) (E_in := 6) (by norm_num)
    (fun i => by fin_cases i <;> norm_num [x]) (fun h => absurd h (by decide)) (by norm_num)
    (fun _ => hvar ▸ by norm_num) (fun _ => hvar ▸ by norm_num) (fun _ => hvar ▸ by norm_num)
    (phase_encrypt _ _ _ _)
    (dyadicEncode_err_le 6 (fun i => (x i : ℂ)) dyadicErr abs_dyadicErr_le)
    (by
      rw [show dyadicParams.Δ 0 = 2 ^ 30 from rfl, show dyadicParams.q 0 = 2 ^ 40 from rfl,
        Real.sqrt_one]
      linarith [show (2 : ℝ) ^ 30 * (2 * 2 * (1 * (if (1 : ℕ) = 0 then 1 else 1⁻¹))) +
        2 ^ 24 < ((2 ^ 40 : ℕ) : ℝ) / 2 by norm_num]) j
  have hln_le : |layerNorm 1 x j| ≤ 1 := by
    rw [layerNorm, rmsNorm, hvar, hmean, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ Real.sqrt (5 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
    have hcj : |x j - 3 / 2| ≤ 1 := by fin_cases j <;> norm_num [x]
    nlinarith
  rw [hvar] at hdec
  have hdelta : (2 : ℝ) ^ 24 / dyadicParams.Δ 0 < 1 / 50 := by
    rw [show dyadicParams.Δ 0 = 2 ^ 30 from rfl]
    norm_num
  linarith [div_lt_div_of_pos_right herr_bd (dyadicParams.Δ_pos 0)]

end LeveledApproxWitnesses

section UnitSlotApproxWitnesses

private noncomputable def unitParams (q0 Δs : ℕ) : LeveledParams 1 where
  q k := 2 ^ (q0 + Δs * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ Δs
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show q0 + Δs * (k + 1) = q0 + Δs * k + Δs by ring, pow_add (2 : ℝ) (q0 + Δs * k),
      div_mul_eq_mul_div, eq_div_iff (by positivity)]
    ring
  b := 10
  ksLen k := (q0 + 9) / 10 + (Δs + 9) / 10 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by
    have h1 : q0 ≤ (q0 + 9) / 10 * 10 := by omega
    have h2 : Δs * k ≤ (Δs + 9) / 10 * k * 10 := by
      rw [mul_assoc, mul_comm k 10, ← mul_assoc]
      exact Nat.mul_le_mul_right k (by omega)
    nlinarith)
  kskBound := 1
  secretBound := 1
  freshBound := 4

private theorem unitParams_ratio (q0 Δs k : ℕ) :
    ((unitParams q0 Δs).q k : ℝ) / ((unitParams q0 Δs).q (k + 1) : ℝ) = 1 / 2 ^ Δs := by
  simp only [unitParams, Nat.cast_pow, Nat.cast_ofNat]
  rw [show q0 + Δs * (k + 1) = q0 + Δs * k + Δs by ring, pow_add (2 : ℝ) (q0 + Δs * k) Δs]
  field_simp

private noncomputable def unitKey : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]

private noncomputable def unitNoise : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 1]

private noncomputable def unitMask (q0 Δs k : ℕ) :
    Negacyclic (ZMod ((unitParams q0 Δs).q k)) (2 ^ 1) :=
  Negacyclic.ofCoeffs ![3, 7]

private theorem abs_unitKey_le : ∀ i, |unitKey.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private theorem abs_unitNoise_le : ∀ i, |unitNoise.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private noncomputable def unitRlk (q0 Δs k : ℕ) :
    KeySwitchKey (2 ^ 1) ((unitParams q0 Δs).q k) ((unitParams q0 Δs).ksLen k) :=
  kskEncrypt (unitParams q0 Δs).b (castPoly unitKey) (castPoly unitKey ^ 2)
    (fun _ => unitMask q0 Δs k) (fun _ => unitNoise)

private theorem unitRlk_valid (q0 Δs : ℕ) :
    (unitParams q0 Δs).ValidRelinKeys unitKey (unitRlk q0 Δs) :=
  ⟨abs_unitKey_le, fun _ => ⟨fun _ => unitNoise, isKSK_kskEncrypt _ _ _ _ _,
    fun _ => abs_unitNoise_le⟩⟩

private noncomputable def unitCt (q0 Δs ℓ : ℕ) (x : ℝ) :
    Ciphertext (2 ^ 1) ((unitParams q0 Δs).q ℓ) :=
  encrypt (castPoly unitKey) (unitMask q0 Δs ℓ)
    (encode (m := 1) (by decide) ((unitParams q0 Δs).Δ ℓ) (fun _ => (x : ℂ))) unitNoise

private theorem norm_unitCt_err_le (q0 Δs ℓ : ℕ) (x : ℝ) (j : Fin (2 ^ 1 / 2)) :
    ‖embedInt (pow_ne_zero 1 two_ne_zero)
        (encode (m := 1) (by decide) ((unitParams q0 Δs).Δ ℓ) (fun _ => (x : ℂ)) + unitNoise) j -
      ((unitParams q0 Δs).Δ ℓ : ℂ) * (x : ℂ)‖ ≤ 4 :=
  (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 1) (by decide) ((unitParams q0 Δs).Δ ℓ)
    (fun _ => (x : ℂ)) unitNoise (B := 1)
    (fun i => by exact_mod_cast abs_unitNoise_le i) j).trans (by norm_num)

private theorem unit_sqrt_nowrap {M E : ℝ} (hM : M ≤ 2) (hE : E < 2 ^ 15) :
    (unitParams 40 30).Δ 0 * M + E < ((unitParams 40 30).q 0 : ℝ) / 2 := by
  simp only [unitParams, Nat.cast_pow, Nat.cast_ofNat]
  norm_num
  linarith

private theorem unit_sig_nowrap {M E : ℝ} (hM : M ≤ 4) (hE : E < 2 ^ 10) :
    (unitParams 28 20).Δ 0 * M + E < ((unitParams 28 20).q 0 : ℝ) / 2 := by
  simp only [unitParams, Nat.cast_pow, Nat.cast_ofNat]
  norm_num
  linarith

private theorem dropLevelsErr_sig_le {M : ℝ} (hM : M ≤ 1) :
    ∀ r ℓ : ℕ, ∀ {E B : ℝ}, 0 ≤ B → E ≤ B →
      dropLevelsErr (unitParams 28 20) M r ℓ E ≤ B * 2 ^ r + 4 * 2 ^ r
  | 0, _, _, _, _, hEB => by
    simp only [dropLevelsErr, pow_zero, mul_one]
    linarith
  | r + 1, ℓ, E, B, hB, hEB => by
    have hd : dropErr (unitParams 28 20) (ℓ + r) M E ≤ 2 * B + 4 := by
      simp only [dropErr, unitParams_ratio, rescaleNoise, rescaleNoiseOfBound]
      simp only [unitParams]
      norm_num
      linarith
    have hstep := dropLevelsErr_sig_le hM r ℓ (by linarith) hd
    rw [dropLevelsErr, pow_succ]
    have h2 : (0 : ℝ) < 2 ^ r := by positivity
    linarith

private theorem exp_neg_term_le {u d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) :
    Real.exp (-u) * u ^ 2 / 4 / (d * (1 + Real.exp (-u))) ≤ u ^ 2 / (8 * d) := by
  have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden : 0 < d * (1 + Real.exp (-u)) := mul_pos hd (by positivity)
  rw [div_le_div_iff₀ hden (by positivity)]
  have hnonneg : 0 ≤ u ^ 2 * d * (1 - Real.exp (-u)) :=
    mul_nonneg (mul_nonneg (sq_nonneg u) hd.le) (sub_nonneg.mpr he)
  linarith

private theorem wit_prod_two : ∏ i : Fin 2, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val)) = 85 / 64 := by
  rw [Fin.prod_univ_two]
  norm_num

private theorem wit_sig_err_bounds {ℓ : ℕ} (hℓ : ℓ ≤ 1) :
    0 ≤ ckksSigmoidErr (unitParams 28 20) 2 2 (1 / 2) (1 / 4) (1 / 4) ℓ 4 ∧
      ckksSigmoidErr (unitParams 28 20) 2 2 (1 / 2) (1 / 4) (1 / 4) ℓ 4 < 2 ^ 10 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ with rfl | rfl <;>
  · simp only [ckksSigmoidErr, ckksScaledSigmoidErr, ckksExpErr, repeatSquareErr, expBaseErr,
      ckksInvErr, ckksInvLoopErr, linCombErr, mulRescaleErr, rescaleNoise, rescaleNoiseOfBound,
      expApprox, unitParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [show ∏ i : Fin (1 + 1), (1 + (1 / 4 : ℝ) ^ (2 ^ i.val)) = 85 / 64 from wit_prod_two]
    norm_num

private theorem wit_silu_err_lt :
    ckksSiluErr (unitParams 28 20) 2 2 (1 / 2) (1 / 4) (1 / 4) 0 4 < 2 ^ 10 := by
  have hdrop : dropLevelsErr (unitParams 28 20) (1 / 4) (2 + 2 + 3) (0 + 1) 4 ≤ 1024 :=
    (dropLevelsErr_sig_le (by norm_num) 7 1 (by norm_num) le_rfl).trans (by norm_num)
  obtain ⟨hsig0, hsig⟩ := wit_sig_err_bounds (ℓ := 1) le_rfl
  unfold ckksSiluErr mulRescaleErr rescaleNoise rescaleNoiseOfBound
  rw [unitParams_ratio 28 20 0, wit_prod_two]
  set d := dropLevelsErr (unitParams 28 20) (1 / 4) (2 + 2 + 3) (0 + 1) 4
  set s := ckksSigmoidErr (unitParams 28 20) 2 2 (1 / 2) (1 / 4) (1 / 4) (0 + 1) 4
  rw [show (unitParams 28 20).Δ (0 + 1) = 2 ^ 20 from rfl,
    show ((unitParams 28 20).ksLen (0 + 1) : ℝ) = 5 by norm_num [unitParams],
    show ((2 ^ (unitParams 28 20).b - 1 : ℕ) : ℝ) = 1023 by norm_num [unitParams],
    show ((unitParams 28 20).kskBound : ℝ) = 1 by norm_num [unitParams],
    show ((unitParams 28 20).secretBound : ℝ) = 1 by norm_num [unitParams]]
  norm_num only
  nlinarith

-- End-to-end `ckksSqrt` and `ckksInvSqrt` (`m = 1`, `r = 2`, depth `4` on `x = 3 / 4`):
-- nonzero ternary secret, mask, noise, and RLK noise, strictly within `1 / 100`.
private example :
    let P := unitParams 40 30
    let ct := unitCt 40 30 4 (3 / 4)
    let j0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
    let ys := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey) (ckksSqrt P (unitRlk 40 30) 2 0 ct) j0
    let yi := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey) (ckksInvSqrt P (unitRlk 40 30) 2 0 ct) j0
    ‖ys - (Real.sqrt (3 / 4) : ℂ)‖ < 1 / 100 ∧ ‖yi - ((Real.sqrt (3 / 4))⁻¹ : ℂ)‖ < 1 / 100 := by
  intro P ct j0 ys yi
  have hEs : ckksSqrtErr P (1 / 4) 2 0 4 < 2 ^ 15 := by
    simp only [P, ckksSqrtErr, ckksWilkesLoopErr, mulRescaleErr, dropErr, linCombErr, rescaleNoise,
      rescaleNoiseOfBound, unitParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num
  have hEi : ckksInvSqrtErr P (1 / 4) 2 0 4 < 2 ^ 15 := by
    simp only [P, ckksInvSqrtErr, ckksWilkesLoopErr, mulRescaleErr, dropErr, linCombErr,
      rescaleNoise, rescaleNoiseOfBound, unitParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num
  have hs_le : Real.sqrt (3 / 4) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs_inv : (Real.sqrt (3 / 4))⁻¹ ≤ 2 := by
    have hlo : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le
        (Real.sqrt_le_sqrt (by norm_num))
    exact (inv_anti₀ (by norm_num) hlo).trans_eq (by norm_num)
  have hds := decrypt_ckksSqrt_error_le P (fun _ => unitRlk_valid 40 30) ct _
    (fun _ => 3 / 4) (M_b := 1 / 4) (fun _ => by norm_num) (by norm_num)
    (phase_encrypt _ _ _ _) (norm_unitCt_err_le 40 30 4 _) (unit_sqrt_nowrap (by norm_num) hEs) j0
  have hdi := decrypt_ckksInvSqrt_error_le (r := 2) (ℓ := 0) P (fun _ => unitRlk_valid 40 30)
    ct _ (fun _ => 3 / 4) (c_lo := 3 / 4) (M_b := 1 / 4) (fun _ => by norm_num) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num) (fun _ => by norm_num) (fun _ => phase_encrypt _ _ _ _)
    (fun _ => norm_unitCt_err_le 40 30 4 _)
    (by
      simp only [show ¬((2 : ℕ) = 0) by decide, ↓reduceIte]
      exact unit_sqrt_nowrap hs_inv hEi)
    j0 (fun h => absurd h (by decide))
  have hpow : |(3 / 4 : ℝ) - 1| ^ (2 ^ 2) = 1 / 256 := by norm_num
  have hΔ : P.Δ 0 = 2 ^ 30 := rfl
  simp only [hpow, hΔ] at hds hdi
  exact ⟨hds.trans_lt (by linarith), hdi.trans_lt (by linarith)⟩

-- `ckksSqrt` and `ckksInvSqrt` `r = 0` boundary: universally quantified over arbitrary `rlk`
-- (and, for `ckksInvSqrt`, arbitrary `s_key` and `ct_x` with `x = 9 > 2`).
private example (rlk : (k : ℕ) →
      KeySwitchKey (2 ^ 1) ((unitParams 40 30).q k) ((unitParams 40 30).ksLen k))
    (s_key : Negacyclic ℤ (2 ^ 1)) (ct_x : Ciphertext (2 ^ 1) ((unitParams 40 30).q 0))
    (j : Fin (2 ^ 1 / 2)) :
    let P := unitParams 40 30
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
        (castPoly (q := P.q 0) unitKey) (ckksSqrt P rlk 0 0 (unitCt 40 30 0 1)) j -
        (Real.sqrt 1 : ℂ)‖ ≤ 4 / P.Δ 0 ∧
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
        (ckksInvSqrt P rlk 0 0 ct_x) j - ((Real.sqrt 9)⁻¹ : ℂ)‖ ≤
      (1 / 2) / P.Δ 0 + 8 / 3 := by
  intro P
  have hds := decrypt_ckksSqrt_error_le P (s_key := unitKey) (rlk := rlk)
    (fun h => absurd rfl h) (unitCt 40 30 0 1) _ (fun _ => 1) (M_b := 0) (fun _ => by norm_num)
    (by norm_num) (phase_encrypt _ _ _ _) (norm_unitCt_err_le 40 30 0 1)
    (by
      simp only [P, ckksSqrtErr, unitParams]
      norm_num) j
  have hdi := decrypt_ckksInvSqrt_error_le P (s_key := s_key) (rlk := rlk)
    (fun h => absurd rfl h) ct_x 0 (fun _ => 9) (c_lo := 0) (M_b := 0) (E_in := 0)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp only [P, ckksInvSqrtErr, unitParams]
      norm_num) j (fun _ => by norm_num)
  have h9 : Real.sqrt 9 = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨by simpa [ckksSqrtErr] using hds, hdi.trans_eq ?_⟩
  simp only [ckksInvSqrtErr, h9]
  norm_num

-- End-to-end `ckksSigmoid`, `ckksTanh`, and `ckksSilu` (`m = 1`, `r_exp = 2`, `r_inv = 2`,
-- `c = 1 / 2`, `x = 1 / 4`), strictly within `1 / 20`.
private example :
    let P := unitParams 28 20
    let j0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
    let ys := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey)
      (ckksSigmoid P (unitRlk 28 20) 2 2 (1 / 2) 0 (unitCt 28 20 7 (1 / 4))) j0
    let yt := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey)
      (ckksTanh P (unitRlk 28 20) 2 2 (1 / 2) 0 (unitCt 28 20 7 (1 / 4))) j0
    let yu := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey)
      (ckksSilu P (unitRlk 28 20) 2 2 (1 / 2) 0 (unitCt 28 20 8 (1 / 4))) j0
    ‖ys - (Real.sigmoid (1 / 4) : ℂ)‖ < 1 / 20 ∧ ‖yt - (Real.tanh (1 / 4) : ℂ)‖ < 1 / 20 ∧
      ‖yu - (silu (1 / 4) : ℂ)‖ < 1 / 20 := by
  intro P j0 ys yt yu
  have hEs := (wit_sig_err_bounds (ℓ := 0) (by decide)).2
  have hEt : ckksTanhErr P 2 2 (1 / 2) (1 / 4) (1 / 4) 0 4 < 2 ^ 10 := by
    simp only [P, ckksTanhErr, ckksScaledSigmoidErr, ckksExpErr, repeatSquareErr, expBaseErr,
      ckksInvErr, ckksInvLoopErr, linCombErr, mulRescaleErr, rescaleNoise, rescaleNoiseOfBound,
      expApprox, unitParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [show ∏ i : Fin (1 + 1), (1 + (1 / 4 : ℝ) ^ (2 ^ i.val)) = 85 / 64 from wit_prod_two]
    norm_num
  have hEu := wit_silu_err_lt
  have hM_s : |(1 / 2 : ℝ)| * ∏ i : Fin 2, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val)) ≤ 1 := by
    rw [wit_prod_two]
    norm_num
  have hds := decrypt_ckksSigmoid_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0) P
    (fun _ => unitRlk_valid 28 20) (1 / 2) (unitCt 28 20 7 (1 / 4)) _ (fun _ => 1 / 4)
    (B := 1 / 4) (M_y := 1 / 4) (fun _ => phase_encrypt _ _ _ _) (fun _ _ => by norm_num)
    (fun _ => norm_unitCt_err_le 28 20 7 _) (fun _ _ => by norm_num [expApprox])
    (unit_sig_nowrap (by linarith) hEs) j0 (by norm_num)
  have hdt := decrypt_ckksTanh_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0) P
    (fun _ => unitRlk_valid 28 20) (1 / 2) (unitCt 28 20 7 (1 / 4)) _ (fun _ => 1 / 4)
    (B := 1 / 4) (M_y := 1 / 4) (fun _ => phase_encrypt _ _ _ _) (fun _ _ => by norm_num)
    (fun _ => norm_unitCt_err_le 28 20 7 _) (fun _ _ => by norm_num [expApprox])
    (unit_sig_nowrap (by linarith) hEt) j0 (by norm_num)
  have hdu := decrypt_ckksSilu_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0) P
    (unitRlk_valid 28 20) (1 / 2) (unitCt 28 20 8 (1 / 4)) _ (fun _ => 1 / 4)
    (B := 1 / 4) (M_y := 1 / 4) (phase_encrypt _ _ _ _) (fun _ => by norm_num)
    (norm_unitCt_err_le 28 20 8 _) (fun _ _ => by norm_num [expApprox])
    (unit_sig_nowrap (by linarith) hEu) j0 (by norm_num)
  have ht1 : Real.exp (-(1 / 4)) * (1 / 4) ^ 2 / 4 /
      ((1 + expApprox 2 (-(1 / 4))) * (1 + Real.exp (-(1 / 4)))) < 1 / 100 :=
    (exp_neg_term_le (u := 1 / 4) (d := 1 + expApprox 2 (-(1 / 4))) (by norm_num)
      (by norm_num [expApprox])).trans_lt (by norm_num [expApprox])
  have ht2 : Real.exp (-(2 * (1 / 4))) * (2 * (1 / 4)) ^ 2 / 4 /
      ((1 + expApprox 2 (-(2 * (1 / 4)))) * (1 + Real.exp (-(2 * (1 / 4))))) < 1 / 45 :=
    (exp_neg_term_le (u := 2 * (1 / 4)) (d := 1 + expApprox 2 (-(2 * (1 / 4)))) (by norm_num)
      (by norm_num [expApprox])).trans_lt (by norm_num [expApprox])
  have ha1 : |1 - (1 / 2) * (1 + expApprox 2 (-(1 / 4)))| ^ (2 ^ 2) /
      (1 + expApprox 2 (-(1 / 4))) < 1 / 1000 := by norm_num [expApprox]
  have ha2 : |1 - (1 / 2) * (1 + expApprox 2 (-(2 * (1 / 4))))| ^ (2 ^ 2) /
      (1 + expApprox 2 (-(2 * (1 / 4)))) < 2 / 1000 := by norm_num [expApprox]
  have hΔ : P.Δ 0 = 2 ^ 20 := rfl
  rw [hΔ] at hds hdt hdu
  exact ⟨hds.trans_lt (by linarith), hdt.trans_lt (by linarith),
    hdu.trans_lt (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith)⟩

-- `ckksSigmoid` and `ckksTanh` `r_exp = 0, r_inv = 0` boundary: universally quantified over
-- arbitrary `rlk`, `s_key`, and `ct_x` (at `c = 1 / 2`, `x = 0`).
private example (rlk : (k : ℕ) →
      KeySwitchKey (2 ^ 1) ((unitParams 28 20).q k) ((unitParams 28 20).ksLen k))
    (s_key : Negacyclic ℤ (2 ^ 1)) (ct_x : Ciphertext (2 ^ 1) ((unitParams 28 20).q 3))
    (j : Fin (2 ^ 1 / 2)) :
    let P := unitParams 28 20
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
        (ckksSigmoid P rlk 0 0 (1 / 2) 0 ct_x) j - (Real.sigmoid 0 : ℂ)‖ ≤
      (1 / 2) / P.Δ 0 ∧
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
        (ckksTanh P rlk 0 0 (1 / 2) 0 ct_x) j - (Real.tanh 0 : ℂ)‖ ≤
      1 / P.Δ 0 := by
  intro P
  have hds := decrypt_ckksSigmoid_error_le (r_exp := 0) (r_inv := 0) (ℓ := 0) P
    (s_key := s_key) (rlk := rlk) (fun h => absurd rfl h) (1 / 2) ct_x 0 (fun _ => 0)
    (B := 0) (M_y := 0) (E_in := 0) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp only [P, ckksSigmoidErr, ckksScaledSigmoidErr, Finset.univ_eq_empty, Finset.prod_empty,
        unitParams]
      norm_num) j (by norm_num)
  have hdt := decrypt_ckksTanh_error_le (r_exp := 0) (r_inv := 0) (ℓ := 0) P
    (s_key := s_key) (rlk := rlk) (fun h => absurd rfl h) (1 / 2) ct_x 0 (fun _ => 0)
    (B := 0) (M_y := 0) (E_in := 0) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp only [P, ckksTanhErr, ckksScaledSigmoidErr, Finset.univ_eq_empty, Finset.prod_empty,
        unitParams]
      norm_num) j (by norm_num)
  refine ⟨hds.trans_eq ?_, hdt.trans_eq ?_⟩
  · simp only [ckksSigmoidErr, ckksScaledSigmoidErr, expApprox]
    norm_num
  · simp only [ckksTanhErr, ckksScaledSigmoidErr, expApprox]
    norm_num

-- Single-slot rotation-free `ckksRmsNorm` (`ε = 1 / 4`, `s = 1`) and `ckksLayerNorm` (`ε = 1`,
-- `s = 1`, where `layerNorm 1 x j0 = 0`), universally quantified over empty `Fin (1 - 1)` rotKeys.
private example
    (rk4 : Fin (1 - 1) → KeySwitchKey (2 ^ 1)
      ((unitParams 40 30).q 4) ((unitParams 40 30).ksLen 4))
    (rk6 : Fin (1 - 1) → KeySwitchKey (2 ^ 1)
      ((unitParams 40 30).q 6) ((unitParams 40 30).ksLen 6)) :
    let P := unitParams 40 30
    let x : Fin (2 ^ 1 / 2) → ℝ := fun _ => 1
    let j0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) unitKey)
        (ckksRmsNorm P (unitRlk 40 30) 1 0 rk4 1 (1 / 4) (unitCt 40 30 5 1)) j0 -
      (rmsNorm (1 / 4) x j0 : ℂ)‖ < 1 / 10 ∧
    layerNorm 1 x j0 = 0 ∧
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) unitKey)
        (ckksLayerNorm P (unitRlk 40 30) 1 0 rk6 rk4 1 1 (unitCt 40 30 6 1)) j0 - 0‖ < 1 / 10 := by
  intro P x j0
  have hms : (∑ i : Fin (2 ^ 1 / 2), x i ^ 2) / (2 ^ 1 / 2 : ℕ) + (1 / 4 : ℝ) = 5 / 4 := by
    simp only [x, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    norm_num
  have hvar : (∑ i : Fin (2 ^ 1 / 2),
      (x i - (∑ k : Fin (2 ^ 1 / 2), x k) / (2 ^ 1 / 2 : ℕ)) ^ 2) / (2 ^ 1 / 2 : ℕ) + 1 =
      (1 : ℝ) := by
    simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hln0 : layerNorm 1 x j0 = 0 := by
    simp only [layerNorm, rmsNorm, x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_num
  have he_rms : ckksRmsNormErr P 1 0 1 1 1 (1 / 4) 4 < 2 ^ 20 := by
    simp only [ckksRmsNormErr, ckksInvSqrtErr, ckksWilkesLoopErr, ckksTotalSumsErr, dropLevelsErr,
      dropErr, linCombErr, mulRescaleErr, rescaleNoise, Fin.sum_univ_one, Matrix.cons_val_zero,
      P, unitParams, Real.sqrt_one]
    norm_num
  have he_ln : ckksLayerNormErr P 1 0 1 1 1 0 4 < 2 ^ 20 := by
    simp only [ckksLayerNormErr, ckksRmsNormErr, ckksInvSqrtErr, ckksWilkesLoopErr,
      ckksTotalSumsErr, dropLevelsErr, dropErr, linCombErr, mulRescaleErr, rescaleNoise,
      Fin.sum_univ_one, Matrix.cons_val_zero, P, unitParams, Real.sqrt_one]
    norm_num
  have hdelta : (2 : ℝ) ^ 20 / P.Δ 0 < 1 / 100 := by
    rw [show P.Δ 0 = 2 ^ 30 from rfl]
    norm_num
  have h1 := decrypt_ckksRmsNorm_error_le P (r := 1) (ℓ := 0) (unitRlk_valid 40 30) rk4
    (fun i => i.elim0) (fun _ i => i.elim0) (fun _ i => i.elim0) 1 (1 / 4) (unitCt 40 30 5 1) _ x
    (B := 1) (c_lo := 1) (M_b := 1 / 4) (E_in := 4) (by norm_num) (fun _ => by norm_num [x])
    (fun h => absurd h (by decide)) (by norm_num) (fun _ => hms ▸ by norm_num)
    (fun _ => hms ▸ by norm_num) (fun _ => hms ▸ by norm_num) (phase_encrypt _ _ _ _)
    (norm_unitCt_err_le 40 30 5 1)
    (by
      rw [show P.Δ 0 = 2 ^ 30 from rfl, show P.q 0 = 2 ^ 40 from rfl, Real.sqrt_one]
      linarith [show (2 : ℝ) ^ 30 * (1 * (1 * (if (1 : ℕ) = 0 then 1 else 1⁻¹))) +
        2 ^ 20 < ((2 ^ 40 : ℕ) : ℝ) / 2 by norm_num]) j0
  have h2 := decrypt_ckksLayerNorm_error_le P (r := 1) (ℓ := 0) (unitRlk_valid 40 30) rk6
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) rk4 (fun i => i.elim0)
    (fun _ i => i.elim0) (fun _ i => i.elim0) 1 1 (unitCt 40 30 6 1) _ x (B := 1) (c_lo := 1)
    (M_b := 0) (E_in := 4) (by norm_num) (fun _ => by norm_num [x]) (fun h => absurd h (by decide))
    (by norm_num) (fun _ => hvar ▸ by norm_num) (fun _ => hvar ▸ by norm_num)
    (fun _ => hvar ▸ by norm_num) (phase_encrypt _ _ _ _) (norm_unitCt_err_le 40 30 6 1)
    (by
      rw [show P.Δ 0 = 2 ^ 30 from rfl, show P.q 0 = 2 ^ 40 from rfl, Real.sqrt_one]
      linarith [show (2 : ℝ) ^ 30 * (2 * 1 * (1 * (if (1 : ℕ) = 0 then 1 else 1⁻¹))) +
        2 ^ 20 < ((2 ^ 40 : ℕ) : ℝ) / 2 by norm_num]) j0
  have hr_le : |rmsNorm (1 / 4) x j0| ≤ 1 := by
    rw [rmsNorm, hms, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity)]
    simpa only [x, abs_one, one_mul] using Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 5 / 4)
  rw [hms] at h1
  rw [hvar, hln0, Complex.ofReal_zero] at h2
  exact ⟨by linarith [div_lt_div_of_pos_right he_rms (P.Δ_pos 0)], hln0,
    by linarith [div_lt_div_of_pos_right he_ln (P.Δ_pos 0)]⟩

end UnitSlotApproxWitnesses

section MultiKeyMatMulWitnesses

open Cslib.Crypto.RLWE.MultiKey
open Cslib.Probability
open scoped NNReal

private noncomputable def witMKParams (m : ℕ) : LeveledParams m where
  q k := 2 ^ (50 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hq : ((2 ^ (50 + 30 * (k + 1)) : ℕ) : ℝ) =
        ((2 ^ (50 + 30 * k) : ℕ) : ℝ) * (2 : ℝ) ^ 30 := by
      rw [show 50 + 30 * (k + 1) = (50 + 30 * k) + 30 by omega, pow_add]
      push_cast
      norm_num
    rw [hq]
    field_simp [show ((2 ^ (50 + 30 * k) : ℕ) : ℝ) ≠ 0 by positivity]
  b := 1
  ksLen k := 50 + 30 * k
  q_le_gadget k := by simp
  kskBound := 1
  secretBound := 1
  freshBound := 12

private theorem witMKParams_q_div (m k : ℕ) :
    ((witMKParams m).q k : ℝ) / ((witMKParams m).q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 30 := by
  have h := (witMKParams m).scale_step k
  simp only [witMKParams] at h ⊢
  linarith

private def witMKKeys {m : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (s : Fin 2 → Negacyclic ℤ (2 ^ m)) (a : Fin (P.ksLen (ℓ + 1)) →
      Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
    (a' : Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
    (mask_top : Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))
    (mask_mid : Negacyclic (ZMod (P.q (ℓ + 2))) (2 ^ m))
    (r_aux e_ksk : Fin 2 → Negacyclic ℤ (2 ^ m)) : MKMatMulKeys 2 P ℓ where
  rotTop k p := kskEncrypt P.b (castPoly (s p))
    (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (s p)))
    (fun _ => mask_top) (fun _ => e_ksk p)
  rotMid k p := kskEncrypt P.b (castPoly (s p))
    (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (s p)))
    (fun _ => mask_mid) (fun _ => e_ksk p)
  a' := a'
  rks p :=
    { bVec := fun k => ((kskEncrypt P.b (castPoly (s p)) 0 a fun _ => e_ksk p).entries k).body
      dVec := fun k => ((kskEncrypt P.b (castPoly (r_aux p)) (castPoly (s p)) a
        fun _ => e_ksk p).entries k).body
      fVec := fun k => ((kskEncrypt P.b (castPoly (s p)) (castPoly (r_aux p)) a'
        fun _ => e_ksk p).entries k).body }

private theorem validMKMatMulKeys_wit {m r B_e : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Fin 2 → Negacyclic ℤ (2 ^ m))
    (a a' : Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
    (mask_top : Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))
    (mask_mid : Negacyclic (ZMod (P.q (ℓ + 2))) (2 ^ m))
    (r_aux e_ksk : Fin 2 → Negacyclic ℤ (2 ^ m))
    (hs : ∀ p i, |(s p).coeffs i| ≤ P.secretBound)
    (hr_bd : ∀ p i, |(r_aux p).coeffs i| ≤ (1 : ℕ))
    (he : ∀ p i, |(e_ksk p).coeffs i| ≤ B_e) (he_ksk : B_e ≤ P.kskBound) :
    ValidMKMatMulKeys P ℓ hr s (witMKKeys P ℓ s a a' mask_top mask_mid r_aux e_ksk)
      1 B_e B_e B_e where
  secret_le _ := hs
  rotTop_valid _ _ _ p := ⟨fun _ => e_ksk p, isKSK_kskEncrypt _ _ _ _ _,
    fun _ i => (he p i).trans (by exact_mod_cast he_ksk)⟩
  rotMid_valid _ _ _ p := ⟨fun _ => e_ksk p, isKSK_kskEncrypt _ _ _ _ _,
    fun _ i => (he p i).trans (by exact_mod_cast he_ksk)⟩
  relin_valid _ := ⟨a, r_aux, fun p _ => e_ksk p, fun p _ => e_ksk p, fun p _ => e_ksk p,
    fun p => by
      dsimp only [witMKKeys, IsMKRelinKey]
      refine ⟨?_, ?_, ?_⟩ <;>
        simpa only [kskEncrypt, Nat.cast_one, one_smul] using isKSK_kskEncrypt _ _ _ _ _,
    hr_bd, fun p _ => he p, fun p _ => he p, fun p _ => he p⟩

private def witMKS (m : ℕ) : Fin 2 → Negacyclic ℤ (2 ^ m) := ![1, -1]

private def witMKMask (m q : ℕ) : Fin 2 → Negacyclic (ZMod q) (2 ^ m) :=
  ![Negacyclic.ofCoeffs fun i => (i.val + 3 : ZMod q),
    Negacyclic.ofCoeffs fun i => (2 * i.val + 5 : ZMod q)]

private theorem abs_witMKOne_le {m : ℕ} (p : Fin 2) (i : Fin (2 ^ m)) :
    |(witMKS m p).coeffs i| ≤ (1 : ℕ) := by
  fin_cases p
  · by_cases hi : i.val = 0 <;> simp [witMKS, Negacyclic.coeffs_one, hi]
  · by_cases hi : i.val = 0 <;> simp [witMKS, Negacyclic.coeffs_neg, Negacyclic.coeffs_one, hi]

private theorem witEncodeAdd_err_le {m r : ℕ} (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2)
    (Δ : ℝ) (M : Matrix (Fin r) (Fin r) ℂ) (p : Fin 2) {E : ℝ}
    (hE : ((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * 1 ≤ E) (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero)
      (encode hm Δ (matToVec M ∘ (finCongr hr).symm) + witMKS m p) j -
      (Δ : ℂ) * matToVec M ((finCongr hr).symm j)‖ ≤ E :=
  (norm_embedInt_encode_add_sub_le_of_coeff_le hm Δ _ (witMKS m p) (B := 1)
    (fun i => by exact_mod_cast abs_witMKOne_le p i) j).trans hE

-- W1: 2-party `2 × 2` (`m = 3, d = 8, r = 2`) non-commuting multi-key CKKS matrix multiplication
-- (`A * B ≠ B * A`) with distinct nonzero secrets, nonzero masks and errors: proves `< 1 / 10`
-- decryption error against `A * B` and `Q = 1` proper-coalition smudging `CloseTo` distance `< 1`.
private example :
    let P := witMKParams 3
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![1, 1]]
    let s := witMKS 3
    let e := witMKS 3
    let ct_A : MKCiphertext 2 (2 ^ 3) (P.q 3) :=
      ⟨witMKMask 3 (P.q 3), castPoly (encode (m := 3) (by decide) (P.Δ 3)
        (matToVec A ∘ (finCongr hr).symm) + e 0) + ∑ p, witMKMask 3 (P.q 3) p * castPoly (s p)⟩
    let ct_B : MKCiphertext 2 (2 ^ 3) (P.q 3) :=
      ⟨witMKMask 3 (P.q 3), castPoly (encode (m := 3) (by decide) (P.Δ 3)
        (matToVec B ∘ (finCongr hr).symm) + e 1) + ∑ p, witMKMask 3 (P.q 3) p * castPoly (s p)⟩
    let keys := witMKKeys P 0 s (fun _ => 1) (fun _ => 2) (witMKMask 3 _ 0) (witMKMask 3 _ 1) s e
    let diags := encodeMatMulDiags (m := 3) (by decide) P 0 hr
    let ct_C := mkMatMul P 0 hr keys diags ct_A ct_B
    let ε : ℝ≥0 := (((2 ^ 3 * 1537041 : ℕ) : ℝ≥0) / (2 * 2 ^ 24 + 1 : ℝ≥0) : ℝ≥0)
    A * B ≠ B * A ∧ s 0 ≠ s 1 ∧ ε < 1 ∧
      (∀ i j : Fin 2, ‖mkCKKSDecrypt (pow_ne_zero 3 two_ne_zero) (P.Δ 0) ct_C
        (fun p => mkPartial 1 ct_C p (castPoly (s p)) (e p))
        (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖ < 1 / 10) ∧
      CloseTo (mkMultiCombineReal 1 (2 ^ 24) (fun _ : Fin 1 => ct_C)
          (fun p => castPoly (s p)) {0})
        (mkMultiCombineSim 1 (2 ^ 24) (fun _ : Fin 1 => castPoly (encode (m := 3) (by decide)
          (P.Δ 0) fun idx => matToVec (A * B) ((finCongr hr).symm idx))) {0}) ε := by
  intro P hr A B s e ct_A ct_B keys diags ct_C ε
  have hnc : A * B ≠ B * A := fun heq => by
    have h00 := congrFun (congrFun heq 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num [A, B] at h00
  have hne : s 0 ≠ s 1 := fun h => by
    simpa [s, witMKS, Negacyclic.coeffs_neg, Negacyclic.coeffs_one] using
      congrFun (congrArg Negacyclic.coeffs h) 0
  have hMA : ∀ i j : Fin 2, ‖A i j‖ ≤ (1 : ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hMB : ∀ i j : Fin 2, ‖B i j‖ ≤ (1 : ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hMAB : ∀ i j : Fin 2, ‖(A * B) i j‖ ≤ (2 : ℝ) := fun i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hE_bd : mkMatMulErr 2 P 0 2 (2 ^ 30 + 4) 1 1 1 1 1 1 12 12 4 ≤ 1537037 := by
    dsimp only [mkMatMulErr, mkSparseDiagLinearRescaleErr, mkCKKSMulRescaleErr,
      mkAutomorphNoiseBound, mkRelinNoiseBound, mkRescaleNoise]
    rw [witMKParams_q_div 3 2, witMKParams_q_div 3 1, witMKParams_q_div 3 0]
    simp only [P, witMKParams]
    norm_num
  have hkeys := validMKMatMulKeys_wit P 0 hr s (fun _ => 1) (fun _ => 2)
    (witMKMask 3 _ 0) (witMKMask 3 _ 1) s e abs_witMKOne_le abs_witMKOne_le abs_witMKOne_le le_rfl
  have hdiags : ValidMatMulDiags P 0 hr 4 diags := by
    convert validMatMulDiags_encodeMatMulDiags (m := 3) (by decide) P 0 hr using 1
    norm_num
  have hdbd : MatMulDiagsBound hr (2 ^ 30 + 4) diags :=
    matMulDiagsBound_encodeMatMulDiags (m := 3) (by decide) P 0 hr
      (fun _ => by norm_num [P, witMKParams]) (fun _ => by norm_num [P, witMKParams])
  have hEA := witEncodeAdd_err_le (by decide) hr (P.Δ 3) A 0 (E := 12) (by norm_num)
  have hEB := witEncodeAdd_err_le (by decide) hr (P.Δ 3) B 1 (E := 12) (by norm_num)
  have hdec (i j : Fin 2) : ‖mkCKKSDecrypt (pow_ne_zero 3 two_ne_zero) (P.Δ 0) ct_C
      (fun p => mkPartial 1 ct_C p (castPoly (s p)) (e p))
      (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖ < 1 / 10 :=
    (mkCKKSDecrypt_matMul_error_le (M_A := 1) (M_B := 1) (M_AB := 2) (E_A := 12) (E_B := 12)
      P 0 hr s keys diags hkeys hdiags (fun _ => hdbd) ct_A ct_B _ _ A B e
      (fun _ => add_sub_cancel_right _ _) (fun _ => add_sub_cancel_right _ _) hMA hMB hMAB hEA hEB
      abs_witMKOne_le (fun _ => by
        rw [show (P.q 0 : ℝ) / 2 = 2 ^ 49 by
          simp only [P, witMKParams]
          norm_num, show P.Δ 0 = 2 ^ 30 from rfl]
        exact (add_le_add (add_le_add le_rfl hE_bd) le_rfl).trans_lt (by norm_num)) i j).trans_lt
      (by rw [show P.Δ 0 = 2 ^ 30 from rfl, div_lt_iff₀ (by positivity)]
          exact (add_le_add hE_bd le_rfl).trans_lt (by norm_num))
  have hcl := mkMatMul_multiCombine_closeTo_of_ne_univ (m := 3) (Q := 1) (B_sm := 2 ^ 24)
    (by decide) P 0 hr s keys diags (fun _ => hkeys) (fun _ => hdiags) (fun _ _ => hdbd)
    (fun _ => ct_A) (fun _ => ct_B) _ _ (fun _ => A) (fun _ => B) (fun _ => 1) (fun _ => 1)
    (fun _ => 12) (fun _ => 12) (fun _ => 1537041) (fun _ => add_sub_cancel_right _ _)
    (fun _ => add_sub_cancel_right _ _) (fun _ => hMA) (fun _ => hMB) (fun _ => hEA)
    (fun _ => hEB) (fun _ => by
      rw [show ((2 ^ 3 : ℕ) : ℝ) / 2 = 4 by norm_num]
      exact (add_le_add le_rfl hE_bd).trans (by norm_num)) {0} (fun _ => by decide)
  rw [Fin.sum_univ_one] at hcl
  exact ⟨hnc, hne, by norm_num [ε], hdec, hcl.mono (le_of_eq (by
    dsimp only [ε]
    norm_num))⟩

-- W2a: Boundary checks — `r = 1` (`m = 1`) rotation-free multiplication with `B_diag := 0` and
-- arbitrary unused rotation keys (`< 1 / 10`), and `Q = 0` empty-query smudging (`C = Finset.univ`,
-- distance `0`).
private example
    (badTop : Fin (2 ^ 1 / 2) → Fin 2 → KeySwitchKey (2 ^ 1) ((witMKParams 1).q 3)
      ((witMKParams 1).ksLen 3))
    (badMid : Fin (2 ^ 1 / 2) → Fin 2 → KeySwitchKey (2 ^ 1) ((witMKParams 1).q 2)
      ((witMKParams 1).ksLen 2)) :
    let P := witMKParams 1
    let hr : 1 * 1 = 2 ^ 1 / 2 := rfl
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 3
    let B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 2
    let s := witMKS 1
    let e := witMKS 1
    let good := witMKKeys P 0 s (fun _ => 1) (fun _ => 2) 0 0 s e
    let keys : MKMatMulKeys 2 P 0 := ⟨badTop, badMid, good.a', good.rks⟩
    let diags := encodeMatMulDiags (m := 1) (by decide) P 0 hr
    let ct_A : MKCiphertext 2 (2 ^ 1) (P.q 3) :=
      ⟨witMKMask 1 (P.q 3), castPoly (encode (m := 1) (by decide) (P.Δ 3)
        (matToVec A ∘ (finCongr hr).symm) + e 0) + ∑ p, witMKMask 1 (P.q 3) p * castPoly (s p)⟩
    let ct_B : MKCiphertext 2 (2 ^ 1) (P.q 3) :=
      ⟨witMKMask 1 (P.q 3), castPoly (encode (m := 1) (by decide) (P.Δ 3)
        (matToVec B ∘ (finCongr hr).symm) + e 1) + ∑ p, witMKMask 1 (P.q 3) p * castPoly (s p)⟩
    let ct_C := mkMatMul P 0 hr keys diags ct_A ct_B
    (‖mkCKKSDecrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) ct_C
        (fun p => mkPartial 1 ct_C p (castPoly (s p)) (e p))
        (finCongr hr (finProdFinEquiv (0, 0))) - (A * B) 0 0‖ < 1 / 10) ∧
      CloseTo (mkMultiCombineReal 1 0 (fun q : Fin 0 => mkMatMul P 0 hr keys diags
          (Fin.elim0 q) (Fin.elim0 q)) (fun p => castPoly (s p)) Finset.univ)
        (mkMultiCombineSim 1 0 (fun _ : Fin 0 => castPoly (encode (m := 1) (by decide) (P.Δ 0)
          fun idx => matToVec (A * B) ((finCongr hr).symm idx))) Finset.univ) 0 := by
  intro P hr A B s e good keys diags ct_A ct_B ct_C
  have hrot_vac : ∀ k ∈ castDiags hr (sigmaDiags 1 ∪ tauDiags 1), k.val ≠ 0 → False := by
    intro k hk hkz
    simp only [castDiags, sigmaDiags, tauDiags, Finset.mem_map, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, Equiv.coe_toEmbedding] at hk
    obtain ⟨x, _, rfl⟩ := hk
    exact hkz (Nat.lt_one_iff.mp x.isLt)
  have hkeys : ValidMKMatMulKeys P 0 hr s keys 1 1 1 1 :=
    ⟨fun _ => abs_witMKOne_le, fun k hk hkz => (hrot_vac k hk hkz).elim,
      fun k hk hkz => (hrot_vac k hk hkz).elim,
      (validMKMatMulKeys_wit P 0 hr s (fun _ => 1) (fun _ => 2) 0 0 s e
        abs_witMKOne_le abs_witMKOne_le abs_witMKOne_le le_rfl).relin_valid⟩
  have hdiags : ValidMatMulDiags P 0 hr 1 diags := by
    convert validMatMulDiags_encodeMatMulDiags (m := 1) (by decide) P 0 hr using 1
    norm_num
  have hdbd : MatMulDiagsBound hr 0 diags :=
    matMulDiagsBound_encodeMatMulDiags (m := 1) (by decide) P 0 hr
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hE_bd : mkMatMulErr 2 P 0 1 0 1 1 1 1 3 2 3 3 1 ≤ 95 := by
    dsimp only [mkMatMulErr, mkSparseDiagLinearRescaleErr, mkCKKSMulRescaleErr,
      mkAutomorphNoiseBound, mkRelinNoiseBound, mkRescaleNoise]
    rw [witMKParams_q_div 1 2, witMKParams_q_div 1 1, witMKParams_q_div 1 0]
    simp only [P, witMKParams]
    norm_num
  have h1 : ‖mkCKKSDecrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) ct_C
      (fun p => mkPartial 1 ct_C p (castPoly (s p)) (e p))
      (finCongr hr (finProdFinEquiv (0, 0))) - (A * B) 0 0‖ < 1 / 10 :=
    (mkCKKSDecrypt_matMul_error_le (M_A := 3) (M_B := 2) (M_AB := 6) (E_A := 3) (E_B := 3)
      P 0 hr s keys diags hkeys hdiags (fun _ => hdbd) ct_A ct_B
      (encode (m := 1) (by decide) (P.Δ 3) (matToVec A ∘ (finCongr hr).symm) + e 0)
      (encode (m := 1) (by decide) (P.Δ 3) (matToVec B ∘ (finCongr hr).symm) + e 1)
      A B e (fun _ => add_sub_cancel_right _ _) (fun _ => add_sub_cancel_right _ _)
      (fun _ _ => by simp [A]) (fun _ _ => by simp [B])
      (fun _ _ => by
        rw [Matrix.mul_apply, Fin.sum_univ_one]
        norm_num [A, B])
      (witEncodeAdd_err_le (by decide) hr (P.Δ 3) A 0 (E := 3) (by norm_num))
      (witEncodeAdd_err_le (by decide) hr (P.Δ 3) B 1 (E := 3) (by norm_num)) abs_witMKOne_le
      (fun _ => by
        rw [show (P.q 0 : ℝ) / 2 = 2 ^ 49 by
          simp only [P, witMKParams]
          norm_num, show P.Δ 0 = 2 ^ 30 from rfl]
        exact (add_le_add (add_le_add le_rfl hE_bd) le_rfl).trans_lt (by norm_num))
      0 0).trans_lt (by
        rw [show P.Δ 0 = 2 ^ 30 from rfl, div_lt_iff₀ (by positivity)]
        exact (add_le_add hE_bd le_rfl).trans_lt (by norm_num))
  have hq0 := mkMatMul_multiCombine_closeTo_of_ne_univ (n := 2) (m := 1) (r := 1) (Q := 0)
    (B_diag := 0) (B_r := 0) (B_b := 0) (B_d := 0) (B_f := 0) (B_sm := 0) (ε_diag := 0)
    (by decide) P 0 hr s keys diags (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun q => Fin.elim0 q) (fun q => Fin.elim0 q) (fun q => q.elim0)
    (fun q => q.elim0) (fun _ => A) (fun _ => B) (fun q => q.elim0) (fun q => q.elim0)
    (fun q => q.elim0) (fun q => q.elim0) (fun q => q.elim0) (fun q => q.elim0)
    (fun q => q.elim0) (fun q => q.elim0) (fun q => q.elim0) (fun q => q.elim0)
    (fun q => q.elim0) (fun q => q.elim0) Finset.univ (fun h => (h rfl).elim)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.coe_zero] at hq0
  exact ⟨h1, hq0⟩

end MultiKeyMatMulWitnesses

section MaxSortNoiseWitnesses

open Cslib.ForMathlib Polynomial.Chebyshev ProbabilityTheory
open scoped NNReal

private noncomputable def maxSortWitParams : LeveledParams 2 where
  q k := 2 ^ (50 + 40 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 40
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (50 + 40 * (k + 1)) = (2 : ℝ) ^ (50 + 40 * k) * (2 : ℝ) ^ 40 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 20
  ksLen k := 3 + 2 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 6
  secretBound := 6
  freshBound := 6

private def witCoin (b : Bool) : ℤ := if b then 1 else -1

private noncomputable def witMaxSortCoinLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => Cslib.Probability.PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)

private theorem witCoin_subgaussian :
    HasSubgaussianMGF (fun y : Bool => (witCoin y : ℝ)) (1 ^ 2)
      (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure := by
  simpa only [witCoin] using Cslib.Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem witMaxSortCoinLaw_coeff_supp_le :
    witMaxSortCoinLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (6 : ℤ)} ≤ 0 := by
  rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff]
  refine Set.disjoint_left.mpr fun e he hbad => hbad fun i => ?_
  rw [witMaxSortCoinLaw, PMF.support_map] at he
  rcases he with ⟨ω, _, rfl⟩
  simp only [witCoin]
  cases ω i <;> norm_num

private theorem witMaxSortCoinLaw_embed_supp_le :
    witMaxSortCoinLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ 2 / 2), ‖embedInt (pow_ne_zero 2 two_ne_zero) e j‖ ≤ 24} ≤ 0 := by
  rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff]
  refine Set.disjoint_left.mpr fun e he hbad => hbad fun j => ?_
  rw [witMaxSortCoinLaw, PMF.support_map] at he
  rcases he with ⟨ω, _, rfl⟩
  refine (norm_embedInt_le (pow_ne_zero 2 two_ne_zero) _ (B := 6) (fun i => ?_) j).trans
    (by norm_num)
  simp only [witCoin]
  cases ω i <;> norm_num

private theorem witExpNeg24_le :
    Real.toNNReal (2 * Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) ≤
      Real.toNNReal (2 * (1 / 2 : ℝ) ^ 24) :=
  Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_half_pow 24 (by norm_num)) (by norm_num))

private theorem witCoin_tail_lt_one (k : ℕ) (h : (k : ℝ) * (2 * (1 / 2 : ℝ) ^ 24) < 1) :
    (k : ℝ≥0) * Real.toNNReal (2 * Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) <
      1 := by
  refine (mul_le_mul_of_nonneg_left witExpNeg24_le (Nat.cast_nonneg _)).trans_lt ?_
  refine NNReal.coe_lt_coe.mp ?_
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ 24)]
  exact h

private noncomputable def msCfg : Pow2ErrCfg 2 where
  P := maxSortWitParams
  a := 50
  s := 40
  maxℓ := 25
  rn := 50
  Emax := 2 ^ 26
  hq _ := rfl
  hΔ _ := rfl
  hrn_eq := by
    simp only [rescaleNoise, rescaleNoiseOfBound, maxSortWitParams]
    norm_num
  hrn0 := by norm_num
  hks ℓ' hℓ' := by
    simp only [maxSortWitParams]
    have h1 : 3 + 2 * (ℓ' + 1) ≤ 55 := by omega
    have h2 : ((3 + 2 * (ℓ' + 1) : ℕ) : ℝ) ≤ 55 := by exact_mod_cast h1
    push_cast at h2
    norm_num
    linarith
  hEmax_half := by norm_num
  hEmax := by norm_num
  hcap_b := by norm_num
  hrn_cap := by norm_num
  hs30 := by decide

private theorem ms_sign_step_le {ℓ : ℕ} (hℓ : ℓ ≤ 23) {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 2 ^ 22) :
    0 ≤ ckksChebBSGSErr maxSortWitParams 1 1 ℓ E signStepCoeffs ∧
      ckksChebBSGSErr maxSortWitParams 1 1 ℓ E signStepCoeffs ≤ (885 / 100) * E + 500 :=
  pow2_sign_step_le msCfg (by
    change ℓ + 2 ≤ 25
    omega) hE0 (by
    norm_num [msCfg]
    linarith) (by norm_num [msCfg])

private theorem ms_reluErr_one_le {ℓ : ℕ} (hℓ : ℓ ≤ 19) {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 2 ^ 22) :
    0 ≤ ckksReluErr maxSortWitParams 1 ℓ E ∧ ckksReluErr maxSortWitParams 1 ℓ E ≤ 63 * E + 4500 :=
  pow2_reluErr_one_le msCfg (cS0 := 500) (cC0 := 450) (by
    change ℓ + 6 ≤ 25
    omega) hE0 (by
    norm_num [msCfg]
    linarith) (by norm_num [msCfg]) (by norm_num [msCfg]) (by
    norm_num [msCfg]
    linarith) (by
    norm_num [msCfg]
    linarith) (by norm_num [msCfg])

private theorem ms_csErr_one_le {ℓ : ℕ} (hℓ : ℓ ≤ 19) {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 2 ^ 21) :
    0 ≤ ckksCompareSwapErr maxSortWitParams 1 ℓ E E ∧
      ckksCompareSwapErr maxSortWitParams 1 ℓ E E ≤ 127 * E + 5000 :=
  pow2_csErr_one_le msCfg (cS0 := 500) (cC0 := 450) (cR0 := 4500) (by
    change ℓ + 6 ≤ 25
    omega) hE0 (by
    norm_num [msCfg]
    linarith) (by norm_num [msCfg]) (by norm_num [msCfg]) (by
    norm_num [msCfg]
    linarith) (by
    norm_num [msCfg]
    linarith) (by norm_num [msCfg]) (by norm_num [msCfg])

private theorem ms_absErr_two_le : ckksAbsErr maxSortWitParams 2 0 26 < 2 ^ 16 := by
  have hs1 := ms_sign_step_le (ℓ := 4) (by decide) (by norm_num : (0 : ℝ) ≤ 26) (by norm_num)
  have hs2 := ms_sign_step_le (ℓ := 1) (by decide) hs1.1 (by linarith [hs1.2])
  have hdl := pow2_dropLevelsErr_le msCfg (ℓ := 1) 6 zero_le_one (by norm_num : (0 : ℝ) ≤ 26)
    (by norm_num [msCfg])
  have hm := pow2_mulRescaleErr_le msCfg (ℓ := 0) (by decide) zero_le_one zero_le_one hdl.1 hs2.1
  have hprod : dropLevelsErr maxSortWitParams 1 6 1 26 *
      ckksChebBSGSErr maxSortWitParams 1 1 1
        (ckksChebBSGSErr maxSortWitParams 1 1 4 26 signStepCoeffs) signStepCoeffs ≤
      dropLevelsErr maxSortWitParams 1 6 1 26 * 2 ^ 16 :=
    mul_le_mul_of_nonneg_left (by linarith [hs2.2, hs1.2]) hdl.1
  simp only [ckksAbsErr, ckksIterSignErr, Nat.reduceAdd, Nat.reduceMul]
  norm_num [msCfg] at hdl hm hprod ⊢
  linarith [hm.2, hs2.2, hs1.2, hdl.2, hprod]

private theorem ms_tmErr_two_le : ckksTournamentMaxErr maxSortWitParams 1 0 2 26 < 2 ^ 21 := by
  have h1 := ms_reluErr_one_le (ℓ := 7) (by decide) (by norm_num : (0 : ℝ) ≤ 52) (by norm_num)
  have hdl1 := pow2_dropLevelsErr_le msCfg (ℓ := 7) 7 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 26) (by norm_num [msCfg])
  have hE1 : 0 ≤ ckksTournamentMaxErr maxSortWitParams 1 7 1 26 ∧
      ckksTournamentMaxErr maxSortWitParams 1 7 1 26 ≤ 13000 := by
    simp only [ckksTournamentMaxErr, Nat.reduceAdd, Nat.reduceMul]
    change 0 ≤ dropLevelsErr msCfg.P (1 / 2) 7 7 26 + ckksReluErr maxSortWitParams 1 7 (26 + 26) ∧
      dropLevelsErr msCfg.P (1 / 2) 7 7 26 + ckksReluErr maxSortWitParams 1 7 (26 + 26) ≤ 13000
    refine ⟨by linarith [hdl1.1, h1.1], ?_⟩
    norm_num [msCfg] at hdl1 ⊢
    linarith [hdl1.2, h1.2]
  have h2 := ms_reluErr_one_le (ℓ := 0) (by decide)
    (by linarith [hE1.1] : 0 ≤ ckksTournamentMaxErr maxSortWitParams 1 7 1 26 +
      ckksTournamentMaxErr maxSortWitParams 1 7 1 26) (by linarith [hE1.2])
  have hdl2 := pow2_dropLevelsErr_le msCfg (ℓ := 0) 7 (by norm_num : (0 : ℝ) ≤ 1 / 2) hE1.1 (by
    norm_num [msCfg]
    linarith [hE1.2])
  rw [show ckksTournamentMaxErr maxSortWitParams 1 0 2 26 =
      dropLevelsErr maxSortWitParams (1 / 2) 7 0
        (ckksTournamentMaxErr maxSortWitParams 1 7 1 26) +
        ckksReluErr maxSortWitParams 1 0
          (ckksTournamentMaxErr maxSortWitParams 1 7 1 26 +
            ckksTournamentMaxErr maxSortWitParams 1 7 1 26) from rfl]
  norm_num [msCfg] at hdl2 ⊢
  linarith [hdl2.2, h2.2, hE1.2]

private theorem ms_bsErr_two_le : ckksBitonicSortErr maxSortWitParams 1 0 2 26 < 2 ^ 28 := by
  have hL1 := ms_csErr_one_le (ℓ := 14) (by decide) (by norm_num : (0 : ℝ) ≤ 26) (by norm_num)
  have hL2 := ms_csErr_one_le (ℓ := 7) (by decide) hL1.1 (by linarith [hL1.2])
  have hL3 := ms_csErr_one_le (ℓ := 0) (by decide) hL2.1 (by linarith [hL2.2])
  simp only [ckksBitonicSortErr, ckksBitonicMergeErr, Nat.reduceAdd, Nat.reduceMul]
  linarith [hL3.2, hL2.2, hL1.2]

private theorem ms_nowrap_one {E : ℝ} (hE : E < 2 ^ 30) :
    maxSortWitParams.Δ 0 + E < (maxSortWitParams.q 0 : ℝ) / 2 := by
  have h := pow2_nowrap msCfg (m_val := 1) (E := E) (by
    norm_num [msCfg]
    linarith)
  change maxSortWitParams.Δ 0 * 1 + E < (maxSortWitParams.q 0 : ℝ) / 2 at h
  linarith

private theorem ms_nowrap_half {E : ℝ} (hE : E < 2 ^ 30) :
    maxSortWitParams.Δ 0 * (1 / 2) + E < (maxSortWitParams.q 0 : ℝ) / 2 :=
  pow2_nowrap msCfg (by
    norm_num [msCfg]
    linarith)

private theorem bitonicSort_two_slot3 (x : Fin (BitonicSort.arity 2) → ℝ)
    (hx : x = fun p => if p.val = 0 then (1 / 2 : ℝ) else -(1 / 2)) :
    BitonicSort.sort id 2 true x ⟨3, by decide⟩ = 1 / 2 := by
  set w : Fin (BitonicSort.arity 2) → ℝ :=
    fun i => if i.val = 0 then -(1 / 2) else if i.val = 1 then 1 / 2 else -(1 / 2)
  have hw : Fin.append (BitonicSort.sort id 1 true (x ∘ Fin.castAdd (BitonicSort.arity 1)))
      (BitonicSort.sort id 1 false (x ∘ Fin.natAdd (BitonicSort.arity 1))) = w := by
    rw [bitonicSort_one_eval, bitonicSort_one_eval]
    funext i
    fin_cases i <;> simp [BitonicSort.arity, Fin.append, Fin.addCases, w, hx]
  have hcl := BitonicSort.compareLayer_halves id true w
  simp only [Function.id_comp, ↓reduceIte] at hcl
  have hw1 : BitonicSort.compareLayer id true w = fun i : Fin (BitonicSort.arity 2) =>
      if i.val = 3 then (1 / 2 : ℝ) else -(1 / 2) := funext fun i => by
    have hm (j : Fin 2) : _ = min (w (Fin.castAdd 2 j)) (w (Fin.natAdd 2 j)) := congrFun hcl.1 j
    have hM (j : Fin 2) : _ = max (w (Fin.castAdd 2 j)) (w (Fin.natAdd 2 j)) := congrFun hcl.2 j
    fin_cases i
    · exact (hm 0).trans (by norm_num [w, Fin.val_castAdd, Fin.val_natAdd])
    · exact (hm 1).trans (by norm_num [w, Fin.val_castAdd, Fin.val_natAdd])
    · exact (hM 0).trans (by norm_num [w, Fin.val_castAdd, Fin.val_natAdd])
    · exact (hM 1).trans (by norm_num [w, Fin.val_castAdd, Fin.val_natAdd])
  rw [BitonicSort.sort, hw, BitonicSort.merge, hw1]
  dsimp only
  rw [show (⟨3, by decide⟩ : Fin (BitonicSort.arity 2)) =
      Fin.natAdd (BitonicSort.arity 1) ⟨1, by decide⟩ from rfl,
    Fin.append_right, bitonicMerge_one_eval]
  simp only [Function.comp_apply, Fin.val_natAdd, BitonicSort.arity]
  norm_num

private theorem ms_xConst_shift_abs_le {lvl : ℕ} (p : Fin (BitonicSort.arity 2))
    (j : Fin (2 ^ 2 / 2)) :
    |(if p = ⟨0, by decide⟩ then dyadicSlots (-(1 / 2)) (-(1 / 2)) j +
        ((2 ^ 40 : ℤ) : ℝ) / maxSortWitParams.Δ lvl
      else dyadicSlots (-(1 / 2)) (-(1 / 2)) j)| ≤ 1 / 2 := by
  rw [show maxSortWitParams.Δ lvl = 2 ^ 40 from rfl]
  fin_cases p <;> fin_cases j <;> simp only [dyadicSlots, Fin.ext_iff] <;> norm_num

private theorem ms_sup_xConst_shift_eq {lvl : ℕ}
    (neR : (Finset.univ : Finset (Fin (BitonicSort.arity 2))).Nonempty) :
    Finset.univ.sup' neR (fun p =>
      if p = ⟨0, by decide⟩ then dyadicSlots (-(1 / 2)) (-(1 / 2)) ⟨0, by decide⟩ +
        ((2 ^ 40 : ℤ) : ℝ) / maxSortWitParams.Δ lvl
      else dyadicSlots (-(1 / 2)) (-(1 / 2)) ⟨0, by decide⟩) = 1 / 2 :=
  le_antisymm (Finset.sup'_le _ _ fun p _ => by
    rw [show maxSortWitParams.Δ lvl = 2 ^ 40 from rfl]
    fin_cases p <;> simp only [dyadicSlots, Fin.ext_iff] <;> norm_num)
    (by
      refine le_trans ?_ (Finset.le_sup' (f := fun p : Fin (BitonicSort.arity 2) =>
        if p = ⟨0, by decide⟩ then dyadicSlots (-(1 / 2)) (-(1 / 2)) ⟨0, by decide⟩ +
          ((2 ^ 40 : ℤ) : ℝ) / maxSortWitParams.Δ lvl
        else dyadicSlots (-(1 / 2)) (-(1 / 2)) ⟨0, by decide⟩) (Finset.mem_univ ⟨0, by decide⟩))
      rw [show maxSortWitParams.Δ lvl = 2 ^ 40 from rfl]
      norm_num [dyadicSlots])

private theorem ms_sup_xConst_eq
    (neR : (Finset.univ : Finset (Fin (BitonicSort.arity 2))).Nonempty) :
    Finset.univ.sup' neR (fun _ => dyadicSlots (-(1 / 2)) (-(1 / 2)) ⟨0, by decide⟩) =
      -(1 / 2) :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ => by norm_num [dyadicSlots])
    (le_trans (by norm_num [dyadicSlots])
      (Finset.le_sup' (f := fun _ => dyadicSlots (-(1 / 2)) (-(1 / 2)) ⟨0, by decide⟩)
        (Finset.mem_univ ⟨0, by decide⟩)))

private theorem ms_bsort_xConst_eq :
    BitonicSort.sort id 2 true (fun _ => dyadicSlots (-(1 / 2)) (-(1 / 2)) ⟨0, by decide⟩)
      ⟨3, by decide⟩ = -(1 / 2) := by
  have hmem := BitonicSort.sort_perm id 2 true
    (fun _ => dyadicSlots (-(1 / 2)) (-(1 / 2)) ⟨0, by decide⟩)
  have h := hmem.subset (List.mem_ofFn.mpr ⟨⟨3, by decide⟩, rfl⟩)
  rcases List.mem_ofFn.mp h with ⟨_, hq⟩
  exact hq.symm.trans (by norm_num [dyadicSlots])

private theorem ms_nowrap_half_lt {E : ℝ} (hE : E < 2 ^ 28) :
    maxSortWitParams.Δ 0 * (1 / 2) + E < (maxSortWitParams.q 0 : ℝ) / 2 :=
  ms_nowrap_half (hE.trans (by norm_num))

private theorem ms_budget_of_err_lt {E r : ℝ} (hE : E < 2 ^ 28) (hr0 : 2 ≤ r) :
    E / maxSortWitParams.Δ 0 +
      r * ((1 / 2) * max (4 / 11 : ℝ) ((2 / 3) * (3 / 4) ^ (2 ^ (0 + 1)))) ≤
      2 / 5 + (r - 2) * (1 / 5) := by
  rw [show maxSortWitParams.Δ 0 = 2 ^ 40 from rfl]
  norm_num
  linarith

-- W1a: `ckksAbsDecodeErrorGame` non-degenerate `m = 2`, `k = 2` (`k₁ = 1, k₂ = 1, δ = 4 / 11`):
-- sub-Gaussian `< 1` bound (`σ = 1, B_in = 6`) and exact `= 1` shift failure (`shift = 2^40`).
private example :
    let x := dyadicSlots (-(3 / 4)) (1 / 2)
    let xShift := dyadicSlots (-1) 0
    (ckksAbsDecodeErrorGame maxSortWitParams (1 + 1) 0 witMaxSortCoinLaw witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) x (2 / 5)).succProbability < 1 ∧
      (ckksAbsDecodeErrorGame maxSortWitParams (1 + 1) 0 witMaxSortCoinLaw
        (witMaxSortCoinLaw.map (· + (2 ^ 40 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))))
        (fun _ => witMaxSortCoinLaw) xShift (2 / 5)).succProbability = 1 := by
  intro x xShift
  have he := ms_absErr_two_le
  have hsub := succProbability_ckksAbsDecodeErrorGame_le_of_subgaussian
    (k₁ := 1) (k₂ := 1) (ℓ := 0) maxSortWitParams 6
    witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1 x
    (δ := 4 / 11) (ε_target := 2 / 5)
    (fun _ _ => witCoin_subgaussian) (fun _ _ => witCoin_subgaussian)
    (fun _ _ _ => witCoin_subgaussian)
    (fun _ j => by fin_cases j <;> norm_num [x, dyadicSlots])
    (fun _ => ms_nowrap_one (by
      norm_num [maxSortWitParams] at he ⊢
      linarith))
    (fun _ => by norm_num)
    (fun _ => by
      simp only [show maxSortWitParams.Δ 0 = 2 ^ 40 from rfl]
      norm_num
      linarith)
  have hlt1 : (ckksAbsDecodeErrorGame maxSortWitParams (1 + 1) 0 witMaxSortCoinLaw witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) x (2 / 5)).succProbability < 1 := by
    dsimp only [witMaxSortCoinLaw] at hsub ⊢
    refine hsub.trans_lt ?_
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show maxSortWitParams.secretBound = 6 from rfl,
      show maxSortWitParams.kskBound = 6 from rfl,
      show (∑ j : Fin (1 + 3 * (1 + 1)), maxSortWitParams.ksLen (0 + 1 + j.val)) = 77 by decide]
    rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact witCoin_tail_lt_one _ (by norm_num)
  have heq1 := succProbability_ckksAbsDecodeErrorGame_shift_eq_one
    (k₁ := 1) (k₂ := 1) (ℓ := 0) maxSortWitParams witMaxSortCoinLaw witMaxSortCoinLaw
    (fun _ => witMaxSortCoinLaw) xShift (2 ^ 40) ⟨0, by decide⟩
    (E_in := 24) (δ := 4 / 11) (ε_target := 2 / 5)
    (fun j => by
      rw [show maxSortWitParams.Δ (0 + 1 + 3 * (1 + 1)) = 2 ^ 40 from rfl]
      fin_cases j <;> norm_num [xShift, dyadicSlots])
    (ms_nowrap_one (by
      norm_num [maxSortWitParams] at he ⊢
      linarith))
    (by norm_num)
    (by
      rw [show maxSortWitParams.Δ (0 + 1 + 3 * (1 + 1)) = 2 ^ 40 from rfl,
        show maxSortWitParams.Δ 0 = 2 ^ 40 from rfl,
        show ((2 ^ 2 : ℕ) : ℝ) / 2 + 24 = 26 by norm_num]
      norm_num [xShift, dyadicSlots]
      linarith)
    witMaxSortCoinLaw_coeff_supp_le witMaxSortCoinLaw_embed_supp_le
    (fun _ => witMaxSortCoinLaw_coeff_supp_le)
  exact ⟨hlt1, heq1⟩

-- W1b: `ckksCompareSwapDecodeErrorGame` non-degenerate `m = 2`, `k = 1` (`k₁ = 1, k₂ = 0`):
-- sub-Gaussian `< 1` bound (`σ = 1, B_in = 6`) and exact `= 1` shift failure (`shift = 2^40`).
private example :
    let a := dyadicSlots (1 / 4) (-(1 / 4))
    let b := dyadicSlots (-(1 / 4)) (1 / 4)
    let aShift := dyadicSlots (-(1 / 2)) 0
    let bShift := dyadicSlots 0 0
    (ckksCompareSwapDecodeErrorGame maxSortWitParams (1 + 0) 0 witMaxSortCoinLaw witMaxSortCoinLaw
      witMaxSortCoinLaw (fun _ => witMaxSortCoinLaw) a b (1 / 5)).succProbability < 1 ∧
      (ckksCompareSwapDecodeErrorGame maxSortWitParams (1 + 0) 0 witMaxSortCoinLaw
        (witMaxSortCoinLaw.map (· + (2 ^ 40 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2)))) witMaxSortCoinLaw
        (fun _ => witMaxSortCoinLaw) aShift bShift (1 / 5)).succProbability = 1 := by
  intro a b aShift bShift
  have he := ms_csErr_one_le (ℓ := 0) (by decide) (by norm_num : (0 : ℝ) ≤ 26) (by norm_num)
  have hsub := succProbability_ckksCompareSwapDecodeErrorGame_le_of_subgaussian
    (k₁ := 1) (k₂ := 0) (ℓ := 0) maxSortWitParams 6 6
    witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1 a b
    (δ := 4 / 11) (ε_target := 1 / 5)
    (fun _ _ => witCoin_subgaussian) (fun _ _ => witCoin_subgaussian)
    (fun _ _ => witCoin_subgaussian) (fun _ _ _ => witCoin_subgaussian)
    (fun _ j => by fin_cases j <;> norm_num [a, dyadicSlots])
    (fun _ j => by fin_cases j <;> norm_num [b, dyadicSlots])
    (fun _ j => by fin_cases j <;> norm_num [a, b, dyadicSlots])
    (fun _ => ms_nowrap_one (by
      norm_num [maxSortWitParams] at he ⊢
      linarith [he.2]))
    (fun _ => by norm_num)
    (fun _ => by
      simp only [show maxSortWitParams.Δ 0 = 2 ^ 40 from rfl]
      norm_num
      linarith [he.2])
  have hlt1 : (ckksCompareSwapDecodeErrorGame maxSortWitParams (1 + 0) 0 witMaxSortCoinLaw
      witMaxSortCoinLaw witMaxSortCoinLaw (fun _ => witMaxSortCoinLaw) a b
      (1 / 5)).succProbability < 1 := by
    dsimp only [witMaxSortCoinLaw] at hsub ⊢
    refine hsub.trans_lt ?_
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show maxSortWitParams.secretBound = 6 from rfl,
      show maxSortWitParams.kskBound = 6 from rfl,
      show (∑ j : Fin (1 + 3 * (1 + 0 + 1)), maxSortWitParams.ksLen (0 + 1 + j.val)) = 77 by
        decide]
    exact (by
      rw [← add_mul, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
      exact witCoin_tail_lt_one _ (by norm_num))
  have heq1 := succProbability_ckksCompareSwapDecodeErrorGame_shift_eq_one
    (k₁ := 1) (k₂ := 0) (ℓ := 0) maxSortWitParams witMaxSortCoinLaw witMaxSortCoinLaw
    witMaxSortCoinLaw (fun _ => witMaxSortCoinLaw) aShift bShift (2 ^ 40) ⟨0, by decide⟩
    (E_a := 24) (E_b := 24) (δ := 4 / 11) (ε_target := 1 / 5)
    (fun j => by
      rw [show maxSortWitParams.Δ (0 + 1 + 3 * (1 + 0 + 1)) = 2 ^ 40 from rfl]
      fin_cases j <;> norm_num [aShift, dyadicSlots])
    (fun j => by fin_cases j <;> norm_num [bShift, dyadicSlots])
    (fun j => by
      rw [show maxSortWitParams.Δ (0 + 1 + 3 * (1 + 0 + 1)) = 2 ^ 40 from rfl]
      fin_cases j <;> norm_num [aShift, bShift, dyadicSlots])
    (ms_nowrap_one (by
      norm_num [maxSortWitParams] at he ⊢
      linarith [he.2]))
    (by norm_num)
    (Or.inl (by
      rw [show maxSortWitParams.Δ (0 + 1 + 3 * (1 + 0 + 1)) = 2 ^ 40 from rfl,
        show maxSortWitParams.Δ 0 = 2 ^ 40 from rfl,
        show ((2 ^ 2 : ℕ) : ℝ) / 2 + 24 = 26 by norm_num]
      norm_num [aShift, bShift, dyadicSlots]
      linarith [he.2]))
    witMaxSortCoinLaw_coeff_supp_le witMaxSortCoinLaw_embed_supp_le
    witMaxSortCoinLaw_embed_supp_le (fun _ => witMaxSortCoinLaw_coeff_supp_le)
  exact ⟨hlt1, heq1⟩

-- W1c: `ckksTournamentMaxDecodeErrorGame` non-degenerate `m = 2, r = 2, k = 1`:
-- sub-Gaussian `< 1` bound on 4 unsorted inputs and exact `= 1` shift failure at `p₀ = 0`.
private example :
    let xs4 : Fin (BitonicSort.arity 2) → Fin (2 ^ 2 / 2) → ℝ := fun p =>
      if p.val = 0 then dyadicSlots (-(1 / 2)) 0
      else if p.val = 1 then dyadicSlots (1 / 4) (-(1 / 4))
      else if p.val = 2 then dyadicSlots 0 (1 / 2) else dyadicSlots (-(1 / 4)) (1 / 4)
    let xConst : Fin (BitonicSort.arity 2) → Fin (2 ^ 2 / 2) → ℝ :=
      fun _ => dyadicSlots (-(1 / 2)) (-(1 / 2))
    let p0 : Fin (BitonicSort.arity 2) := ⟨0, by decide⟩
    (ckksTournamentMaxDecodeErrorGame maxSortWitParams (1 + 0) 0 2 witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) (fun _ => witMaxSortCoinLaw) xs4 (2 / 5)).succProbability < 1 ∧
      (ckksTournamentMaxDecodeErrorGame maxSortWitParams (1 + 0) 0 2 witMaxSortCoinLaw
        (Function.update (fun _ => witMaxSortCoinLaw) p0
          (witMaxSortCoinLaw.map (· + (2 ^ 40 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2)))))
        (fun _ => witMaxSortCoinLaw) xConst (2 / 5)).succProbability = 1 := by
  intro xs4 xConst p0
  have he := ms_tmErr_two_le
  have hsub := succProbability_ckksTournamentMaxDecodeErrorGame_le_of_subgaussian
    (k₁ := 1) (k₂ := 0) (ℓ := 0) (r := 2) maxSortWitParams 6
    witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1 xs4
    (δ := 4 / 11) (ε_target := 2 / 5)
    (fun _ _ _ => witCoin_subgaussian) (fun _ _ _ => witCoin_subgaussian)
    (fun _ _ _ _ => witCoin_subgaussian)
    (fun _ p j => by fin_cases p <;> fin_cases j <;> norm_num [xs4, dyadicSlots])
    (fun _ => by
      rw [show ((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) = 26 by norm_num]
      exact ms_nowrap_half_lt (he.trans (by norm_num)))
    (fun _ _ => by norm_num)
    (fun _ => by
      rw [show ((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) = 26 by norm_num,
        Nat.cast_ofNat]
      exact (ms_budget_of_err_lt (r := 2) (he.trans (by norm_num)) (by norm_num)).trans_eq
        (by norm_num))
  refine ⟨?_, ?_⟩
  · dsimp only [witMaxSortCoinLaw] at hsub ⊢
    refine hsub.trans_lt ?_
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, BitonicSort.arity,
      show maxSortWitParams.secretBound = 6 from rfl, show maxSortWitParams.kskBound = 6 from rfl,
      show (∑ j : Fin (2 * (1 + 3 * (1 + 0 + 1))), maxSortWitParams.ksLen (0 + 1 + j.val)) = 252
        by decide]
    rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact witCoin_tail_lt_one _ (by norm_num)
  · refine succProbability_ckksTournamentMaxDecodeErrorGame_shift_eq_one
      (k₁ := 1) (k₂ := 0) (ℓ := 0) (r := 2) maxSortWitParams witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) (fun _ => witMaxSortCoinLaw) xConst p0 (2 ^ 40) ⟨0, by decide⟩
      (E_in := 24) (δ := 4 / 11) (ε_target := 2 / 5) ms_xConst_shift_abs_le
      (by
        rw [show ((2 ^ 2 : ℕ) : ℝ) / 2 + 24 = 26 by norm_num]
        exact ms_nowrap_half_lt (he.trans (by norm_num))) (fun _ => by norm_num)
      (by
        dsimp only
        rw [ms_sup_xConst_shift_eq, ms_sup_xConst_eq, show maxSortWitParams.Δ 0 = 2 ^ 40 from rfl,
          show ((2 ^ 2 : ℕ) : ℝ) / 2 + 24 = 26 by norm_num]
        norm_num
        linarith)
      (fun _ => witMaxSortCoinLaw_coeff_supp_le) (fun _ => witMaxSortCoinLaw_embed_supp_le)
      (fun _ => witMaxSortCoinLaw_coeff_supp_le)

-- W1d: `ckksBitonicSortDecodeErrorGame` non-degenerate `m = 2, r = 2, k = 1, ascending = true`:
-- sub-Gaussian `< 1` bound (`ε_target = 3 / 5`) on 4 unsorted inputs and exact `= 1` shift failure
-- (`ε_target = 1 / 4`, `p₀ = 0`, `i₀ = 3`, `shift = 2 ^ 40`).
private example :
    let xs4 : Fin (BitonicSort.arity 2) → Fin (2 ^ 2 / 2) → ℝ := fun p =>
      if p.val = 0 then dyadicSlots (1 / 4) 0 else if p.val = 1 then dyadicSlots (-(1 / 2)) 0
      else if p.val = 2 then dyadicSlots (1 / 2) 0 else dyadicSlots (-(1 / 4)) 0
    let xConst : Fin (BitonicSort.arity 2) → Fin (2 ^ 2 / 2) → ℝ :=
      fun _ => dyadicSlots (-(1 / 2)) (-(1 / 2))
    let p0 : Fin (BitonicSort.arity 2) := ⟨0, by decide⟩
    (ckksBitonicSortDecodeErrorGame maxSortWitParams (1 + 0) 0 2 true witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) (fun _ => witMaxSortCoinLaw) xs4 (3 / 5)).succProbability < 1 ∧
      (ckksBitonicSortDecodeErrorGame maxSortWitParams (1 + 0) 0 2 true witMaxSortCoinLaw
        (Function.update (fun _ => witMaxSortCoinLaw) p0
          (witMaxSortCoinLaw.map (· + (2 ^ 40 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2)))))
        (fun _ => witMaxSortCoinLaw) xConst (1 / 4)).succProbability = 1 := by
  intro xs4 xConst p0
  have he := ms_bsErr_two_le
  have hsub := succProbability_ckksBitonicSortDecodeErrorGame_le_of_subgaussian
    (k₁ := 1) (k₂ := 0) (ℓ := 0) (r := 2) maxSortWitParams true 6
    witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
    witCoin (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1 xs4
    (δ := 4 / 11) (ε_target := 3 / 5)
    (fun _ _ _ => witCoin_subgaussian) (fun _ _ _ => witCoin_subgaussian)
    (fun _ _ _ _ => witCoin_subgaussian)
    (fun _ p j => by fin_cases p <;> fin_cases j <;> norm_num [xs4, dyadicSlots])
    (fun _ => by
      rw [show ((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) = 26 by norm_num]
      exact ms_nowrap_half_lt he)
    (fun _ _ => by norm_num)
    (fun _ => by
      rw [show ((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) = 26 by norm_num,
        show (BitonicSort.numBitonicLayers 2 : ℝ) = 3 by
          norm_num [BitonicSort.numBitonicLayers]]
      exact (ms_budget_of_err_lt (r := 3) he (by norm_num)).trans_eq (by norm_num))
  refine ⟨?_, ?_⟩
  · dsimp only [witMaxSortCoinLaw] at hsub ⊢
    refine hsub.trans_lt ?_
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, BitonicSort.arity,
      show maxSortWitParams.secretBound = 6 from rfl, show maxSortWitParams.kskBound = 6 from rfl,
      show (∑ j : Fin (BitonicSort.numBitonicLayers 2 * (1 + 3 * (1 + 0 + 1))),
        maxSortWitParams.ksLen (0 + 1 + j.val)) = 525 by decide]
    rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact witCoin_tail_lt_one _ (by norm_num)
  · refine succProbability_ckksBitonicSortDecodeErrorGame_shift_eq_one
      (k₁ := 1) (k₂ := 0) (ℓ := 0) (r := 2) maxSortWitParams true witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) (fun _ => witMaxSortCoinLaw) xConst p0 ⟨3, by decide⟩ (2 ^ 40)
      ⟨0, by decide⟩ (E_in := 24) (δ := 4 / 11) (ε_target := 1 / 4) ms_xConst_shift_abs_le
      (by
        rw [show ((2 ^ 2 : ℕ) : ℝ) / 2 + 24 = 26 by norm_num]
        exact ms_nowrap_half_lt he) (fun _ => by norm_num)
      (by
        dsimp only
        have hhi := bitonicSort_two_slot3 (fun p =>
          if p = p0 then xConst p ⟨0, by decide⟩ +
            ((2 ^ 40 : ℤ) : ℝ) / maxSortWitParams.Δ
              (0 + BitonicSort.numBitonicLayers 2 * (1 + 3 * (1 + 0 + 1)))
          else xConst p ⟨0, by decide⟩) (funext fun p => by
            rw [show maxSortWitParams.Δ
              (0 + BitonicSort.numBitonicLayers 2 * (1 + 3 * (1 + 0 + 1))) = 2 ^ 40 from rfl]
            fin_cases p <;> simp only [xConst, p0, dyadicSlots, Fin.ext_iff] <;> norm_num)
        rw [hhi, ms_bsort_xConst_eq, show maxSortWitParams.Δ 0 = 2 ^ 40 from rfl,
          show ((2 ^ 2 : ℕ) : ℝ) / 2 + 24 = 26 by norm_num, BitonicSort.numBitonicLayers]
        norm_num
        linarith)
      (fun _ => witMaxSortCoinLaw_coeff_supp_le) (fun _ => witMaxSortCoinLaw_embed_supp_le)
      (fun _ => witMaxSortCoinLaw_coeff_supp_le)

-- W2: Universal `r = 0` boundary for `TournamentMax` and `BitonicSort` with unbounded secret key
-- `PMF.pure ![100, -100, 100, -100]` (`|100| > 6 = secretBound`), arbitrary `rlkErrLaw`, `δ = 0`.
private example (asc : Bool)
    (rlkT : Fin (0 * (1 + 3 * (0 + 0 + 1))) → PMF (Negacyclic ℤ (2 ^ 2)))
    (rlkB : Fin (BitonicSort.numBitonicLayers 0 * (1 + 3 * (0 + 0 + 1))) →
      PMF (Negacyclic ℤ (2 ^ 2))) :
    let badSec := PMF.pure (Negacyclic.ofCoeffs ![100, -100, 100, -100])
    let x := fun _ : Fin (BitonicSort.arity 0) => dyadicSlots (1 / 4) 0
    (ckksTournamentMaxDecodeErrorGame maxSortWitParams (0 + 0) 0 0 badSec
      (fun _ => PMF.pure 0) rlkT x (1 / 10)).succProbability = 0 ∧
      (ckksBitonicSortDecodeErrorGame maxSortWitParams (0 + 0) 0 0 asc badSec
        (fun _ => PMF.pure 0) rlkB x (1 / 10)).succProbability = 0 := by
  intro badSec x
  have hzero : (PMF.pure (0 : Negacyclic ℤ (2 ^ 2))).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ 2 / 2), ‖embedInt (pow_ne_zero 2 two_ne_zero) e j‖ ≤ 0} ≤ 0 := by
    simp [PMF.toOuterMeasure_pure_apply]
  have htm := succProbability_ckksTournamentMaxDecodeErrorGame_le (k₁ := 0) (k₂ := 0) (ℓ := 0)
    (r := 0) maxSortWitParams badSec (fun _ => PMF.pure 0) rlkT x
    (E_in := 0) (δ := 0) (ε_target := 1 / 10)
    (fun _ _ j => by fin_cases j <;> norm_num [x, dyadicSlots])
    (fun _ => ms_nowrap_half (by norm_num [ckksTournamentMaxErr, maxSortWitParams]))
    (fun _ hr => absurd rfl hr)
    (fun _ => by
      norm_num [ckksTournamentMaxErr, maxSortWitParams])
    0 (fun _ => 0) (fun _ => 0)
    (fun _ hr => absurd rfl hr) (fun _ _ => hzero) (fun _ hr => absurd rfl hr)
  have hbs := succProbability_ckksBitonicSortDecodeErrorGame_le (k₁ := 0) (k₂ := 0) (ℓ := 0)
    (r := 0) maxSortWitParams asc badSec (fun _ => PMF.pure 0) rlkB x
    (E_in := 0) (δ := 0) (ε_target := 1 / 10)
    (fun _ _ j => by fin_cases j <;> norm_num [x, dyadicSlots])
    (fun _ => ms_nowrap_half (by norm_num [ckksBitonicSortErr, maxSortWitParams]))
    (fun _ hr => absurd rfl hr)
    (fun _ => by
      norm_num [ckksBitonicSortErr, BitonicSort.numBitonicLayers, maxSortWitParams])
    0 (fun _ => 0) (fun _ => 0)
    (fun _ hr => absurd rfl hr) (fun _ _ => hzero) (fun _ hr => absurd rfl hr)
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
    add_zero, mul_zero, Finset.sum_const_zero, nonpos_iff_eq_zero] at htm hbs
  exact ⟨htm, hbs⟩

end MaxSortNoiseWitnesses

/-! ### Softmax, RMSNorm, and LayerNorm Probabilistic Decoding-Error Witnesses -/

section SoftmaxAndLayerNormNoiseWitnesses

open Cslib.ForMathlib ProbabilityTheory
open scoped NNReal

private theorem snCoinPolyLaw_supp (p : Negacyclic ℤ (2 ^ 2))
    (hp : p ∈ witMaxSortCoinLaw.support) (i : Fin (2 ^ 2)) : |p.coeffs i| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [witCoin]
  cases ω i <;> decide

private theorem snSubgaussian :
    ∀ _ : Fin (2 ^ 2), HasSubgaussianMGF (fun y => (witCoin y : ℝ)) (1 ^ 2)
      (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure := fun _ => witCoin_subgaussian

private noncomputable def snParams (m : ℕ) : LeveledParams m where
  q k := 2 ^ (44 + 34 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 34
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (44 + 34 * (k + 1)) = (2 : ℝ) ^ (44 + 34 * k) * (2 : ℝ) ^ 34 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 5 + 4 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 5
  secretBound := 5
  freshBound := 20

private def snU : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![0, 1, 0, -1]

private theorem snU_embed :
    let hd := pow_ne_zero 2 two_ne_zero
    let t : ℝ := (embedInt hd snU ⟨0, by decide⟩).re
    t ^ 2 = 2 ∧
      (∀ j, (embedInt hd snU j).im = 0) ∧
      embedInt hd snU ⟨1, by decide⟩ = -embedInt hd snU ⟨0, by decide⟩ := by
  have hd : (2 ^ 2 : ℕ) ≠ 0 := pow_ne_zero 2 two_ne_zero
  have hu j : embedInt hd snU j = root 4 j - root 4 j ^ 3 := by
    rw [embedInt_apply, canonicalEmbed_apply]
    simp only [snU, Nat.reducePow, Fin.sum_univ_four]
    norm_num
    ring
  have hreal j : (embedInt hd snU j).im = 0 := by
    have hinv : root 4 j * starRingEnd ℂ (root 4 j) = 1 := by
      simp [Complex.mul_conj', norm_root]
    have hne : root 4 j ≠ 0 := left_ne_zero_of_mul (hinv.symm ▸ one_ne_zero)
    have hc : -root 4 j ^ 3 = starRingEnd ℂ (root 4 j) :=
      mul_left_cancel₀ hne (by linear_combination -hinv - root_pow_d (d := 4) (by decide) j)
    simp [hu j, sub_eq_add_neg, hc]
  have ht2 : (embedInt hd snU ⟨0, by decide⟩).re ^ 2 = 2 := by
    have hsq : embedInt hd snU ⟨0, by decide⟩ ^ 2 = 2 := by
      rw [hu]
      linear_combination (root 4 ⟨0, by decide⟩ ^ 2 - 2) *
        root_pow_d (d := 4) (by decide) ⟨0, by decide⟩
    simpa [sq, Complex.mul_re, hreal] using congrArg Complex.re hsq
  have h1 : embedInt hd snU ⟨1, by decide⟩ = -embedInt hd snU ⟨0, by decide⟩ := by
    have hr1 : root 4 ⟨1, by decide⟩ = -root 4 ⟨0, by decide⟩ := by
      have h5 := root_pow_five_pow (m := 2) (by decide) 1 ⟨0, by decide⟩
      linear_combination h5.symm +
        root 4 ⟨0, by decide⟩ * root_pow_d (d := 4) (by decide) ⟨0, by decide⟩
    rw [hu, hu, hr1]
    ring
  exact ⟨ht2, hreal, h1⟩

private theorem snTail_lt_one (c : ℕ) (hc : c ≤ 1000) :
    (c : ℝ≥0) * Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) < 1
    := by
  have he := Real.exp_le_half_pow 18 (x := -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    (by norm_num)
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity)]
  nlinarith [show (c : ℝ) ≤ 1000 from by exact_mod_cast hc]

private def snSmShiftPoly : Negacyclic ℤ (2 ^ 2) := (2 ^ 34 : ℤ) • (snU - 1)

private theorem snSmShiftPoly_embed :
    let t : ℝ := (embedInt (pow_ne_zero 2 two_ne_zero) snU ⟨0, by decide⟩).re
    (∀ j, (embedInt (pow_ne_zero 2 two_ne_zero) snSmShiftPoly j).im = 0) ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) snSmShiftPoly ⟨0, by decide⟩).re =
        (2 : ℝ) ^ 34 * (t - 1) ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) snSmShiftPoly ⟨1, by decide⟩).re =
        (2 : ℝ) ^ 34 * (-t - 1) := by
  obtain ⟨-, hreal, h1⟩ := snU_embed
  have hsh j : embedInt (pow_ne_zero 2 two_ne_zero) snSmShiftPoly j =
      ((2 ^ 34 : ℤ) : ℂ) * (embedInt (pow_ne_zero 2 two_ne_zero) snU j - 1) := by
    change embedInt (pow_ne_zero 2 two_ne_zero) ((2 ^ 34 : ℤ) • (snU - 1)) j = _
    rw [map_zsmul, map_sub, map_one, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, zsmul_eq_mul]
  refine ⟨fun j => by simp [hsh, hreal], ?_, ?_⟩
  · simp [hsh, hreal]
    norm_num
  · rw [hsh ⟨1, by decide⟩, h1]
    simp [hreal]
    norm_num

private def snLNShiftPoly : Negacyclic ℤ (2 ^ 2) := (2 ^ 34 : ℤ) • snU

private theorem snLNShiftPoly_embed :
    let t : ℝ := (embedInt (pow_ne_zero 2 two_ne_zero) snU ⟨0, by decide⟩).re
    (∀ j, (embedInt (pow_ne_zero 2 two_ne_zero) snLNShiftPoly j).im = 0) ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) snLNShiftPoly ⟨0, by decide⟩).re = (2 : ℝ) ^ 34 * t ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) snLNShiftPoly ⟨1, by decide⟩).re =
        (2 : ℝ) ^ 34 * (-t) := by
  obtain ⟨-, hreal, h1⟩ := snU_embed
  have hsh j : embedInt (pow_ne_zero 2 two_ne_zero) snLNShiftPoly j =
      ((2 ^ 34 : ℤ) : ℂ) * embedInt (pow_ne_zero 2 two_ne_zero) snU j := by
    change embedInt (pow_ne_zero 2 two_ne_zero) ((2 ^ 34 : ℤ) • snU) j = _
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul]
  refine ⟨fun j => by simp [hsh, hreal], ?_, ?_⟩
  · simp [hsh]
    norm_num
  · rw [hsh ⟨1, by decide⟩, h1]
    simp
    norm_num

private theorem snExp_bounds : Real.exp (1 / 2) < 2 ∧ Real.exp 3 < 27 := by
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hhalf : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  exact ⟨by nlinarith [Real.exp_pos (1 / 2)],
    h3 ▸ (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)).trans_eq (by norm_num)⟩

private theorem snSmAnalytic_unshifted (r_inv : ℕ) (j : Fin (2 ^ 2 / 2)) :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun _ => 0
    |1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1 / 2)| ≤ 1 / 2 ∧
      expApprox 2 (x j - 1 / 2) *
          (|1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1 / 2)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1 / 2)) +
        (∑ i : Fin (2 ^ 2 / 2), ((x i - 1 / 2) ^ 2 / 2 ^ 2) * Real.exp (x i - 1 / 2)) /
          ∑ i : Fin (2 ^ 2 / 2), Real.exp (x i - 1 / 2) ≤ 3 / 20 := by
  have hpow : (|1 - (7 / 8 : ℝ) ^ 4 * 2| ^ (2 ^ r_inv)) ≤ |1 - (7 / 8 : ℝ) ^ 4 * 2| :=
    pow_le_of_le_one (abs_nonneg _) (by norm_num) (pow_ne_zero _ two_ne_zero)
  simp only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, expApprox, zero_sub]
  have hex : (0 : ℝ) < Real.exp (-(1 / 2)) := Real.exp_pos _
  have hfrac : (((-(1 / 2) : ℝ) ^ 2 / 2 ^ 2) * Real.exp (-(1 / 2)) +
      ((-(1 / 2) : ℝ) ^ 2 / 2 ^ 2) * Real.exp (-(1 / 2))) /
      (Real.exp (-(1 / 2)) + Real.exp (-(1 / 2))) = 1 / 16 := by
    field_simp [hex.ne']
    norm_num
  rw [hfrac]
  norm_num at hpow ⊢
  nlinarith

private theorem snSmAnalytic_shifted_pos (u : ℝ) (hu1 : 7 / 5 < u) (hu2 : u < 3 / 2) :
    (((u - 3 / 2) ^ 2 / 4) * Real.exp (u - 3 / 2) +
      ((-u - 3 / 2) ^ 2 / 4) * Real.exp (-u - 3 / 2)) /
      (Real.exp (u - 3 / 2) + Real.exp (-u - 3 / 2)) ≤ 17 / 100 ∧
    (3 / 7 : ℝ) ≤ (Real.exp (u - 1) - Real.exp (-u - 1)) /
      (2 * (Real.exp (u - 1) + Real.exp (-u - 1))) := by
  have he : (13 : ℝ) ≤ Real.exp (2 * u) := by
    have hs := Real.sum_le_exp_of_nonneg (x := 2 * u) (by linarith) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    have h2 : (14 / 5 : ℝ) ≤ 2 * u := by linarith
    have hp2 : (14 / 5 : ℝ) ^ 2 ≤ (2 * u) ^ 2 := by nlinarith
    have hp3 : (14 / 5 : ℝ) ^ 3 ≤ (2 * u) ^ 3 := by nlinarith
    have hp4 : (14 / 5 : ℝ) ^ 4 ≤ (2 * u) ^ 4 := by nlinarith
    norm_num at hs hp2 hp3 hp4 ⊢
    linarith
  have hpos1 : 0 < Real.exp (-u - 3 / 2) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-u - 1) := Real.exp_pos _
  have hrat1 : Real.exp (u - 3 / 2) = Real.exp (2 * u) * Real.exp (-u - 3 / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have hrat2 : Real.exp (u - 1) = Real.exp (2 * u) * Real.exp (-u - 1) := by
    rw [← Real.exp_add]
    ring_nf
  refine ⟨?_, ?_⟩
  · rw [hrat1, div_le_iff₀ (by nlinarith)]
    have hsq1 : (u - 3 / 2) ^ 2 ≤ 1 / 100 := by nlinarith
    have hsq2 : (-u - 3 / 2) ^ 2 ≤ 9 := by nlinarith
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.exp (2 * u)) hpos1,
      mul_le_mul_of_nonneg_right hsq1
        (mul_pos (by linarith : (0 : ℝ) < Real.exp (2 * u)) hpos1).le]
  · rw [hrat2, le_div_iff₀ (by nlinarith)]
    nlinarith

private theorem snSmAnalytic_shifted (r_inv : ℕ) (t : ℝ) (ht2 : t ^ 2 = 2) :
    let x' : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then t - 1 else -t - 1
    let Sa := ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x' i - 1 / 2)
    (∀ j, |x' j - 1 / 2| ≤ 3) ∧ (∀ j, -(2 ^ 2 : ℝ) ≤ x' j - 1 / 2) ∧ |1 - Sa| ≤ 1 / 2 ∧
      expApprox 2 (x' ⟨0, by decide⟩ - 1 / 2) * (|1 - Sa| ^ (2 ^ r_inv) / Sa) +
        (∑ i : Fin (2 ^ 2 / 2), ((x' i - 1 / 2) ^ 2 / 2 ^ 2) * Real.exp (x' i - 1 / 2)) /
          ∑ i : Fin (2 ^ 2 / 2), Real.exp (x' i - 1 / 2) ≤ 1 / 4 ∧
      (3 / 7 : ℝ) ≤ |softmax x' ⟨0, by decide⟩ - 1 / 2| := by
  intro x' Sa
  have ht_lo : (7 / 5 : ℝ) < |t| := by nlinarith [sq_abs t, abs_nonneg t]
  have ht_hi : |t| < 3 / 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hx'_bd : ∀ j, |x' j - 1 / 2| ≤ 3 := fun j => by
    fin_cases j <;> simp only [x', Nat.one_ne_zero, ↓reduceIte] <;>
      rw [abs_le] <;> constructor <;> linarith [abs_lt.mp ht_hi]
  have hlow' : ∀ j, -(2 ^ 2 : ℝ) ≤ x' j - 1 / 2 := fun j => by linarith [(abs_le.mp (hx'_bd j)).1]
  have hSa : Sa = 1889 / 2048 := by
    simp only [Sa, Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', expApprox, Fin.val_zero,
      ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
    linear_combination (2 * t ^ 2 + 79) / 256 * ht2
  have h1Sa : |1 - Sa| = 159 / 2048 := by
    rw [hSa]
    norm_num
  have hinv_le : expApprox 2 (x' ⟨0, by decide⟩ - 1 / 2) * (|1 - Sa| ^ (2 ^ r_inv) / Sa) ≤
      159 / 2048 := by
    have hp : |1 - Sa| ^ (2 ^ r_inv) ≤ 159 / 2048 := by
      rw [h1Sa]
      exact pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero _ two_ne_zero)
    have hleSa : expApprox 2 (x' ⟨0, by decide⟩ - 1 / 2) ≤ Sa :=
      Finset.single_le_sum (fun i _ => expApprox_nonneg (hlow' i)) (Finset.mem_univ _)
    have he0 := expApprox_nonneg (hlow' ⟨0, by decide⟩)
    rw [hSa] at hp hleSa ⊢
    nlinarith [pow_nonneg (abs_nonneg (1 - (1889 / 2048 : ℝ))) (2 ^ r_inv)]
  have hp : 0 < Real.exp (t - 1) + Real.exp (-t - 1) := by positivity
  have hpair :
      (∑ i : Fin (2 ^ 2 / 2), ((x' i - 1 / 2) ^ 2 / 2 ^ 2) * Real.exp (x' i - 1 / 2)) /
        ∑ i : Fin (2 ^ 2 / 2), Real.exp (x' i - 1 / 2) ≤ 17 / 100 ∧
      (3 / 7 : ℝ) ≤ |softmax x' ⟨0, by decide⟩ - 1 / 2| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at ht_lo ht_hi
      have haux := snSmAnalytic_shifted_pos t ht_lo ht_hi
      refine ⟨?_, haux.2.trans (le_trans (le_of_eq ?_) (le_abs_self _))⟩
      · simpa only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero, Fin.val_one,
          Nat.one_ne_zero, ↓reduceIte, sub_sub, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
          show (2 : ℝ) ^ 2 = 4 by norm_num] using haux.1
      · simp only [softmax, Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero,
          Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        field_simp [hp.ne']
        ring
    · rw [abs_of_neg ht] at ht_lo ht_hi
      have haux := snSmAnalytic_shifted_pos (-t) ht_lo ht_hi
      refine ⟨?_, haux.2.trans (((le_of_eq ?_).trans (le_abs_self _)).trans_eq (abs_neg _))⟩
      · simp only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero, Fin.val_one,
          Nat.one_ne_zero, ↓reduceIte, sub_sub, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
          show (2 : ℝ) ^ 2 = 4 by norm_num]
        simpa only [neg_neg, add_comm] using haux.1
      · simp only [softmax, Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero,
          Fin.val_one, Nat.one_ne_zero, ↓reduceIte, neg_neg]
        field_simp [hp.ne']
        ring
  exact ⟨hx'_bd, hlow', by linarith, by linarith, hpair.2⟩

private theorem snSoftmax_err_le (r_inv : ℕ) (hr : r_inv = 0 ∨ r_inv = 1) :
    ckksSoftmaxErr (snParams 2) 2 r_inv 0 (1 / 2) (1 / 2)
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (2 : ℝ) ^ 22 ∧
    ckksSoftmaxErr (snParams 2) 2 r_inv 0 3 (1 / 2)
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (2 : ℝ) ^ 25 := by
  have ⟨he1, he3⟩ := snExp_bounds
  have hp1 := Real.exp_pos (1 / 2 : ℝ)
  have hp3 := Real.exp_pos (3 : ℝ)
  rcases hr with rfl | rfl <;>
    (simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, ckksInvLoopErr, ckksTotalSumsErr,
      dropLevelsErr, dropErr, ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr,
      rescaleNoise, snParams, Fin.sum_univ_one, Fin.prod_univ_zero, Fin.prod_univ_one]
     constructor <;> norm_num <;> nlinarith)

private theorem snSoftmax_shift_eq_one (r_inv : ℕ) (hr : r_inv = 0 ∨ r_inv = 1)
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ 2)))
    (hrot : r_inv ≠ 0 → ∀ e ∈ rotErrLaw.support, ∀ i, |e.coeffs i| ≤ (5 : ℤ))
    (t : ℝ)
    (hsh : (∀ j, (embedInt (pow_ne_zero 2 two_ne_zero) snSmShiftPoly j).im = 0) ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) snSmShiftPoly ⟨0, by decide⟩).re =
        (2 : ℝ) ^ 34 * (t - 1) ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) snSmShiftPoly ⟨1, by decide⟩).re =
        (2 : ℝ) ^ 34 * (-t - 1))
    (hana :
      let x' : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then t - 1 else -t - 1
      let Sa := ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x' i - 1 / 2)
      (∀ j, |x' j - 1 / 2| ≤ 3) ∧ (∀ j, -(2 ^ 2 : ℝ) ≤ x' j - 1 / 2) ∧ |1 - Sa| ≤ 1 / 2 ∧
        expApprox 2 (x' ⟨0, by decide⟩ - 1 / 2) * (|1 - Sa| ^ (2 ^ r_inv) / Sa) +
          (∑ i : Fin (2 ^ 2 / 2), ((x' i - 1 / 2) ^ 2 / 2 ^ 2) * Real.exp (x' i - 1 / 2)) /
            ∑ i : Fin (2 ^ 2 / 2), Real.exp (x' i - 1 / 2) ≤ 1 / 4 ∧
        (3 / 7 : ℝ) ≤ |softmax x' ⟨0, by decide⟩ - 1 / 2|) :
    (ckksSoftmaxDecodeErrorGame (snParams 2) 2 r_inv 0 witMaxSortCoinLaw
      (witMaxSortCoinLaw.map (· + snSmShiftPoly)) (fun _ => witMaxSortCoinLaw) rotErrLaw
      (1 / 2) (fun _ => 0) (1 / 6)).succProbability = 1 := by
  have hE2 := (snSoftmax_err_le r_inv hr).2
  have he3 := snExp_bounds.2
  obtain ⟨hreal, hr0, hr1⟩ := hsh
  obtain ⟨hx', hlow', hMy', hana', hgap⟩ := hana
  have hxeq : ∀ j : Fin (2 ^ 2 / 2), (0 : ℝ) +
      (embedInt (pow_ne_zero 2 two_ne_zero) snSmShiftPoly j).re /
        (snParams 2).Δ (0 + 1 + r_inv + 2 + 1) = if j.val = 0 then t - 1 else -t - 1 := by
    intro j
    fin_cases j <;> simp only [zero_add, snParams, Nat.one_ne_zero, ↓reduceIte, hr0, hr1] <;>
      field_simp
  have hprod : ∏ i : Fin r_inv, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val)) ≤ 3 / 2 := by
    rcases hr with rfl | rfl <;> simp <;> norm_num
  have hΔ0 : (snParams 2).Δ 0 = (2 : ℝ) ^ 34 := rfl
  have hq0 : ((snParams 2).q 0 : ℝ) = (2 : ℝ) ^ 44 := by norm_num [snParams]
  refine succProbability_ckksSoftmaxDecodeErrorGame_shift_eq_one (snParams 2) witMaxSortCoinLaw
    witMaxSortCoinLaw (fun _ => witMaxSortCoinLaw) rotErrLaw (1 / 2) (fun _ => 0) snSmShiftPoly
    ⟨0, by decide⟩ (M_y := 1 / 2) (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) hreal
    (fun j => by simpa only [hxeq j] using hx' j)
    (fun j => by simpa only [hxeq j] using hlow' j)
    (fun _ => by simpa only [hxeq] using hMy') (by
      rw [hΔ0, hq0]
      nlinarith [Real.exp_pos (3 : ℝ)]) ?_
    snCoinPolyLaw_supp
    (fun p hp => norm_embedInt_le (pow_ne_zero 2 two_ne_zero) p fun i => by
      exact_mod_cast snCoinPolyLaw_supp p hp i)
    (fun _ => snCoinPolyLaw_supp) (fun _ hne => hrot hne)
  have hsx : softmax (fun _ : Fin (2 ^ 2 / 2) => (0 : ℝ)) ⟨0, by decide⟩ = 1 / 2 := by
    simp only [softmax, Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, Real.exp_zero]
    norm_num
  dsimp only at hana' ⊢
  simp only [hxeq, hsx, hΔ0, ↓reduceIte] at hana' ⊢
  linarith

-- Non-degenerate `m = 2, r_exp = 2, r_inv = 1` softmax witness: `< 1` and exact `= 1`.
private example :
    (ckksSoftmaxDecodeErrorGame (snParams 2) 2 1 0 witMaxSortCoinLaw witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) witMaxSortCoinLaw (1 / 2) (fun _ => 0) (1 / 6)).succProbability
        < 1 ∧
    (ckksSoftmaxDecodeErrorGame (snParams 2) 2 1 0 witMaxSortCoinLaw
      (witMaxSortCoinLaw.map (· + snSmShiftPoly)) (fun _ => witMaxSortCoinLaw) witMaxSortCoinLaw
      (1 / 2) (fun _ => 0) (1 / 6)).succProbability = 1 := by
  have hE1 := (snSoftmax_err_le 1 (Or.inr rfl)).1
  have he1 := snExp_bounds.1
  have hsum : ∑ k : Fin (1 + 2 + 1), (snParams 2).ksLen (0 + 1 + k.val) = 60 := by decide
  refine ⟨lt_of_le_of_lt (succProbability_ckksSoftmaxDecodeErrorGame_le_of_subgaussian
      (B_in := 5) (snParams 2) witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
      witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
      witCoin (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
      witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
      (1 / 2) (fun _ => 0) (B := 1 / 2) (M_y := 1 / 2) (ε_out := 1 / 6) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ _ => (snSmAnalytic_unshifted 1 ⟨0, by decide⟩).1)
      (fun _ => by
        rw [show (snParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl,
          show ((snParams 2).q 0 : ℝ) = (2 : ℝ) ^ 44 by norm_num [snParams], Fin.prod_univ_one]
        norm_num
        linarith)
      (fun j => by
        have ha := (snSmAnalytic_unshifted 1 j).2
        rw [show (snParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl]
        linarith)
      (fun _ => snSubgaussian) (fun _ => snSubgaussian) (fun _ _ => snSubgaussian)
      (fun _ _ => snSubgaussian))
      (by
        rw [hsum]
        simp only [snParams, Nat.reduceEqDiff, ↓reduceIte, ne_eq, not_false_eq_true, ← add_mul,
          ← Nat.cast_add]
        exact snTail_lt_one _ (by decide)),
    snSoftmax_shift_eq_one 1 (Or.inr rfl) witMaxSortCoinLaw (fun _ => snCoinPolyLaw_supp) _
      snSmShiftPoly_embed (snSmAnalytic_shifted 1 _ snU_embed.1)⟩

-- Rotation-free `r_inv = 0` softmax boundary (`m = 2, r_exp = 2`, arbitrary `rotErrLaw`).
private example (rotErrLaw : PMF (Negacyclic ℤ (2 ^ 2))) :
    (ckksSoftmaxDecodeErrorGame (snParams 2) 2 0 0 witMaxSortCoinLaw witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) rotErrLaw (1 / 2) (fun _ => 0) (1 / 6)).succProbability < 1 ∧
    (ckksSoftmaxDecodeErrorGame (snParams 2) 2 0 0 witMaxSortCoinLaw
      (witMaxSortCoinLaw.map (· + snSmShiftPoly)) (fun _ => witMaxSortCoinLaw) rotErrLaw
      (1 / 2) (fun _ => 0) (1 / 6)).succProbability = 1 := by
  have hE1 := (snSoftmax_err_le 0 (Or.inl rfl)).1
  have he1 := snExp_bounds.1
  refine ⟨lt_of_le_of_lt (succProbability_ckksSoftmaxDecodeErrorGame_le (snParams 2)
      witMaxSortCoinLaw witMaxSortCoinLaw (fun _ => witMaxSortCoinLaw) rotErrLaw (1 / 2)
      (fun _ => 0) (B := 1 / 2) (M_y := 1 / 2) (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ))
      (ε_out := 1 / 6) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ h => absurd rfl h)
      (fun _ => by
        rw [show (snParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl,
          show ((snParams 2).q 0 : ℝ) = (2 : ℝ) ^ 44 by norm_num [snParams], Fin.prod_univ_zero]
        norm_num
        linarith)
      (fun j => by
        have ha := (snSmAnalytic_unshifted 0 j).2
        rw [show (snParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl]
        linarith)
      _ _ 100 _ (fun _ => toOuterMeasure_polyOfCoeffLaw_mul_le witCoin _ 1 5 snSubgaussian)
      (fun _ => toOuterMeasure_embed_poly_le _ witCoin 1 snSubgaussian)
      (fun _ _ => toOuterMeasure_polyOfCoeffLaw_mul_le witCoin _ 1 5 snSubgaussian)
      (fun _ h => absurd rfl h))
      (by
        simp only [Nat.reduceEqDiff, ↓reduceIte, ne_eq, not_true_eq_false, add_zero, ← mul_assoc,
          ← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, snParams, ← add_mul, ← Nat.cast_add]
        exact snTail_lt_one _ (by decide)),
    snSoftmax_shift_eq_one 0 (Or.inl rfl) rotErrLaw (fun h => absurd rfl h) _
      snSmShiftPoly_embed (snSmAnalytic_shifted 0 _ snU_embed.1)⟩

-- Single-slot `m = 1` rotation-free softmax boundary (`r_inv = 1`, arbitrary `rotLaw₁`).
private example (rotLaw₁ : PMF (Negacyclic ℤ (2 ^ 1))) :
    (ckksSoftmaxDecodeErrorGame (snParams 1) 0 1 0 (PMF.pure 0) (PMF.pure 0)
      (fun _ => PMF.pure 0) rotLaw₁ 0 (fun _ => 0) 1).succProbability = 0 := by
  have hz0 : ∀ e ∈ (PMF.pure (0 : Negacyclic ℤ (2 ^ 1))).support,
      ∀ i, |e.coeffs i| ≤ ((snParams 1).kskBound : ℤ) := fun e he i => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp he
    simp [snParams]
  have hE : ckksSoftmaxErr (snParams 1) 0 1 0 0 0 (((2 ^ 1 : ℕ) : ℝ) / 2 + 0) < (2 : ℝ) ^ 20 := by
    simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, ckksInvLoopErr, ckksTotalSumsErr,
      dropLevelsErr, dropErr, ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr,
      rescaleNoise, snParams, Fin.sum_univ_one, Fin.prod_univ_one, Real.exp_zero]
    norm_num
  refine le_antisymm ?_ zero_le
  simpa only [Nat.one_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
    Nat.sub_self, Nat.cast_zero, zero_mul, ite_self] using
    succProbability_ckksSoftmaxDecodeErrorGame_le (r_exp := 0) (r_inv := 1) (ℓ := 0) (snParams 1)
      (PMF.pure 0) (PMF.pure 0) (fun _ => PMF.pure 0) rotLaw₁ 0 (fun _ => 0) (B := 0) (M_y := 0)
      (E_in := 0) (ε_out := 1) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ _ => by simp [expApprox])
      (fun _ => by
        rw [show (snParams 1).Δ 0 = (2 : ℝ) ^ 34 from rfl,
          show ((snParams 1).q 0 : ℝ) = (2 : ℝ) ^ 44 by norm_num [snParams], Fin.prod_univ_one,
          Real.exp_zero]
        norm_num
        linarith)
      (fun _ => by
        simp only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_one, expApprox,
          show (snParams 1).Δ 0 = (2 : ℝ) ^ 34 from rfl]
        norm_num
        linarith)
      0 0 100 (fun _ => 0) (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hz0)
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he _ => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp he
        simp)
      (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hz0)
      (fun h _ => absurd h (by decide))

private theorem snLN_errs_lt :
    let E_in := ((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)
    ckksRmsNormErr (snParams 2) 1 0 (1 / 2) 2 (1 / 2) (1 / 2) E_in < (2 : ℝ) ^ 26 ∧
    ckksLayerNormErr (snParams 2) 1 0 (1 / 2) 2 (1 / 2) (1 / 2) E_in < (2 : ℝ) ^ 26 ∧
    ckksRmsNormErr (snParams 2) 0 0 (1 / 2) 2 (1 / 2) (1 / 2) E_in < (2 : ℝ) ^ 26 := by
  have hsqrt2_nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt2_lo : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2_hi : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt2_lo
  have hinv_nn : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr hsqrt2_nn
  have hsqrt2_abs : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg hsqrt2_nn
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [ckksLayerNormErr, ckksRmsNormErr, ckksInvSqrtErr, ckksWilkesLoopErr,
      ckksTotalSumsErr, dropLevelsErr, dropErr, linCombErr, mulRescaleErr, rescaleNoise,
      snParams, one_ne_zero, ↓reduceIte, Fin.sum_univ_one]
     norm_num
     simp only [hsqrt2_abs]
     nlinarith)

private theorem snLN_shift_gap (t : ℝ) (ht2 : t ^ 2 = 2) :
    let x' : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then t else -t
    (∀ j, |x' j| ≤ 2) ∧
      (∑ i : Fin (2 ^ 2 / 2), x' i) / (2 ^ 2 / 2 : ℕ) = 0 ∧
      (∑ i : Fin (2 ^ 2 / 2), x' i ^ 2) / (2 ^ 2 / 2 : ℕ) + 1 = 3 ∧
      (4 / 5 : ℝ) < |rmsNorm 1 x' ⟨0, by decide⟩ - 0| ∧
      |rmsNorm 1 x' ⟨0, by decide⟩| * (1 / 2 : ℝ) ≤ 1 / 2 := by
  intro x'
  have ht_abs : |t| ≤ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hx_bd : ∀ j, |x' j| ≤ 2 := fun j => by
    fin_cases j <;> simp only [x', Nat.one_ne_zero, ↓reduceIte, abs_neg] <;> exact ht_abs
  have hmean : (∑ i : Fin (2 ^ 2 / 2), x' i) / (2 ^ 2 / 2 : ℕ) = 0 := by
    simp only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero, Fin.val_one,
      Nat.one_ne_zero, ↓reduceIte]
    ring
  have hms : (∑ i : Fin (2 ^ 2 / 2), x' i ^ 2) / (2 ^ 2 / 2 : ℕ) + 1 = 3 := by
    simp only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero, Fin.val_one,
      Nat.one_ne_zero, ↓reduceIte, neg_sq, ht2]
    norm_num
  have hrms_sq : |rmsNorm 1 x' ⟨0, by decide⟩| ^ 2 = 2 / 3 := by
    rw [rmsNorm, hms, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    simp only [x', ↓reduceIte, ht2]
  have hgt : (4 / 5 : ℝ) < |rmsNorm 1 x' ⟨0, by decide⟩ - 0| := by
    rw [sub_zero]
    nlinarith [abs_nonneg (rmsNorm 1 x' ⟨0, by decide⟩)]
  have hle1 : |rmsNorm 1 x' ⟨0, by decide⟩| ≤ 1 := by
    nlinarith [abs_nonneg (rmsNorm 1 x' ⟨0, by decide⟩)]
  exact ⟨hx_bd, hmean, hms, hgt, by linarith⟩

private theorem snLN_ksLen_sum_r1 : ∑ k : Fin (2 * 1 + 1),
    (snParams 2).ksLen (if k.val = 0 then 0 + 1
      else if k.val = 1 then 0 + 2
      else if k.val < 2 * 1 then 0 + 2 + k.val
      else 0 + 2 * 1 + 3) = 47 := by decide

private theorem snLN_r1_common :
    let x' : Fin (2 ^ 2 / 2) → ℝ := fun j =>
      if j.val = 0 then (embedInt (pow_ne_zero 2 two_ne_zero) snU ⟨0, by decide⟩).re
      else -(embedInt (pow_ne_zero 2 two_ne_zero) snU ⟨0, by decide⟩).re
    (∀ j, (embedInt (pow_ne_zero 2 two_ne_zero) snLNShiftPoly j).im = 0) ∧
    (∀ k j, (0 : ℝ) +
      (embedInt (pow_ne_zero 2 two_ne_zero) snLNShiftPoly j).re / (snParams 2).Δ k = x' j) ∧
    (∀ j, |x' j| ≤ 2) ∧
    (∑ i : Fin (2 ^ 2 / 2), x' i) / (2 ^ 2 / 2 : ℕ) = 0 ∧
    (∑ i : Fin (2 ^ 2 / 2), x' i ^ 2) / (2 ^ 2 / 2 : ℕ) + 1 = 3 ∧
    (4 / 5 : ℝ) < |rmsNorm 1 x' ⟨0, by decide⟩ - 0| ∧
    |rmsNorm 1 x' ⟨0, by decide⟩| * (1 / 2 : ℝ) ≤ 1 / 2 ∧
    Real.sqrt (1 / 2 : ℝ) * (Real.sqrt (1 / 2 : ℝ))⁻¹ = 1 ∧
    (snParams 2).Δ 0 = (2 : ℝ) ^ 34 ∧
    ((snParams 2).q 0 : ℝ) = (2 : ℝ) ^ 44 ∧
    rmsNorm 1 (fun _ : Fin (2 ^ 2 / 2) => (0 : ℝ)) ⟨0, by decide⟩ = 0 ∧
    (∀ p ∈ witMaxSortCoinLaw.support, ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) p j‖ ≤ ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) := by
  obtain ⟨hreal, hr0, hr1⟩ := snLNShiftPoly_embed
  obtain ⟨hx', hmean, hms', hgt, hle⟩ := snLN_shift_gap _ snU_embed.1
  refine ⟨hreal, fun k j => ?_, hx', hmean, hms', hgt, hle,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', rfl, by norm_num [snParams],
    by simp [rmsNorm], fun p hp => norm_embedInt_le (pow_ne_zero 2 two_ne_zero) p fun i => by
      exact_mod_cast snCoinPolyLaw_supp p hp i⟩
  fin_cases j <;> simp only [zero_add, snParams, Nat.one_ne_zero, ↓reduceIte, hr0, hr1] <;>
    field_simp

-- Non-degenerate `m = 2, r = 1, ℓ = 0, s = 1/2, ε = 1, x = 0, ε_out = 1/2` RMSNorm witness:
-- `< 1` under fair `±1` coin laws (`σ = 1`, `B = 5`) and exact `= 1` under `snLNShiftPoly`.
private example :
    (ckksRmsNormDecodeErrorGame (snParams 2) 1 0 witMaxSortCoinLaw witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) witMaxSortCoinLaw (1 / 2) 1 (fun _ => 0) (1 / 2)).succProbability
        < 1 ∧
    (ckksRmsNormDecodeErrorGame (snParams 2) 1 0 witMaxSortCoinLaw
      (witMaxSortCoinLaw.map (· + snLNShiftPoly)) (fun _ => witMaxSortCoinLaw) witMaxSortCoinLaw
      (1 / 2) 1 (fun _ => 0) (1 / 2)).succProbability = 1 := by
  obtain ⟨hreal, hxeq, hx', -, hms', hgt, hle, hinv_eq, hΔ0, hq0, hrms0, hin_e⟩ := snLN_r1_common
  have hER := snLN_errs_lt.1
  have hnowrap : (snParams 2).Δ 0 * (2 * (Real.sqrt (1 / 2) *
      (if (1 : ℕ) = 0 then 1 else (Real.sqrt (1 / 2))⁻¹))) +
      ckksRmsNormErr (snParams 2) 1 0 (1 / 2) 2 (1 / 2) (1 / 2)
        (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < ((snParams 2).q 0 : ℝ) / 2 := by
    simp only [one_ne_zero, ↓reduceIte, hinv_eq, mul_one, hΔ0, hq0]
    linarith
  refine ⟨lt_of_le_of_lt (succProbability_ckksRmsNormDecodeErrorGame_le_of_subgaussian
      (r := 1) (ℓ := 0) (B_in := 5) (snParams 2) witCoin
      (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
      witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
      witCoin (fun _ _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1
      witCoin (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool) 1 (1 / 2) 1 (fun _ => 0)
      (B := 2) (c_lo := 1 / 2) (M_b := 1 / 2) (ε_out := 1 / 2) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ h => absurd h one_ne_zero) (fun _ _ => by norm_num)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (fun _ => hnowrap)
      (fun _ => by
        simp only [rmsNorm, zero_div, abs_zero, zero_mul, add_zero, hΔ0]
        linarith)
      (fun _ => snSubgaussian) (fun _ => snSubgaussian) (fun _ _ => snSubgaussian)
      (fun _ _ => snSubgaussian))
      (by
        rw [snLN_ksLen_sum_r1]
        simp only [snParams, Nat.reduceEqDiff, ↓reduceIte, ne_eq, not_false_eq_true, ← add_mul,
          ← Nat.cast_add]
        exact snTail_lt_one _ (by decide)),
    succProbability_ckksRmsNormDecodeErrorGame_shift_eq_one (r := 1) (ℓ := 0) (snParams 2)
      witMaxSortCoinLaw witMaxSortCoinLaw (fun _ => witMaxSortCoinLaw) witMaxSortCoinLaw (1 / 2) 1
      (fun _ => 0) snLNShiftPoly ⟨0, by decide⟩ (B := 2) (c_lo := 1 / 2) (M_b := 1 / 2)
      (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) (by norm_num) hreal
      (fun j => by simpa only [hxeq] using hx' j) (fun h => absurd h one_ne_zero)
      (fun _ => by norm_num)
      (fun _ => by
        simp only [hxeq, hms']
        norm_num)
      (fun _ => by
        simp only [hxeq, hms']
        norm_num)
      (fun _ => by
        simp only [hxeq, hms']
        norm_num)
      hnowrap
      (by
        dsimp only
        simp only [hxeq, hrms0, hΔ0]
        rw [hms', show |(1 / 2 : ℝ) * 3 - 1| ^ 2 ^ 1 = 1 / 4 by norm_num, sub_zero,
          show ((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ) = 22 by norm_num,
          show (2 : ℝ) ^ 34 = 17179869184 by norm_num]
        rw [sub_zero] at hgt
        norm_num at hER
        linarith [hgt, hle])
      snCoinPolyLaw_supp hin_e (fun _ => snCoinPolyLaw_supp) (fun _ _ => snCoinPolyLaw_supp)⟩

-- Non-degenerate `m = 2, r = 1, ℓ = 0, s = 1/2, ε = 1, x = 0, ε_out = 1/2` LayerNorm witness:
-- `< 1` under fair `±1` coin laws (`σ = 1`, `B = 5`) and exact `= 1` under `snLNShiftPoly`.
private example :
    (ckksLayerNormDecodeErrorGame (snParams 2) 1 0 witMaxSortCoinLaw witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) witMaxSortCoinLaw witMaxSortCoinLaw (1 / 2) 1 (fun _ => 0)
      (1 / 2)).succProbability < 1 ∧
    (ckksLayerNormDecodeErrorGame (snParams 2) 1 0 witMaxSortCoinLaw
      (witMaxSortCoinLaw.map (· + snLNShiftPoly)) (fun _ => witMaxSortCoinLaw) witMaxSortCoinLaw
      witMaxSortCoinLaw (1 / 2) 1 (fun _ => 0) (1 / 2)).succProbability = 1 := by
  obtain ⟨hreal, hxeq, hx', hmean, hms', hgt, hle, hinv_eq, hΔ0, hq0, hrms0, hin_e⟩ :=
    snLN_r1_common
  have hEL := snLN_errs_lt.2.1
  have hnowrap : (snParams 2).Δ 0 * ((2 * 2) * (Real.sqrt (1 / 2) *
      (if (1 : ℕ) = 0 then 1 else (Real.sqrt (1 / 2))⁻¹))) +
      ckksLayerNormErr (snParams 2) 1 0 (1 / 2) 2 (1 / 2) (1 / 2)
        (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < ((snParams 2).q 0 : ℝ) / 2 := by
    simp only [one_ne_zero, ↓reduceIte, hinv_eq, mul_one, hΔ0, hq0]
    linarith
  let uB : Fin (2 ^ 2) → PMF Bool := fun _ => Cslib.Probability.PMF.uniformOfFintype Bool
  refine ⟨lt_of_le_of_lt (succProbability_ckksLayerNormDecodeErrorGame_le_of_subgaussian
      (r := 1) (ℓ := 0) (B_in := 5) (snParams 2) witCoin uB 1 witCoin uB 1
      witCoin (fun _ => uB) 1 witCoin uB 1 witCoin uB 1 (1 / 2) 1 (fun _ => 0)
      (B := 2) (c_lo := 1 / 2) (M_b := 1 / 2) (ε_out := 1 / 2) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ h => absurd h one_ne_zero) (fun _ _ => by norm_num)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (fun _ => hnowrap)
      (fun _ => by
        simp only [layerNorm, rmsNorm, sub_zero, Finset.sum_const_zero, zero_div, hΔ0]
        linarith)
      (fun _ => snSubgaussian) (fun _ => snSubgaussian) (fun _ _ => snSubgaussian)
      (fun _ => snSubgaussian) (fun _ _ => snSubgaussian))
      (by
        rw [snLN_ksLen_sum_r1]
        simp only [snParams, Nat.reduceEqDiff, ↓reduceIte, ne_eq, not_false_eq_true, ← add_mul,
          ← Nat.cast_add]
        exact snTail_lt_one _ (by decide)),
    succProbability_ckksLayerNormDecodeErrorGame_shift_eq_one (r := 1) (ℓ := 0) (snParams 2)
      witMaxSortCoinLaw witMaxSortCoinLaw (fun _ => witMaxSortCoinLaw) witMaxSortCoinLaw
      witMaxSortCoinLaw (1 / 2) 1 (fun _ => 0) snLNShiftPoly ⟨0, by decide⟩ (B := 2)
      (c_lo := 1 / 2) (M_b := 1 / 2) (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) (by norm_num) hreal
      (fun j => by simpa only [hxeq] using hx' j) (fun h => absurd h one_ne_zero)
      (fun _ => by norm_num)
      (fun _ => by
        dsimp only
        simp only [hxeq, hmean, sub_zero, hms']
        norm_num)
      (fun _ => by
        dsimp only
        simp only [hxeq, hmean, sub_zero, hms']
        norm_num)
      (fun _ => by
        dsimp only
        simp only [hxeq, hmean, sub_zero, hms']
        norm_num)
      hnowrap
      (by
        dsimp only
        simp only [hxeq, layerNorm, hmean, sub_zero, Finset.sum_const_zero, zero_div, hΔ0, hms',
          hrms0, show |(1 / 2 : ℝ) * 3 - 1| ^ 2 ^ 1 = 1 / 4 by norm_num,
          show ((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ) = 22 by norm_num,
          show (2 : ℝ) ^ 34 = 17179869184 by norm_num]
        rw [sub_zero] at hgt
        norm_num at hEL
        linarith [hgt, hle])
      snCoinPolyLaw_supp hin_e (fun _ => snCoinPolyLaw_supp) (fun _ => snCoinPolyLaw_supp)
      (fun _ _ => snCoinPolyLaw_supp)⟩

-- Rotation-free `r = 0, m = 2` RMSNorm boundary accepting any universal unbounded `rotAny`.
private example (rotAny : PMF (Negacyclic ℤ (2 ^ 2))) :
    (ckksRmsNormDecodeErrorGame (snParams 2) 0 0 witMaxSortCoinLaw witMaxSortCoinLaw
      (fun _ => witMaxSortCoinLaw) rotAny (1 / 2) 1 (fun _ => 0) (1 / 2)).succProbability < 1 := by
  have hER0 := snLN_errs_lt.2.2
  have hsum0 : ∑ k : Fin (2 * 0 + 1),
      (snParams 2).ksLen (if k.val = 0 then 0 + 1
        else if k.val = 1 then 0 + 2
        else if k.val < 2 * 0 then 0 + 2 + k.val
        else 0 + 2 * 0 + 3) = 9 := by decide
  refine lt_of_le_of_lt (succProbability_ckksRmsNormDecodeErrorGame_le (snParams 2)
    witMaxSortCoinLaw witMaxSortCoinLaw (fun _ => witMaxSortCoinLaw) rotAny (1 / 2) 1 (fun _ => 0)
    (B := 2) (c_lo := 1 / 2) (M_b := 1 / 2) (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) (ε_out := 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    (fun _ h => absurd rfl h)
    (fun _ => by
      simp only [↓reduceIte, mul_one, show (snParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl,
        show ((snParams 2).q 0 : ℝ) = (2 : ℝ) ^ 44 by norm_num [snParams]]
      nlinarith [Real.sqrt_le_one.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)])
    (fun _ => by
      simp only [rmsNorm, zero_div, abs_zero, zero_mul, add_zero,
        show (snParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl]
      linarith)
    _ _ 100 _ (fun _ => toOuterMeasure_polyOfCoeffLaw_mul_le witCoin _ 1 5 snSubgaussian)
    (fun _ => toOuterMeasure_embed_poly_le _ witCoin 1 snSubgaussian)
    (fun _ _ => toOuterMeasure_polyOfCoeffLaw_mul_le witCoin _ 1 5 snSubgaussian)
    (fun _ h => absurd rfl h)) ?_
  have hrew : (if (2 : ℕ) = 0 then (0 : ℝ≥0)
      else ((2 ^ 2 : ℕ) : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
        ((2 ^ 2 : ℕ) : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
        ∑ k : Fin (2 * 0 + 1),
          ((snParams 2).ksLen (if k.val = 0 then 0 + 1
            else if k.val = 1 then 0 + 2
            else if k.val < 2 * 0 then 0 + 2 + k.val
            else 0 + 2 * 0 + 3) : ℝ≥0) *
            (((2 ^ 2 : ℕ) : ℝ≥0) *
              Real.toNNReal (2 *
                Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
        if (0 : ℕ) ≠ 0 then ((2 - 1 : ℕ) : ℝ≥0) *
          ((snParams 2).ksLen (0 + 2 * 0 + 2) : ℝ≥0) * 100 else 0) =
      ((44 : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) := by
    simp only [Nat.reduceEqDiff, ↓reduceIte, ne_eq, not_true_eq_false, add_zero,
      ← mul_assoc, ← Finset.sum_mul, ← Nat.cast_sum]
    rw [hsum0]
    ring
  rw [hrew]
  exact snTail_lt_one 44 (by decide)

-- Single-slot `m = 1` rotation-free LayerNorm boundary accepting arbitrary `rotM₁, rotR₁`.
private example (rotM₁ rotR₁ : PMF (Negacyclic ℤ (2 ^ 1))) :
    (ckksLayerNormDecodeErrorGame (snParams 1) 1 0 (PMF.pure 0) (PMF.pure 0)
      (fun _ => PMF.pure 0) rotM₁ rotR₁ (1 / 2) 1 (fun _ => 0) 1).succProbability = 0 := by
  have hz1 : ∀ e ∈ (PMF.pure (0 : Negacyclic ℤ (2 ^ 1))).support,
      ∀ i, |e.coeffs i| ≤ ((snParams 1).kskBound : ℤ) := fun e he i => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp he
    simp [snParams]
  have hsqrt2_nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt2_lo : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2_hi : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt2_lo
  have hinv_nn : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr hsqrt2_nn
  have hE1 : ckksLayerNormErr (snParams 1) 1 0 (1 / 2) 0 (1 / 2) (1 / 2)
      (((2 ^ 1 : ℕ) : ℝ) / 2 + 0) < (2 : ℝ) ^ 26 := by
    simp only [ckksLayerNormErr, ckksRmsNormErr, ckksInvSqrtErr, ckksWilkesLoopErr,
      ckksTotalSumsErr, dropLevelsErr, dropErr, linCombErr, mulRescaleErr, rescaleNoise,
      snParams, one_ne_zero, ↓reduceIte, Fin.sum_univ_one]
    norm_num
    simp only [abs_of_nonneg hsqrt2_nn]
    nlinarith
  refine le_antisymm ?_ zero_le
  simpa only [Nat.one_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
    Nat.sub_self, Nat.cast_zero, zero_mul, ite_self] using
    succProbability_ckksLayerNormDecodeErrorGame_le (r := 1) (ℓ := 0) (snParams 1)
      (PMF.pure 0) (PMF.pure 0) (fun _ => PMF.pure 0) rotM₁ rotR₁ (1 / 2) 1 (fun _ => 0)
      (B := 0) (c_lo := 1 / 2) (M_b := 1 / 2) (E_in := 0) (ε_out := 1)
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ h => absurd h one_ne_zero)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (fun _ _ => by norm_num)
      (fun _ => by
        simp only [mul_zero, zero_mul, zero_add,
          show ((snParams 1).q 0 : ℝ) = (2 : ℝ) ^ 44 by norm_num [snParams]]
        linarith)
      (fun _ => by
        simp only [layerNorm, rmsNorm, sub_zero, Finset.sum_const_zero, zero_div,
          show (snParams 1).Δ 0 = (2 : ℝ) ^ 34 from rfl]
        norm_num
        linarith)
      0 0 100 100 (fun _ => 0) (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hz1)
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he _ => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp he
        simp)
      (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hz1)
      (fun h => absurd h (by decide)) (fun h _ => absurd h (by decide))

end SoftmaxAndLayerNormNoiseWitnesses

section SlotArgmaxWitnesses

private noncomputable def argmaxWitParams : LeveledParams 3 where
  q k := 2 ^ (180 + 160 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 160
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show 180 + 160 * (k + 1) = (180 + 160 * k) + 160 by ring,
      pow_add (2 : ℝ) (180 + 160 * k) 160,
      div_mul_cancel_left₀ (by positivity),
      show ((2 : ℝ) ^ 160) ^ 2 = (2 : ℝ) ^ 160 * (2 : ℝ) ^ 160 by ring,
      inv_mul_cancel_left₀ (by positivity)]
  b := 1
  ksLen k := 180 + 160 * k
  q_le_gadget k := le_of_eq (congrArg (2 ^ ·) (mul_one _).symm)
  kskBound := 1
  secretBound := 1
  freshBound := 12

private def argmaxWitKey : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, -1, 1, 0]

private def argmaxWitNoise : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs ![0, 1, 0, -1, 1, 0, -1, 0]

private def argmaxWitNoise₂ : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs ![-1, 0, 1, 0, 0, 1, 0, -1]

private noncomputable def argmaxWitMask (k : ℕ) :
    Negacyclic (ZMod (argmaxWitParams.q k)) (2 ^ 3) :=
  Negacyclic.ofCoeffs ![2, 9, 4, 13, 7, 3, 11, 5]

private noncomputable def argmaxWitMask₂ (k : ℕ) :
    Negacyclic (ZMod (argmaxWitParams.q k)) (2 ^ 3) :=
  Negacyclic.ofCoeffs ![5, 1, 8, 3, 12, 6, 2, 9]

private noncomputable def argmaxWitX : Fin (2 ^ 3 / 2) → ℝ := fun j =>
  match j.val with
  | 0 => -(1 / 4)
  | 1 => 3 / 8
  | 2 => 0
  | _ => -(1 / 8)

private noncomputable def argmaxWitV : Fin (2 ^ 3 / 2) → ℝ := fun j =>
  match j.val with
  | 0 => 1 / 8
  | 1 => 1 / 2
  | 2 => -(1 / 4)
  | _ => 0

private theorem argmax_ks_le {ℓ : ℕ} (hℓ : ℓ ≤ 90) :
    ((2 ^ 3 : ℕ) : ℝ) * (argmaxWitParams.ksLen ℓ : ℝ) * ((2 ^ 3 : ℕ) : ℝ) *
      ((2 ^ argmaxWitParams.b - 1 : ℕ) : ℝ) * (argmaxWitParams.kskBound : ℝ) ≤ (2 : ℝ) ^ 20 := by
  have hl : (argmaxWitParams.ksLen ℓ : ℝ) ≤ 14800 := by
    exact_mod_cast (by omega : 180 + 160 * ℓ ≤ 14800)
  norm_num [argmaxWitParams] at hl ⊢
  linarith

private noncomputable def argmaxCfg : Pow2ErrCfg 3 where
  P := argmaxWitParams
  a := 180
  s := 160
  maxℓ := 89
  rn := 36
  Emax := 2 ^ 145
  hq _ := rfl
  hΔ _ := rfl
  hrn_eq := by norm_num [rescaleNoise, rescaleNoiseOfBound, argmaxWitParams]
  hrn0 := by norm_num
  hks ℓ' hℓ' := (argmax_ks_le (ℓ := ℓ' + 1) (by omega)).trans (by norm_num)
  hEmax_half := by norm_num
  hEmax := by norm_num
  hcap_b := by norm_num
  hrn_cap := by norm_num
  hs30 := by decide

private theorem argmax_cmp_le {k ℓ : ℕ} {E B : ℝ} (hℓ : ℓ + 3 * (k + 1) ≤ 89)
    (hE0 : 0 ≤ E) (hEB : E ≤ B) (hBlo : (2 : ℝ) ^ 24 ≤ B)
    (hBhi : (16 : ℝ) ^ k * B ≤ (2 : ℝ) ^ 145) :
    0 ≤ ckksCompareErr argmaxWitParams k ℓ E ∧
      ckksCompareErr argmaxWitParams k ℓ E ≤ (16 : ℝ) ^ (k + 1) * B := by
  have hiter (j : ℕ) : ∀ ℓ' {E' B' : ℝ}, ℓ' + 3 * j ≤ 89 → 0 ≤ E' → E' ≤ B' →
      (2 : ℝ) ^ 24 ≤ B' → (16 : ℝ) ^ j * B' ≤ (2 : ℝ) ^ 145 →
      0 ≤ ckksIterSignErr argmaxWitParams j ℓ' E' ∧
        ckksIterSignErr argmaxWitParams j ℓ' E' ≤ (16 : ℝ) ^ j * B' := by
    induction j with
    | zero =>
      exact fun _ _ _ _ h0 h1 _ _ => ⟨h0, by simpa only [ckksIterSignErr, pow_zero, one_mul]⟩
    | succ j ih =>
      intro ℓ' E' B' hl h0 h1 hlo hhi
      have hB' : B' ≤ (2 : ℝ) ^ 145 :=
        (le_mul_of_one_le_left (by linarith [show (0 : ℝ) ≤ 2 ^ 24 by positivity])
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))).trans hhi
      have hs := pow2_sign_step_le argmaxCfg (ℓ := ℓ' + 3 * j) (c0 := 400)
        (by change _ ≤ 89; omega) h0 (h1.trans hB') (by norm_num [argmaxCfg])
      have hst : ckksChebBSGSErr argmaxWitParams 1 1 (ℓ' + 3 * j) E' signStepCoeffs ≤ 16 * B' := by
        dsimp only [argmaxCfg] at hs
        linarith [hs.2]
      obtain ⟨hlo', hbd'⟩ := ih ℓ' (by omega) hs.1 hst (by linarith)
        ((show (16 : ℝ) ^ j * (16 * B') = (16 : ℝ) ^ (j + 1) * B' by rw [pow_succ]; ring) ▸ hhi)
      exact ⟨hlo', hbd'.trans_eq (by rw [pow_succ]; ring)⟩
  obtain ⟨hi0, hi1⟩ := hiter k (ℓ + 3) (by omega) hE0 hEB hBlo hBhi
  have hc := pow2_comp_step_le argmaxCfg (ℓ := ℓ) (c0 := 350)
    (by change _ ≤ 89; omega) hi0 (hi1.trans hBhi) (by norm_num [argmaxCfg])
  dsimp only [argmaxCfg] at hc
  have hlo' : (2 : ℝ) ^ 24 ≤ (16 : ℝ) ^ k * B :=
    hBlo.trans (le_mul_of_one_le_left (by linarith [show (0 : ℝ) ≤ 2 ^ 24 by positivity])
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)))
  exact ⟨hc.1, (hc.2.trans (by linarith) : _ ≤ 16 * ((16 : ℝ) ^ k * B)).trans_eq
    (by rw [pow_succ']; ring)⟩

private theorem argmax_max_step_le {ℓ : ℕ} {E B : ℝ} (hℓ : ℓ ≤ 60) (hE0 : 0 ≤ E) (hEB : E ≤ B)
    (hBlo : (2 : ℝ) ^ 24 ≤ B) (hBhi : B ≤ (2 : ℝ) ^ 100) :
    let E_rot := E + ((2 ^ 3 : ℕ) : ℝ) * (argmaxWitParams.ksLen (ℓ + 25) : ℝ) *
      ((2 ^ 3 : ℕ) : ℝ) * ((2 ^ argmaxWitParams.b - 1 : ℕ) : ℝ) * (argmaxWitParams.kskBound : ℝ)
    let E_out := dropLevelsErr argmaxWitParams (1 / 2) 25 ℓ E_rot +
      ckksReluErr argmaxWitParams 7 ℓ (E + E_rot)
    0 ≤ E_out ∧ E_out ≤ (2 : ℝ) ^ 36 * B := by
  intro E_rot E_out
  have hB0 : 0 ≤ B := by linarith [show (0 : ℝ) ≤ 2 ^ 24 by positivity]
  have hks := argmax_ks_le (ℓ := ℓ + 25) (by omega)
  have hks0 : (0 : ℝ) ≤ ((2 ^ 3 : ℕ) : ℝ) * (argmaxWitParams.ksLen (ℓ + 25) : ℝ) *
      ((2 ^ 3 : ℕ) : ℝ) * ((2 ^ argmaxWitParams.b - 1 : ℕ) : ℝ) *
      (argmaxWitParams.kskBound : ℝ) := by
    simp only [argmaxWitParams]
    positivity
  have hdb := pow2_dropLevelsErr_le argmaxCfg (ℓ := ℓ) 25 (M := 1 / 2) (E := E_rot)
    (by norm_num) (by linarith) (by
      dsimp only [argmaxCfg]
      linarith [show (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ 160 by norm_num,
        show (2 : ℝ) ^ 100 ≤ (2 : ℝ) ^ 159 by norm_num])
  have hda := pow2_dropLevelsErr_le argmaxCfg (ℓ := ℓ + 1) 24 (M := 1) (E := E + E_rot)
    zero_le_one (by linarith) (by
      dsimp only [argmaxCfg]
      linarith [show (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ 160 by norm_num,
        show (2 : ℝ) ^ 100 ≤ (2 : ℝ) ^ 158 by norm_num])
  dsimp only [argmaxCfg] at hdb hda
  have hcm := argmax_cmp_le (k := 7) (ℓ := ℓ + 1) (E := E + E_rot) (B := 4 * B) (by omega)
    (by linarith) (by linarith) (by linarith) (by
      have h16 : (16 : ℝ) ^ 7 * (4 * B) = (2 : ℝ) ^ 30 * B := by ring
      have hbd : (2 : ℝ) ^ 30 * (2 : ℝ) ^ 100 ≤ (2 : ℝ) ^ 145 := by norm_num
      linarith [mul_le_mul_of_nonneg_left hBhi (by positivity : (0 : ℝ) ≤ 2 ^ 30)])
  have hrl := pow2_mulRescaleErr_le argmaxCfg (ℓ := ℓ) (by change ℓ ≤ 89; omega)
    (M₁ := 1) (M₂ := 1) zero_le_one zero_le_one hda.1 hcm.1
  dsimp only [argmaxCfg] at hrl
  have h16_8 : (16 : ℝ) ^ (7 + 1) = (2 : ℝ) ^ 32 := by norm_num
  rw [h16_8] at hcm
  have hsq : dropLevelsErr argmaxWitParams 1 24 (ℓ + 1) (E + E_rot) *
      ckksCompareErr argmaxWitParams 7 (ℓ + 1) (E + E_rot) / (2 : ℝ) ^ 160 ≤ B := by
    have h1 : dropLevelsErr argmaxWitParams 1 24 (ℓ + 1) (E + E_rot) ≤ 5 * B := by linarith [hda.2]
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul h1 hcm.2 hcm.1 (by positivity)
    have hb1 := mul_le_mul_of_nonneg_left hBhi hB0
    have hc1 : (5 : ℝ) * (2 : ℝ) ^ 32 * 4 * (2 : ℝ) ^ 100 ≤ (2 : ℝ) ^ 160 := by norm_num
    nlinarith
  exact ⟨add_nonneg hdb.1 hrl.1, by
    change dropLevelsErr argmaxWitParams (1 / 2) 25 ℓ E_rot +
      mulRescaleErr argmaxWitParams ℓ 1 1 (dropLevelsErr argmaxWitParams 1 24 (ℓ + 1) (E + E_rot))
        (ckksCompareErr argmaxWitParams 7 (ℓ + 1) (E + E_rot)) ≤ _
    linarith [hdb.2, hda.2, hcm.2, hrl.2, hsq]⟩

private theorem argmax_w1_bounds :
    ckksSlotMaxErr argmaxWitParams 7 31 (2 ^ 24) ≤ (2 : ℝ) ^ 142 ∧
      ckksSlotArgmaxErr argmaxWitParams 7 9 1 (2 ^ 24) ≤ (2 : ℝ) ^ 142 ∧
      ckksSlotArgmaxSelectErr argmaxWitParams 7 9 0 (1 / 2) (2 ^ 24) 12 ≤ (2 : ℝ) ^ 142 := by
  have hs0 := argmax_max_step_le (ℓ := 56) (E := (2 : ℝ) ^ 24) (B := (2 : ℝ) ^ 24)
    (by decide) (by positivity) le_rfl le_rfl (by norm_num)
  have hs1 := argmax_max_step_le (ℓ := 31) (B := (2 : ℝ) ^ 60)
    (by decide) hs0.1 (hs0.2.trans_eq (by norm_num)) (by norm_num) (by norm_num)
  have hEmax : 0 ≤ ckksSlotMaxErr argmaxWitParams 7 31 (2 ^ 24) ∧
      ckksSlotMaxErr argmaxWitParams 7 31 (2 ^ 24) ≤ (2 : ℝ) ^ 96 :=
    ⟨hs1.1, hs1.2.trans_eq (by norm_num)⟩
  have hdal := pow2_dropLevelsErr_le argmaxCfg (ℓ := 31) 50 (M := 1 / 2) (E := (2 : ℝ) ^ 24)
    (by norm_num) (by positivity) (by dsimp only [argmaxCfg]; norm_num)
  dsimp only [argmaxCfg] at hdal
  have hdal_bd : dropLevelsErr argmaxWitParams (1 / 2) 50 31 (2 ^ 24) ≤ (2 : ℝ) ^ 25 := by
    have hnum : (2 : ℝ) ^ 24 + (50 : ℕ) * (1 / 2 / 2 + (36 + 1)) ≤ (2 : ℝ) ^ 25 := by norm_num
    exact hdal.2.trans hnum
  have hsum : (2 : ℝ) ^ 25 + 1 / 2 + (2 : ℝ) ^ 96 ≤ (2 : ℝ) ^ 97 := by norm_num
  have hEarg := argmax_cmp_le (k := 9) (ℓ := 1)
    (E := (dropLevelsErr argmaxWitParams (1 / 2) 50 31 (2 ^ 24) + 1 / 2) +
      ckksSlotMaxErr argmaxWitParams 7 31 (2 ^ 24))
    (B := (2 : ℝ) ^ 97) (by decide) (add_nonneg (add_nonneg hdal.1 (by norm_num)) hEmax.1)
    ((add_le_add (add_le_add hdal_bd le_rfl) hEmax.2).trans hsum) (by norm_num) (by norm_num)
  have harg_bd : ckksSlotArgmaxErr argmaxWitParams 7 9 1 (2 ^ 24) ≤ (2 : ℝ) ^ 137 :=
    hEarg.2.trans_eq (by norm_num)
  have hsel_m := pow2_mulRescaleErr_le argmaxCfg (ℓ := 0) (by decide)
    (M₁ := 1) (M₂ := 1 / 2) zero_le_one (by norm_num) hEarg.1 (by norm_num : (0 : ℝ) ≤ 12)
  dsimp only [argmaxCfg] at hsel_m
  have hks0 : ((2 ^ 3 : ℕ) : ℝ) * ((argmaxWitParams.ksLen 0 * 2 ^ 3 *
      (2 ^ argmaxWitParams.b - 1) * argmaxWitParams.kskBound : ℕ) : ℝ) ≤ (2 : ℝ) ^ 20 := by
    norm_num [argmaxWitParams]
  refine ⟨hEmax.2.trans (by norm_num), harg_bd.trans (by norm_num), ?_⟩
  have hdiv : ckksSlotArgmaxErr argmaxWitParams 7 9 1 (2 ^ 24) * 12 / (2 : ℝ) ^ 160 ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [harg_bd, show (2 : ℝ) ^ 137 * 12 ≤ (2 : ℝ) ^ 160 by norm_num]
  have hsel_bd : mulRescaleErr argmaxWitParams 0 1 (1 / 2)
      (ckksSlotArgmaxErr argmaxWitParams 7 9 1 (2 ^ 24)) 12 ≤ (2 : ℝ) ^ 137 :=
    hsel_m.2.trans (by linarith [harg_bd, hdiv,
      show (1 : ℝ) * 12 + 1 / 2 * (2 : ℝ) ^ 137 + 1 + (36 + 1) ≤ (2 : ℝ) ^ 137 by norm_num])
  have hts : ckksSlotArgmaxSelectErr argmaxWitParams 7 9 0 (1 / 2) (2 ^ 24) 12 =
      4 * mulRescaleErr argmaxWitParams 0 1 (1 / 2)
        (ckksSlotArgmaxErr argmaxWitParams 7 9 1 (2 ^ 24)) 12 +
      3 * (((2 ^ 3 : ℕ) : ℝ) * ((argmaxWitParams.ksLen 0 * 2 ^ 3 *
        (2 ^ argmaxWitParams.b - 1) * argmaxWitParams.kskBound : ℕ) : ℝ)) := by
    dsimp only [ckksSlotArgmaxSelectErr, ckksTotalSumsErr]
    norm_num
  rw [hts]
  have hfin : (4 : ℝ) * (2 : ℝ) ^ 137 + 3 * (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 142 := by norm_num
  exact (add_le_add (mul_le_mul_of_nonneg_left hsel_bd (by norm_num))
    (mul_le_mul_of_nonneg_left hks0 (by norm_num))).trans hfin

-- Concrete `m = 3` (`4`-slot, 2-rotation-step, unique winner `i* = 1`, `γ = 3 / 8`) witness
-- instantiating `decrypt_ckksSlotMax_error_le`, `decrypt_ckksSlotArgmax_error_le` (`< 1 / 4` per
-- slot), and `decrypt_ckksSlotArgmaxSelect_error_le` (recovering `v 1 = 1 / 2` within `1 / 4`).
private example :
    let rotk : (r : Fin (3 - 1)) →
        KeySwitchKey (2 ^ 3)
          (argmaxWitParams.q
            ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1 - r.val) * (1 + 3 * (5 + 2 + 1))))
          (argmaxWitParams.ksLen
            ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1 - r.val) * (1 + 3 * (5 + 2 + 1)))) :=
      fun r =>
        let lv := (0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1 - r.val) * (1 + 3 * (5 + 2 + 1))
        kskEncrypt argmaxWitParams.b (castPoly argmaxWitKey)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
            (odd_powMod_five 3 (2 ^ r.val)) (castPoly argmaxWitKey))
          (fun _ => argmaxWitMask lv) (fun _ => argmaxWitNoise)
    let rlk : (k : ℕ) → KeySwitchKey (2 ^ 3) (argmaxWitParams.q k) (argmaxWitParams.ksLen k) :=
      fun k => kskEncrypt argmaxWitParams.b (castPoly argmaxWitKey) (castPoly argmaxWitKey ^ 2)
        (fun _ => argmaxWitMask k) (fun _ => argmaxWitNoise)
    let sumKeys : Fin (3 - 1) → KeySwitchKey (2 ^ 3) (argmaxWitParams.q 0)
        (argmaxWitParams.ksLen 0) :=
      fun r => kskEncrypt argmaxWitParams.b (castPoly argmaxWitKey)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
          (odd_powMod_five 3 (2 ^ r.val)) (castPoly argmaxWitKey))
        (fun _ => argmaxWitMask 0) (fun _ => argmaxWitNoise)
    let ct_x := encrypt (castPoly argmaxWitKey)
      (argmaxWitMask ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1) * (1 + 3 * (5 + 2 + 1))))
      (encode (m := 3) (by decide)
        (argmaxWitParams.Δ ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1) * (1 + 3 * (5 + 2 + 1))))
        (fun i => (argmaxWitX i : ℂ))) argmaxWitNoise
    let ct_v := encrypt (castPoly argmaxWitKey) (argmaxWitMask₂ (0 + 1))
      (encode (m := 3) (by decide) (argmaxWitParams.Δ (0 + 1)) (fun i => (argmaxWitV i : ℂ)))
      argmaxWitNoise₂
    (∀ j : Fin (2 ^ 3 / 2),
      ‖decrypt (pow_ne_zero 3 two_ne_zero) (argmaxWitParams.Δ (0 + 1 + 3 * (7 + 2 + 1)))
          (castPoly (q := argmaxWitParams.q (0 + 1 + 3 * (7 + 2 + 1))) argmaxWitKey)
          (ckksSlotMax argmaxWitParams rlk (5 + 2) (0 + 1 + 3 * (7 + 2 + 1)) rotk ct_x) j -
        (3 / 8 : ℂ)‖ < 1 / 4) ∧
    (∀ j : Fin (2 ^ 3 / 2),
      ‖decrypt (pow_ne_zero 3 two_ne_zero) (argmaxWitParams.Δ (0 + 1))
          (castPoly (q := argmaxWitParams.q (0 + 1)) argmaxWitKey)
          (ckksSlotArgmax argmaxWitParams rlk (5 + 2) (7 + 2) (0 + 1) (3 / 8) rotk ct_x) j -
        ((if j = ⟨1, by decide⟩ then 1 else 0 : ℝ) : ℂ)‖ < 1 / 4) ∧
    (∀ j : Fin (2 ^ 3 / 2),
      ‖decrypt (pow_ne_zero 3 two_ne_zero) (argmaxWitParams.Δ 0)
          (castPoly (q := argmaxWitParams.q 0) argmaxWitKey)
          (ckksSlotArgmaxSelect argmaxWitParams rlk (5 + 2) (7 + 2) 0 (3 / 8) rotk sumKeys
            ct_x ct_v) j -
        (1 / 2 : ℂ)‖ < 1 / 4) := by
  intro rotk rlk sumKeys ct_x ct_v
  have hn₁ : ∀ i, |argmaxWitNoise.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have hrlk : argmaxWitParams.ValidRelinKeys argmaxWitKey rlk :=
    ⟨fun i => by fin_cases i <;> decide, fun _ => ⟨_, isKSK_kskEncrypt _ _ _ _ _, fun _ => hn₁⟩⟩
  have hrotk : ValidSlotRotKeys argmaxWitParams argmaxWitKey (5 + 2) (0 + 1 + 3 * (7 + 2 + 1))
      (3 - 1) rotk := fun _ => ⟨_, isKSK_kskEncrypt _ _ _ _ _, fun _ => hn₁⟩
  have hEx := fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide)
    (argmaxWitParams.Δ ((0 + 1 + 3 * (7 + 2 + 1)) + (3 - 1) * (1 + 3 * (5 + 2 + 1)))) (B := 1)
    (fun i => (argmaxWitX i : ℂ)) argmaxWitNoise (fun i => by exact_mod_cast hn₁ i) j).trans
    (by norm_num : _ ≤ (2 : ℝ) ^ 24)
  have hEv := fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide)
    (argmaxWitParams.Δ (0 + 1)) (B := 1) (fun i => (argmaxWitV i : ℂ)) argmaxWitNoise₂
    (fun i => by fin_cases i <;> norm_num [argmaxWitNoise₂]) j).trans (by norm_num : _ ≤ (12 : ℝ))
  obtain ⟨hEmax_le, harg', hEsel⟩ := argmax_w1_bounds
  have hx : ∀ j, |argmaxWitX j| ≤ 1 / 2 := fun j => by fin_cases j <;> norm_num [argmaxWitX]
  have hv : ∀ j, |argmaxWitV j| ≤ 1 / 2 := fun j => by fin_cases j <;> norm_num [argmaxWitV]
  have hsep : ∀ j, j ≠ ⟨1, by decide⟩ → argmaxWitX j + 3 / 8 ≤ argmaxWitX ⟨1, by decide⟩ :=
    fun j hj => by fin_cases j <;> first | exact absurd rfl hj | norm_num [argmaxWitX]
  have hnw {ℓ : ℕ} {E : ℝ} (hE : E ≤ (2 : ℝ) ^ 142) :
      argmaxWitParams.Δ ℓ * 2 + E < (argmaxWitParams.q ℓ : ℝ) / 2 := by
    have h0 : argmaxWitParams.Δ ℓ * 2 + E < (argmaxWitParams.q 0 : ℝ) / 2 :=
      pow2_nowrap argmaxCfg (m_val := 2) (E := E) (by
        dsimp only [argmaxCfg]
        have hnum : (2 : ℝ) ^ 160 * 2 + (2 : ℝ) ^ 142 < (2 : ℝ) ^ 180 / 2 := by norm_num
        linarith)
    have hq : (argmaxWitParams.q 0 : ℝ) ≤ (argmaxWitParams.q ℓ : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 180 ≤ 180 + 160 * ℓ)
    linarith
  have hdiv {ℓ : ℕ} {E : ℝ} (hE : E ≤ (2 : ℝ) ^ 142) : E / argmaxWitParams.Δ ℓ ≤ 1 / 1000 :=
    (div_le_iff₀ (argmaxWitParams.Δ_pos ℓ)).2 (hE.trans (by norm_num [argmaxWitParams]))
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have hb := decrypt_ckksSlotMax_error_le argmaxWitParams argmaxWitKey rlk 5 2
      (0 + 1 + 3 * (7 + 2 + 1)) rotk (fun _ => hrlk) hrotk ct_x _ argmaxWitX
      (phase_encrypt _ _ _ _) hx hEx
      (by linarith [hnw (ℓ := 31) hEmax_le, show argmaxWitParams.Δ 31 = (2 : ℝ) ^ 160 from rfl])
      (δ := 1 / 8) (fun _ => by norm_num) j
    rw [le_antisymm (Finset.sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [argmaxWitX])
        ((show (3 / 8 : ℝ) = argmaxWitX ⟨1, by decide⟩ from rfl).trans_le
          (Finset.le_sup' argmaxWitX (Finset.mem_univ _))),
      show ((3 / 8 : ℝ) : ℂ) = 3 / 8 by norm_num] at hb
    exact lt_of_le_of_lt (hb.trans (add_le_add (hdiv hEmax_le) le_rfl)) (by norm_num)
  · exact lt_of_le_of_lt ((decrypt_ckksSlotArgmax_error_le argmaxWitParams argmaxWitKey rlk 5 2 7 2
      (0 + 1) (3 / 8) rotk hrlk hrotk ct_x _ argmaxWitX ⟨1, by decide⟩ (phase_encrypt _ _ _ _)
      (fun _ => hx) hsep (fun h => by omega) hEx
      (by linarith [hnw (ℓ := 1) harg', show argmaxWitParams.Δ 1 = (2 : ℝ) ^ 160 from rfl])
      (δ_max := 1 / 8) (fun _ => by norm_num) (by norm_num) j).trans
      (add_le_add (hdiv harg') le_rfl)) (by norm_num)
  · have hb := decrypt_ckksSlotArgmaxSelect_error_le argmaxWitParams argmaxWitKey rlk 5 2 7 2 0
      (3 / 8) rotk sumKeys (fun _ _ => argmaxWitNoise) hrlk hrotk
      (fun _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ => hn₁) ct_x ct_v _ _ argmaxWitX argmaxWitV
      ⟨1, by decide⟩ (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) (fun _ => hx) hv hsep
      (fun h => by omega) hEx hEv
      (by simpa only [show ((2 ^ 3 / 2 : ℕ) : ℝ) * (1 / 2) = 2 by norm_num]
        using hnw (ℓ := 0) hEsel)
      (δ_max := 1 / 8) (fun _ => by norm_num) (by norm_num) j
    rw [show argmaxWitV ⟨1, by decide⟩ = 1 / 2 from rfl,
      show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] at hb
    exact lt_of_le_of_lt (hb.trans (add_le_add (hdiv hEsel) le_rfl)) (by norm_num)

end SlotArgmaxWitnesses

section LogisticRegressionWitnesses

private theorem logReg_sig_le {ℓ : ℕ} (hℓ : ℓ ≤ 8) {B_z E_z : ℝ}
    (hBz0 : 0 ≤ B_z) (hBz : B_z ≤ 1 / 2) (hEz0 : 0 ≤ E_z) (hEz : E_z ≤ 10 ^ 7) :
    0 ≤ ckksSigmoidErr dyadicParams 1 1 (1 / 2) B_z (1 / 10) (ℓ + 2) E_z ∧
      ckksSigmoidErr dyadicParams 1 1 (1 / 2) B_z (1 / 10) (ℓ + 2) E_z ≤ E_z / 2 + 7000 := by
  dsimp only [ckksSigmoidErr, ckksScaledSigmoidErr, ckksExpErr, expBaseErr, repeatSquareErr,
    ckksInvErr, ckksInvLoopErr]
  simp only [Nat.zero_add, Nat.add_zero, pow_one, expApprox,
    show (∏ i : Fin 1, (1 + (1 / 10 : ℝ) ^ (2 ^ i.val))) = 1 + 1 / 10 by norm_num]
  have hb := pow2_linCombErr_le dyadicCfg (ℓ := ℓ + 2 + 1 + 1 + 1 + 1)
    (fun _ : Fin 1 => (1 : ℝ) / 2) hBz0 hEz0
  norm_num [dyadicCfg] at hb
  generalize linCombErr dyadicParams (ℓ + 2 + 1 + 1 + 1 + 1) _ B_z E_z = E_b at hb ⊢
  have he := dyadic_mulRescaleErr_le (ℓ := ℓ + 2 + 1 + 1 + 1) (by omega)
    (M₁ := 1 + B_z / 2) (M₂ := 1 + B_z / 2) (E₁ := E_b + 1 / 2) (E₂ := E_b + 1 / 2)
    (by linarith) (by linarith) (by linarith [hb.1]) (by linarith [hb.1])
  generalize mulRescaleErr dyadicParams (ℓ + 2 + 1 + 1 + 1) _ _ _ _ = E_e at he ⊢
  have he_sq : (E_b + 1 / 2) * (E_b + 1 / 2) ≤ 26000 * 2 ^ 30 := by nlinarith [hb.2, hEz]
  have he_ub : E_e ≤ (13 / 10 : ℝ) * E_z + 26100 := by
    nlinarith [he.2, he_sq, hb.1, hb.2, hBz0, hBz]
  have hcd := pow2_linCombErr_le dyadicCfg (ℓ := ℓ + 2 + 1 + 1) ![(1 / 2 : ℝ)]
    (M := 1 + (1 + B_z / 2) ^ 2) (E := 1 / 2 + E_e) (by positivity) (by linarith [he.1])
  norm_num [dyadicCfg] at hcd
  generalize linCombErr dyadicParams (ℓ + 2 + 1 + 1) _ _ _ = E_cd at hcd ⊢
  have hcd_ub : E_cd ≤ (51 / 100 : ℝ) * E_e + 13 := by nlinarith [hcd.2, hBz0, hBz, he.1]
  have hi := dyadic_mulRescaleErr_le (ℓ := ℓ + 2 + 1) (by omega) (M₁ := 1) (M₂ := 1 + 1 / 10)
    (E₁ := 1 / 2) (E₂ := 1 / 2 + (1 / 2 + E_cd)) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [hcd.1])
  generalize mulRescaleErr dyadicParams (ℓ + 2 + 1) _ _ _ _ = E_i at hi ⊢
  have hp := pow2_linCombErr_le dyadicCfg (ℓ := ℓ + 2) ![(1 / 2 : ℝ)]
    (M := 1 + 1 / 10) (E := E_i) (by norm_num) hi.1
  norm_num [dyadicCfg] at hp
  rw [show (1 : ℝ) + 1 / 10 = 11 / 10 by norm_num]
  exact ⟨hp.1, by linarith [hp.2, hi.2, hcd.1, hcd_ub, he.1, he_ub, hEz0]⟩

private theorem logReg_step_le {ℓ : ℕ} (hℓ : ℓ ≤ 8) {B_w B_z E_w : ℝ}
    (hBw0 : 0 ≤ B_w) (hBw : B_w ≤ 1) (hBz0 : 0 ≤ B_z) (hBz : B_z ≤ 1 / 2)
    (hEw0 : 0 ≤ E_w) (hEw : E_w ≤ 2 * 10 ^ 6) :
    0 ≤ ckksLogRegStepErr dyadicParams 2 1 1 (1 / 2) (1 / 2) B_w (1 / 4) 1 B_z (1 / 10)
        ℓ E_w 6 6 ∧
      ckksLogRegStepErr dyadicParams 2 1 1 (1 / 2) (1 / 2) B_w (1 / 4) 1 B_z (1 / 10)
        ℓ E_w 6 6 ≤ (3 / 2) * E_w + 105100 := by
  dsimp only [ckksLogRegStepErr, ckksTotalSumsErr]
  simp only [ite_eq_right (by decide : 2 ≠ 0), ite_eq_right (by decide : 1 ≠ 0), Nat.cast_ofNat,
    Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one]
  have hpr := dyadic_mulRescaleErr_le (ℓ := ℓ + 1 + 1 + 5) (by omega)
    (M₁ := B_w) (M₂ := 1 / 4) (E₁ := E_w) (E₂ := 6) hBw0 (by norm_num) hEw0 (by norm_num)
  generalize mulRescaleErr dyadicParams (ℓ + 1 + 1 + 5) B_w (1 / 4) E_w 6 = E_pr at hpr ⊢
  set E_z := (2 : ℝ) ^ (2 - 1) * E_pr + ((2 ^ (2 - 1) - 1 : ℕ) : ℝ) * (((2 ^ 2 : ℕ) : ℝ) *
    ((dyadicParams.ksLen (ℓ + 1 + 1 + 5) * 2 ^ 2 * (2 ^ dyadicParams.b - 1) *
      dyadicParams.kskBound : ℕ) : ℝ))
  have hz : 0 ≤ E_z ∧ E_z ≤ E_w + 802066 :=
    ⟨add_nonneg (mul_nonneg (by positivity) hpr.1) (by positivity), by
      have hks : (((4 + 3 * (ℓ + 1 + 1 + 5)) * 4 * (2 ^ 10 - 1) * 1 : ℕ) : ℝ) ≤ 200508 := by
        exact_mod_cast (by omega)
      dsimp only [E_z, dyadicParams] at hpr ⊢
      norm_num at hks hpr ⊢
      linarith [hpr.2, hks, hBw, hEw0, hEw]⟩
  have hsig := logReg_sig_le hℓ hBz0 hBz hz.1 (by linarith [hz.2])
  generalize ckksSigmoidErr dyadicParams 1 1 (1 / 2) B_z (1 / 10) (ℓ + 2) E_z = E_p at hsig ⊢
  have hw := dyadic_dropLevelsErr_le (ℓ := ℓ) 8 hBw0 hEw0 (by linarith)
  have hy := dyadic_dropLevelsErr_le (ℓ := ℓ + 2) 6 (M := 1) (E := 6)
    (by norm_num) (by norm_num) (by norm_num)
  have hx := dyadic_dropLevelsErr_le (ℓ := ℓ + 2) 6 (M := 1 / 4) (E := 6)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hw hy hx
  generalize dropLevelsErr dyadicParams 1 (1 + 1 + 4) (ℓ + 2) 6 = E_y at hy ⊢
  generalize dropLevelsErr dyadicParams (1 / 4) (1 + 1 + 4) (ℓ + 2) 6 = E_x at hx ⊢
  have hg := dyadic_mulRescaleErr_le (ℓ := ℓ + 1) (by omega)
    (M₁ := |(1 / 2 : ℝ)| * (1 + 1 / 10) + 1) (M₂ := 1 / 4) (E₁ := E_p + E_y) (E₂ := E_x)
    (by norm_num) (by norm_num) (by linarith [hsig.1, hy.1]) hx.1
  generalize mulRescaleErr dyadicParams (ℓ + 1) _ _ _ _ = E_g at hg ⊢
  have hu := pow2_linCombErr_le dyadicCfg (ℓ := ℓ) (fun _ : Fin 2 => -(1 / 2 : ℝ) / 2)
    (M := (|(1 / 2 : ℝ)| * (1 + 1 / 10) + 1) * (1 / 4)) (E := E_g) (by norm_num) hg.1
  norm_num [dyadicCfg] at hu hg
  rw [show (fun _ : Fin 2 => -(1 / 2 : ℝ) / 2) = (fun _ => -(1 / 4 : ℝ)) by funext _; norm_num,
    show (|(1 / 2 : ℝ)| * (1 + 1 / 10) + 1) * (1 / 4) = 31 / 80 by norm_num]
  exact ⟨add_nonneg hw.1 hu.1, by nlinarith [hw.2, hu.2, hg.1, hg.2, hsig.1, hsig.2, hz.2, hy.2,
    hx.1, hx.2, hBw]⟩

private theorem logReg_w1_bounds :
    let bz : ℝ := ((2 ^ 2 / 2 : ℕ) : ℝ) * ((0 + ((2 - 1 : ℕ) : ℝ) * (|(1 / 2 : ℝ)| *
      (|(1 / 2 : ℝ)| * ∏ i : Fin 1, (1 + (1 / 10 : ℝ) ^ (2 ^ i.val)) + 1) * (1 / 4))) * (1 / 4))
    bz ≤ 1 / 8 ∧
      (∀ z : ℝ, |z| ≤ bz → |1 - (1 / 2 : ℝ) * (1 + expApprox 1 (-z))| ≤ 1 / 10) ∧
      ckksLogRegGDErr dyadicParams 2 1 1 (1 / 2) (1 / 2) 0 (1 / 4) 1 (1 / 10) 2 0 6 6 6 <
        (2 : ℝ) ^ 25 ∧
      logRegGDDrift (2 ^ 2 / 2) 2 2 (1 / 2) (1 / 4) (sigmoidUniformErr 1 1 (1 / 10) bz) <
        1 / 20 := by
  intro bz
  have hbz : bz ≤ 1 / 8 := by norm_num [bz, Fin.prod_univ_one]
  have hM_y (z : ℝ) (hz : |z| ≤ bz) : |1 - (1 / 2 : ℝ) * (1 + expApprox 1 (-z))| ≤ 1 / 10 := by
    have hzb := abs_le.mp (hz.trans hbz)
    rw [abs_le]
    dsimp only [expApprox]
    constructor <;> nlinarith [hzb.1, hzb.2, sq_nonneg z]
  exact ⟨hbz, hM_y, by
    obtain ⟨hnn0, hs0⟩ := logReg_step_le (ℓ := 8) (by decide) (B_w := 0) (B_z := 0) (E_w := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨_, hs1⟩ := logReg_step_le (ℓ := 0) (by decide) (B_z := bz)
      (B_w := 0 + (1 : ℝ) * (|(1 / 2 : ℝ)| * (|(1 / 2 : ℝ)| * (1 + (1 / 10 : ℝ) ^ (2 ^ 0)) + 1) *
        (1 / 4)))
      (E_w := ckksLogRegStepErr dyadicParams 2 1 1 (1 / 2) (1 / 2) 0 (1 / 4) 1 0 (1 / 10) 8 6 6 6)
      (by norm_num) (by norm_num) (by norm_num [bz]) (hbz.trans (by norm_num)) hnn0 (by linarith)
    simp only [ckksLogRegGDErr, dyadicParams, bz, ite_eq_right (by decide : 2 ≠ 0),
      Fin.prod_univ_one, Fin.val_zero, pow_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one,
      one_mul, mul_zero] at hs0 hs1 ⊢
    norm_num at hs0 hs1 ⊢
    linarith, by
    have he1 := (Real.exp_le_exp.mpr (hbz.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))).trans
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
    have hmul := mul_le_mul he1 (pow_le_pow_left₀ (by norm_num [bz]) hbz 2) (sq_nonneg bz)
      (by norm_num)
    dsimp only [logRegGDDrift, logRegLipFactor, sigmoidUniformErr]
    norm_num at hmul ⊢
    linarith⟩

-- Closed `m = 2` (`2` features/slots), `n_b = 2` encrypted samples
-- `x_0 = ![1 / 4, 0], y_0 = 1`, `x_1 = ![-1 / 4, 1 / 4], y_1 = 0`, `T = 2` encrypted GD steps at
-- `r_exp = 1, r_inv = 1, c = 1 / 2, η = 1 / 2, w_0 = ![0, 0]` (`16` levels total), reusing
-- `dyadicParams` / `dyadicKey` / `dyadicMask` / `dyadicErr` / `dyadicRlk` / `dyadicRotKeys`,
-- proving decryption error `< 1 / 10` against exact `logRegGD` and strict sign separation
-- `0 < w_T 0 ∧ w_T 1 < 0`.
private example :
    let P := dyadicParams
    let x0 : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then 1 / 4 else 0
    let x1 : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then -1 / 4 else 1 / 4
    let X : Fin 2 → Fin 2 → Fin (2 ^ 2 / 2) → ℝ := fun _ b => if b.val = 0 then x0 else x1
    let y : Fin 2 → Fin 2 → ℝ := fun _ b => if b.val = 0 then 1 else 0
    let w0 : Fin (2 ^ 2 / 2) → ℝ := fun _ => 0
    let mkCt (k : ℕ) (u : Fin (2 ^ 2 / 2) → ℂ) : Ciphertext (2 ^ 2) (P.q k) :=
      encrypt (castPoly dyadicKey) (dyadicMask k)
        (encode (m := 2) (by decide) (P.Δ k) u) dyadicErr
    let ct_X : (t : Fin 2) → Fin 2 →
        Ciphertext (2 ^ 2) (P.q (0 + (2 - t.val) * (1 + 1 + 6))) :=
      fun t b => mkCt _ (fun j => (X t b j : ℂ))
    let ct_y : (t : Fin 2) → Fin 2 →
        Ciphertext (2 ^ 2) (P.q (0 + (2 - t.val) * (1 + 1 + 6))) :=
      fun t b => mkCt _ (fun _ => (y t b : ℂ))
    let ct_w : Ciphertext (2 ^ 2) (P.q (0 + 2 * (1 + 1 + 6))) :=
      mkCt _ (fun j => (w0 j : ℂ))
    let wT := logRegGD 2 (1 / 2) X y w0
    0 < wT ⟨0, by decide⟩ ∧ wT ⟨1, by decide⟩ < 0 ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (P.Δ 0) (castPoly dyadicKey)
          (ckksLogRegGD P dyadicRlk dyadicRotKeys 1 1 (1 / 2) (1 / 2) 2 0 ct_X ct_y ct_w) j -
          (wT j : ℂ)‖ < 1 / 10 := by
  intro P x0 x1 X y w0 mkCt ct_X ct_y ct_w wT
  have hrot (k : ℕ) (r : Fin (2 - 1)) : ∃ e_r,
      IsKSK P.b (castPoly (q := P.q k) dyadicKey)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 2))
          (odd_powMod_five 2 (2 ^ r.val)) (castPoly (q := P.q k) dyadicKey))
        (dyadicRotKeys k r) e_r ∧ ∀ j i, |(e_r j).coeffs i| ≤ P.kskBound :=
    ⟨fun _ => dyadicErr, isKSK_kskEncrypt _ _ _ _ _, fun _ => abs_dyadicErr_le⟩
  have hX (t b : Fin 2) (j : Fin (2 ^ 2 / 2)) : |X t b j| ≤ (1 / 4 : ℝ) := by
    fin_cases t <;> fin_cases b <;> fin_cases j <;> norm_num [X, x0, x1]
  have hy (t b : Fin 2) : |y t b| ≤ (1 : ℝ) := by fin_cases t <;> fin_cases b <;> norm_num [y]
  obtain ⟨hbz, hM_y, hE_lt, hdrift_lt⟩ := logReg_w1_bounds
  have hana_j (j : Fin (2 ^ 2 / 2)) := abs_logRegGDApprox_sub_logRegGD_le (r_exp := 1) (r_inv := 1)
    (c := 1 / 2) (η := 1 / 2) (B_w0 := 0) (B_X := 1 / 4) (B_y := 1) (M_y := 1 / 10) 2 X y w0
    (fun _ _ _ => by simp [w0]) hX hy (fun _ _ _ => by norm_num) (fun _ _ => hM_y)
    (fun _ _ => hbz.trans (by norm_num)) j
  have hsign : 0 < wT ⟨0, by decide⟩ ∧ wT ⟨1, by decide⟩ < 0 := by
    have ha : (1 / 10 : ℝ) < logRegGDApprox 1 1 (1 / 2) 2 (1 / 2) X y w0 ⟨0, by decide⟩ ∧
        logRegGDApprox 1 1 (1 / 2) 2 (1 / 2) X y w0 ⟨1, by decide⟩ < -(1 / 20 : ℝ) := by
      simp [logRegGDApprox, logRegStepApprox, sigmoidApprox, expApprox, invApprox,
        Fin.sum_univ_two, X, x0, x1, y, w0]
      norm_num
    have h0 := abs_lt.mp ((hana_j ⟨0, by decide⟩).trans_lt hdrift_lt)
    have h1 := abs_lt.mp ((hana_j ⟨1, by decide⟩).trans_lt hdrift_lt)
    exact ⟨by linarith [h0.1, ha.1], by linarith [h1.2, ha.2]⟩
  refine ⟨hsign.1, hsign.2, fun j => ?_⟩
  have hdec := decrypt_ckksLogRegGD_error_le (r_exp := 1) (r_inv := 1) (T := 2) (ℓ := 0)
    (rotKeys := dyadicRotKeys) P (1 / 2) (1 / 2) ct_X ct_y ct_w
    (fun t b => encode (m := 2) (by decide) (P.Δ (0 + (2 - t.val) * (1 + 1 + 6)))
      (fun i => (X t b i : ℂ)) + dyadicErr)
    (fun t b => encode (m := 2) (by decide) (P.Δ (0 + (2 - t.val) * (1 + 1 + 6)))
      (fun _ => (y t b : ℂ)) + dyadicErr)
    (encode (m := 2) (by decide) (P.Δ (0 + 2 * (1 + 1 + 6))) (fun i => (w0 i : ℂ)) + dyadicErr)
    X y w0
    (fun _ h => by omega) (fun _ _ => dyadicRlk_valid)
    (by
      intro _ _ _ t r
      generalize 0 + (2 - 1 - t.val) * (1 + 1 + 6) + (1 + 1 + 5) = k
      exact hrot k r)
    (phase_encrypt _ _ _ _) (fun _ _ => phase_encrypt _ _ _ _) (fun _ _ => phase_encrypt _ _ _ _)
    (fun _ => by simp [w0]) hX hy (fun _ _ _ => by norm_num) (fun _ _ => hM_y)
    (fun _ _ => hbz.trans (by norm_num))
    (dyadicEncode_err_le (0 + 2 * (1 + 1 + 6)) _ dyadicErr abs_dyadicErr_le)
    (fun t b => dyadicEncode_err_le (0 + (2 - t.val) * (1 + 1 + 6)) _ dyadicErr abs_dyadicErr_le)
    (fun t b => dyadicEncode_err_le (0 + (2 - t.val) * (1 + 1 + 6)) _ dyadicErr abs_dyadicErr_le)
    (by
      have hB : (if (2 : ℕ) = 0 then (0 : ℝ) else 0 + (2 : ℝ) * (|(1 / 2 : ℝ)| *
          (|(1 / 2 : ℝ)| * ∏ i : Fin 1, (1 + (1 / 10 : ℝ) ^ (2 ^ i.val)) + 1) * (1 / 4))) ≤ 1 := by
        norm_num [Fin.prod_univ_one]
      have hnw1 := dyadic_nowrap_one (hE_lt.trans (by norm_num : (2 : ℝ) ^ 25 < 2 ^ 26))
      exact (add_le_add_left (mul_le_mul_of_nonneg_left hB (P.Δ_pos 0).le) _).trans_lt
        (by simpa only [mul_one] using hnw1)) j
  have hΔ : P.Δ 0 = 2 ^ 30 := rfl
  rw [hΔ] at hdec
  exact hdec.trans_lt (by
    dsimp only [P]
    norm_num [Fin.prod_univ_one] at hE_lt hdrift_lt ⊢
    linarith)

end LogisticRegressionWitnesses

section TransformerBlockWitnesses

open Cslib.ForMathlib (softmax)

private def tbWitQ (k : ℕ) : ℕ := 2 ^ (720 + 360 * k)

private theorem tbWitQ_def (k : ℕ) : tbWitQ k = 2 ^ (720 + 360 * k) := rfl

attribute [irreducible] tbWitQ

private noncomputable def tbWitParams : LeveledParams 3 where
  q := tbWitQ
  Δ _ := (2 : ℝ) ^ 360
  q_pos k := by
    rw [tbWitQ_def]
    positivity
  Δ_pos _ := by positivity
  scale_step k := by
    rw [tbWitQ_def, tbWitQ_def]
    push_cast
    rw [show 720 + 360 * (k + 1) = (720 + 360 * k) + 360 by ring,
      pow_add (2 : ℝ) (720 + 360 * k) 360]
    have hA : (2 : ℝ) ^ (720 + 360 * k) ≠ 0 := by positivity
    have hD : (2 : ℝ) ^ 360 ≠ 0 := by positivity
    generalize (2 : ℝ) ^ (720 + 360 * k) = A at hA ⊢
    generalize (2 : ℝ) ^ 360 = D at hD ⊢
    rw [div_mul_cancel_left₀ hA, show D ^ 2 = D * D by ring, inv_mul_cancel_left₀ hD]
  b := 1
  ksLen k := 720 + 360 * k
  q_le_gadget k := by
    rw [tbWitQ_def]
    simp
  kskBound := 1
  secretBound := 1
  freshBound := 12

private noncomputable def tbCfg : Pow2ErrCfg 3 where
  P := tbWitParams
  a := 720
  s := 360
  maxℓ := 37
  rn := 36
  Emax := 2 ^ 340
  hq k := tbWitQ_def k
  hΔ _ := rfl
  hrn_eq := by norm_num [rescaleNoise, rescaleNoiseOfBound, tbWitParams]
  hrn0 := by norm_num
  hks ℓ' hℓ' := by
    have hl : (720 + 360 * ((ℓ' : ℝ) + 1)) ≤ 14400 := by
      exact_mod_cast (by omega : 720 + 360 * (ℓ' + 1) ≤ 14400)
    have h20 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 360 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hle : ((2 ^ 3 : ℕ) : ℝ) * (tbWitParams.ksLen (ℓ' + 1) : ℝ) * ((2 ^ 3 : ℕ) : ℝ) *
        ((2 ^ tbWitParams.b - 1 : ℕ) : ℝ) * (tbWitParams.kskBound : ℝ) ≤ 64 * 14400 := by
      norm_num [tbWitParams]
      linarith
    exact hle.trans ((by norm_num : (64 : ℝ) * 14400 ≤ (2 : ℝ) ^ 20).trans h20)
  hEmax_half := (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  hEmax := by
    rw [show (2 : ℝ) ^ 360 = (2 : ℝ) ^ 20 * (2 : ℝ) ^ 340 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  hcap_b := by
    rw [show (2 : ℝ) ^ 360 = (2 : ℝ) ^ 20 * (2 : ℝ) ^ 340 by rw [← pow_add],
      show (2 : ℝ) ^ 20 = 1048576 by norm_num]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 340 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    generalize (2 : ℝ) ^ 340 = E at h1 ⊢
    linarith
  hrn_cap := by
    have h20 : (1048576 : ℝ) ≤ (2 : ℝ) ^ 360 :=
      (by norm_num : (1048576 : ℝ) ≤ (2 : ℝ) ^ 20).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    generalize (2 : ℝ) ^ 360 = D at h20 ⊢
    linarith
  hs30 := by decide

private def tbWitRlk (P : LeveledParams 3) (s a e : Negacyclic ℤ 8) (k : ℕ) :
    KeySwitchKey 8 (P.q k) (P.ksLen k) :=
  kskEncrypt P.b (castPoly s) (castPoly s ^ 2) (fun _ => castPoly a) (fun _ => e)

private def tbWitRot (P : LeveledParams 3) (s a e : Negacyclic ℤ 8) (k : ℕ) (δ : Fin 4) :
    KeySwitchKey 8 (P.q k) (P.ksLen k) :=
  kskEncrypt P.b (castPoly s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly s))
    (fun _ => castPoly a) (fun _ => e)

private def tbWitMMKeys (P : LeveledParams 3) (s a e : Negacyclic ℤ 8) (ℓ : ℕ) : MatMulKeys P ℓ :=
  ⟨tbWitRot P s a e (ℓ + 3), tbWitRot P s a e (ℓ + 2), tbWitRlk P s a e (ℓ + 1)⟩

private theorem tbWit_validKeys (P : LeveledParams 3) (hr : 2 * 2 = 2 ^ 3 / 2)
    {s a e : Negacyclic ℤ 8} (hs : ∀ i, |s.coeffs i| ≤ P.secretBound)
    (he : ∀ i, |e.coeffs i| ≤ P.kskBound) :
    ValidTransformerBlockKeys P hr 1 1 1 0 s
      ⟨tbWitRot P s a e _, tbWitMMKeys P s a e _, tbWitMMKeys P s a e _, tbWitMMKeys P s a e _,
       tbWitRot P s a e _, tbWitMMKeys P s a e _, tbWitRot P s a e _, tbWitMMKeys P s a e _,
       tbWitRot P s a e _, tbWitMMKeys P s a e _, tbWitMMKeys P s a e _⟩ :=
  let hmk {ℓ} : ValidMatMulKeys P ℓ hr s (tbWitMMKeys P s a e ℓ) :=
    ⟨fun _ => hs, fun _ _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩,
     fun _ _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩,
     fun _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩⟩
  ⟨fun _ _ _ _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩, hmk, hmk, hmk,
   fun _ _ _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩, hmk,
   fun _ _ _ _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩, hmk,
   fun _ _ _ _ => ⟨fun _ => e, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩, hmk, hmk⟩

private theorem tbWit_pow104_le_pow360 : (10 : ℝ) ^ 104 ≤ (2 : ℝ) ^ 360 := by
  calc (10 : ℝ) ^ 104 = ((10 : ℝ) ^ 26) ^ 4 := by norm_num
    _ ≤ ((2 : ℝ) ^ 90) ^ 4 := pow_le_pow_left₀ (by positivity) (by norm_num) 4
    _ = (2 : ℝ) ^ 360 := by rw [← pow_mul]

private theorem tbWit_inv_le : (1 : ℝ) / (2 : ℝ) ^ 360 ≤ 1 / (10 : ℝ) ^ 104 := by
  simpa only [one_div] using inv_anti₀ (by positivity) tbWit_pow104_le_pow360

private theorem tbWitSp (k c : ℕ) {r z E B : ℝ} (hE : 0 ≤ E ∧ E ≤ B)
    (hr : 0 ≤ r ∧ r ≤ 2 := by norm_num) (hz : 0 ≤ z ∧ z ≤ 32 := by norm_num)
    (hk : k ≤ 37 := by omega) (hc : c ≤ 3 := by omega)
    (hB : 10 ^ 7 ≤ B ∧ B ≤ 10 ^ 52 := by norm_num) :
    0 ≤ sparseDiagLinearRescaleErr 3 (tbWitParams.q (k + 1)) (tbWitParams.q k) tbWitParams.b
      (tbWitParams.ksLen (k + 1)) tbWitParams.kskBound tbWitParams.secretBound c
      (tbWitParams.Δ (k + 1)) r z E 4 ∧
    sparseDiagLinearRescaleErr 3 (tbWitParams.q (k + 1)) (tbWitParams.q k) tbWitParams.b
      (tbWitParams.ksLen (k + 1)) tbWitParams.kskBound tbWitParams.secretBound c
      (tbWitParams.Δ (k + 1)) r z E 4 ≤ 3 * B := by
  rcases hE with ⟨hE0, hEB⟩
  rcases hr with ⟨hr0, hr2⟩
  rcases hz with ⟨hz0, hz32⟩
  rcases hB with ⟨hB0, hB52⟩
  dsimp only [sparseDiagLinearRescaleErr, sparseDiagLinearErr, rescaleNoiseOfBound]
  have hq_div := pow2_q_div tbCfg k
  dsimp only [tbCfg] at hq_div
  rw [hq_div]
  dsimp only [tbCfg, tbWitParams]
  push_cast
  have hinv := tbWit_inv_le
  have hD : (0 : ℝ) < (2 : ℝ) ^ 360 := by positivity
  have hc3 : (c : ℝ) ≤ 3 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hks : (720 + 360 * ((k : ℝ) + 1)) ≤ 14400 := by
    linarith [show (k : ℝ) ≤ 37 by exact_mod_cast hk]
  refine ⟨by positivity, ?_⟩
  generalize (2 : ℝ) ^ 360 = D at hinv hD ⊢
  rw [show ((8 : ℝ) / 2 * (1 + 8 * 1)) = 36 by norm_num,
    show (8 * (720 + 360 * ((k : ℝ) + 1)) * 8 * 1 * 1) = 64 * (720 + 360 * ((k : ℝ) + 1)) by ring,
    show 1 / D * (D * r * (E + 64 * (720 + 360 * ((k : ℝ) + 1))) + (c : ℝ) * 4 *
        (D * z + E + 64 * (720 + 360 * ((k : ℝ) + 1)))) + 36 =
      r * (E + 64 * (720 + 360 * ((k : ℝ) + 1))) + 4 * (c : ℝ) * z +
        (1 / D) * (4 * (c : ℝ) * (E + 64 * (720 + 360 * ((k : ℝ) + 1)))) + 36 by
      field_simp [hD.ne']
      ring]
  have htail : (1 / D) * (4 * (c : ℝ) * (E + 64 * (720 + 360 * ((k : ℝ) + 1)))) ≤ 1 :=
    (mul_le_mul hinv (by
        have h104 : (10 : ℝ) ^ 52 * 100 ≤ (10 : ℝ) ^ 104 := by norm_num
        nlinarith [Nat.cast_nonneg (α := ℝ) k] :
        4 * (c : ℝ) * (E + 64 * (720 + 360 * ((k : ℝ) + 1))) ≤ (10 : ℝ) ^ 104)
      (by positivity) (by positivity)).trans (by rw [one_div_mul_cancel (by positivity)])
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem tbWitMul {k : ℕ} {x y E₁ E₂ B : ℝ} (h1 : 0 ≤ E₁ ∧ E₁ ≤ B) (h2 : 0 ≤ E₂ ∧ E₂ ≤ B)
    (hx : 0 ≤ x ∧ x ≤ 8 := by norm_num) (hy : 0 ≤ y ∧ y ≤ 8 := by norm_num)
    (hk : k ≤ 37 := by omega) (hB : 10 ^ 7 ≤ B ∧ B ≤ 10 ^ 52 := by norm_num) :
    0 ≤ mulRescaleErr tbWitParams k x y E₁ E₂ ∧
      mulRescaleErr tbWitParams k x y E₁ E₂ ≤ 17 * B := by
  have hm := pow2_mulRescaleErr_le tbCfg (ℓ := k) (show k ≤ tbCfg.maxℓ from hk) hx.1 hy.1 h1.1 h2.1
  dsimp only [tbCfg] at hm
  have hprod : E₁ * E₂ / (2 : ℝ) ^ 360 ≤ 1 :=
    (div_le_one (by positivity)).mpr
      ((mul_le_mul (h1.2.trans hB.2) (h2.2.trans hB.2) h2.1 (by positivity)).trans
        (by
          rw [← pow_add]
          exact tbWit_pow104_le_pow360))
  generalize (2 : ℝ) ^ 360 = D at hm hprod ⊢
  exact ⟨hm.1, hm.2.trans (by nlinarith [h1.2, h2.2, hx.2, hy.2, hB.1])⟩

private theorem tbWitDrop (s : ℕ) {M E : ℝ} (hM : 0 ≤ M ∧ M ≤ 8) (hE : 0 ≤ E)
    (hrm : E + (s : ℝ) * 100 ≤ 10 ^ 52) (k : ℕ) :
    0 ≤ dropLevelsErr tbWitParams M s k E ∧
      dropLevelsErr tbWitParams M s k E ≤ E + (s : ℝ) * 100 := by
  have h52 : (10 : ℝ) ^ 52 ≤ (2 : ℝ) ^ 360 :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 52 ≤ 104)).trans tbWit_pow104_le_pow360
  have hd := pow2_dropLevelsErr_le tbCfg (ℓ := k) s hM.1 hE (by
    dsimp only [tbCfg]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [hM.2])
      (Nat.cast_nonneg s))).trans (hrm.trans h52))
  dsimp only [tbCfg] at hd
  exact ⟨hd.1, hd.2.trans (by nlinarith [hM.2, Nat.cast_nonneg (α := ℝ) s])⟩

private theorem tbWitMm (k : ℕ) {x y E₁ E₂ B : ℝ} (h1 : 0 ≤ E₁ ∧ E₁ ≤ B) (h2 : 0 ≤ E₂ ∧ E₂ ≤ B)
    (hx : 0 ≤ x ∧ x ≤ 8 := by norm_num) (hy : 0 ≤ y ∧ y ≤ 8 := by norm_num)
    (hk : k ≤ 35 := by omega) (hB : 10 ^ 7 ≤ B ∧ B ≤ 10 ^ 50 := by norm_num) :
    0 ≤ ckksMatMulErr tbWitParams k 2 x y E₁ E₂ 4 ∧
      ckksMatMulErr tbWitParams k 2 x y E₁ E₂ 4 ≤ 310 * B := by
  have hA0 := tbWitSp (k + 2) 3 (r := 1) (z := x) (B := B) h1 (hz := ⟨hx.1, by linarith⟩)
    (hB := ⟨hB.1, by linarith⟩)
  have hB0 := tbWitSp (k + 2) 2 (r := 1) (z := y) (B := B) h2 (hz := ⟨hy.1, by linarith⟩)
    (hB := ⟨hB.1, by linarith⟩)
  have hA1 := tbWitSp (k + 1) 2 (r := 1) (z := x) (B := 3 * B) hA0 (hz := ⟨hx.1, by linarith⟩)
    (hB := ⟨by linarith, by linarith⟩)
  have hB1 := tbWitSp (k + 1) 1 (r := 1) (z := y) (B := 3 * B) hB0 (hz := ⟨hy.1, by linarith⟩)
    (hB := ⟨by linarith, by linarith⟩)
  have hm := tbWitMul (k := k) (x := x) (y := y) (B := 9 * B)
    ⟨hA1.1, by linarith [hA1.2]⟩ ⟨hB1.1, by linarith [hB1.2]⟩ (hx := hx) (hy := hy)
    (hB := ⟨by linarith, by linarith⟩)
  rw [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega] at hA0 hB0 hA1 hB1 hm
  rw [ckksMatMulErr, min_self, show (2 * 2 - 1 : ℕ) = 3 by decide, Nat.cast_ofNat]
  exact ⟨mul_nonneg (by norm_num) hm.1, by linarith [hm.2, hB.1]⟩

private theorem tbWitLin (k : ℕ) {c M E B : ℝ} (hE : 0 ≤ E ∧ E ≤ B)
    (hc : |c| ≤ 2 := by norm_num) (hM : 0 ≤ M ∧ M ≤ 8 := by norm_num)
    (_hk : k ≤ 37 := by omega) (hB : 10 ^ 7 ≤ B ∧ B ≤ 10 ^ 52 := by norm_num) :
    0 ≤ linCombErr tbWitParams k ![c] M E ∧ linCombErr tbWitParams k ![c] M E ≤ 3 * B := by
  have hl := pow2_linCombErr_le tbCfg (ℓ := k) ![c] hM.1 hE.1
  dsimp only [tbCfg] at hl
  rw [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one, one_mul] at hl
  have hfrac : E / (2 : ℝ) ^ (360 + 1) ≤ 1 := by
    rw [div_le_one (by positivity), pow_succ]
    have h52 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by omega : 52 ≤ 104)).trans
      tbWit_pow104_le_pow360
    exact (hE.2.trans hB.2).trans (h52.trans (le_mul_of_one_le_right (by positivity) (by norm_num)))
  generalize (2 : ℝ) ^ (360 + 1) = D at hl hfrac ⊢
  exact ⟨hl.1, hl.2.trans (by nlinarith [hE.1, hE.2, hc, hM.2, hB.1])⟩

private theorem tbWit_inv_sqrt_half : (Real.sqrt (1 / 2 : ℝ))⁻¹ ≤ 3 / 2 := by
  rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
  exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem tbWit_exp34_le : Real.exp (3 / 4 : ℝ) ≤ 5 / 2 := by
  have h1 := Real.add_one_le_exp (-(3 / 16 : ℝ))
  rw [Real.exp_neg] at h1
  have h2 := mul_le_mul_of_nonneg_left (show (13 / 16 : ℝ) ≤ (Real.exp (3 / 16 : ℝ))⁻¹ by linarith)
    (Real.exp_pos (3 / 16 : ℝ)).le
  rw [mul_inv_cancel₀ (Real.exp_pos (3 / 16 : ℝ)).ne'] at h2
  calc Real.exp (3 / 4 : ℝ) = Real.exp ((4 : ℕ) * (3 / 16 : ℝ)) := by norm_num
    _ = (Real.exp (3 / 16 : ℝ)) ^ 4 := Real.exp_natCast_mul 4 (3 / 16 : ℝ)
    _ ≤ (16 / 13 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    _ ≤ 5 / 2 := by norm_num

private theorem tbWitRms (k : ℕ) {M_X c_lo M_b E B : ℝ} (hMX : 0 ≤ M_X ∧ M_X ≤ 4)
    (hc_lo : 1 / 2 ≤ c_lo ∧ c_lo ≤ 1) (hMb : 0 ≤ M_b ∧ M_b ≤ 1) (hE : 0 ≤ E ∧ E ≤ B)
    (hk : k ≤ 32 := by omega) (hB : 10 ^ 7 ≤ B ∧ B ≤ 10 ^ 45 := by norm_num) :
    0 ≤ ckksRowRmsNormErr tbWitParams 2 1 k 1 M_X c_lo M_b E ∧
      ckksRowRmsNormErr tbWitParams 2 1 k 1 M_X c_lo M_b E ≤ 10 ^ 6 * B := by
  have hsq : (Real.sqrt c_lo)⁻¹ ≤ 3 / 2 :=
    (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hc_lo.1)).trans
      tbWit_inv_sqrt_half
  have h1 := tbWitMul (k := k + 4) (x := M_X) (y := M_X) (B := B) hE hE
    (hx := ⟨hMX.1, by linarith⟩) (hy := ⟨hMX.1, by linarith⟩) (hB := ⟨hB.1, by linarith⟩)
  have h2 := tbWitSp (k + 3) 3 (r := 1) (z := M_X ^ 2) (B := 17 * B) h1
    (hz := ⟨by nlinarith, by nlinarith⟩) (hB := ⟨by linarith, by linarith⟩)
  set E_sms := sparseDiagLinearRescaleErr 3 (tbWitParams.q (k + 4)) (tbWitParams.q (k + 3))
    tbWitParams.b (tbWitParams.ksLen (k + 4)) tbWitParams.kskBound tbWitParams.secretBound 3
    (tbWitParams.Δ (k + 4)) 1 (M_X ^ 2) (mulRescaleErr tbWitParams (k + 4) M_X M_X E E) 4
  have ha := tbWitLin (k + 2) (c := -(1 / 2)) (M := M_b) (B := 52 * B)
    (hE := (⟨by linarith [h2.1], by linarith [h2.2, hB.1]⟩ :
      0 ≤ E_sms + 1 / 2 + 1 / 2 ∧ E_sms + 1 / 2 + 1 / 2 ≤ 52 * B))
    (hM := ⟨hMb.1, by linarith [hMb.2]⟩) (hB := ⟨by linarith, by linarith⟩)
  have hd1 := tbWitDrop 1 (M := 1) (E := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (k + 2)
  simp only [dropLevelsErr, Nat.add_zero, Nat.cast_one, one_mul] at hd1
  have hinv := tbWitMul (k := k + 1) (x := 1) (y := 1 + M_b / 2) (B := 157 * B)
    ⟨hd1.1, by linarith [hd1.2, hB.1]⟩
    (⟨by linarith [ha.1], by linarith [ha.2, hB.1]⟩ :
      0 ≤ 1 / 2 + linCombErr tbWitParams (k + 2) ![-(1 / 2)] M_b (E_sms + 1 / 2 + 1 / 2) ∧ _)
    (hx := by norm_num) (hy := ⟨by linarith [hMb.1], by linarith [hMb.2]⟩)
    (hB := ⟨by linarith, by linarith⟩)
  have h45 : (10 : ℝ) ^ 45 + ((3 : ℕ) : ℝ) * 100 ≤ (10 : ℝ) ^ 52 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have hxd := tbWitDrop 3 ⟨hMX.1, by linarith⟩ hE.1 (by linarith [hE.2, hB.2, h45]) (k + 2)
  have hxs := tbWitLin (k + 1) (c := 1) (M := M_X) (B := 2 * B)
    ⟨hxd.1, by linarith [hxd.2, hE.2, hB.1, h3]⟩
    (hM := ⟨hMX.1, by linarith⟩) (hB := ⟨by linarith, by linarith⟩)
  have hm := tbWitMul (k := k) (x := M_X) (y := (Real.sqrt c_lo)⁻¹) (B := 2669 * B)
    ⟨hxs.1, by linarith [hxs.2, hB.1]⟩ ⟨hinv.1, by linarith [hinv.2]⟩
    (hx := ⟨hMX.1, by linarith⟩) (hy := ⟨by positivity, by linarith⟩)
    (hB := ⟨by linarith [hB.1], by linarith [hB.2]⟩)
  dsimp only [ckksRowRmsNormErr, ckksInvSqrtErr, ckksWilkesLoopErr]
  simp only [one_ne_zero, ↓reduceIte, Real.sqrt_one, one_mul,
    show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
    show k + 3 + 1 = k + 4 by omega, show 2 * 1 + 1 = 3 by omega,
    show (2 * 2 - 1 : ℕ) = 3 by decide, show (1 : ℕ) < 2 by decide, abs_one,
    show ((2 ^ 3 : ℕ) : ℝ) / 2 = 4 by norm_num]
  exact ⟨hm.1, by linarith [hm.2, hB.1]⟩

private theorem tbWitAttn (k : ℕ) {M E_Q E_K E_V B : ℝ} (hM : 0 ≤ M ∧ M ≤ 2)
    (hQ : 0 ≤ E_Q ∧ E_Q ≤ B) (hK : 0 ≤ E_K ∧ E_K ≤ B) (hV : 0 ≤ E_V ∧ E_V ≤ B)
    (hk : k ≤ 22 := by omega) (hB : 10 ^ 7 ≤ B ∧ B ≤ 10 ^ 38 := by norm_num) :
    0 ≤ ckksSelfAttentionErr tbWitParams 2 1 1 k M M M E_Q E_K E_V (3 / 4) (1 / 4) 4 ∧
      ckksSelfAttentionErr tbWitParams 2 1 1 k M M M E_Q E_K E_V (3 / 4) (1 / 4) 4 ≤
        10 ^ 11 * B := by
  have hα : 0 ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 1 :=
    ⟨by positivity, (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))⟩
  have he : 0 ≤ Real.exp (3 / 4 : ℝ) ∧ Real.exp (3 / 4 : ℝ) ≤ 5 / 2 :=
    ⟨(Real.exp_pos _).le, tbWit_exp34_le⟩
  have hKT := tbWitSp (k + 11) 3 (r := 1 / Real.sqrt 2) (z := M) (B := B) hK
    (hz := ⟨hM.1, by linarith⟩) (hr := ⟨hα.1, by linarith⟩) (hB := ⟨hB.1, by linarith⟩)
  have hS := tbWitMm (k + 8) (x := M) (y := 1 / Real.sqrt 2 * M) (B := 3 * B)
    ⟨hQ.1, by linarith [hQ.2, hB.1]⟩ hKT (hx := ⟨hM.1, by linarith⟩)
    (hy := ⟨by nlinarith, by nlinarith⟩) (hB := ⟨by linarith, by linarith⟩)
  have hlin := tbWitLin (k + 7) (c := 1 / 2) (M := 3 / 4) (B := 931 * B)
    ⟨add_nonneg hS.1 (by norm_num : (0 : ℝ) ≤ 1 / 2),
      (add_le_add hS.2 (le_refl (1 / 2 : ℝ))).trans (by linarith [hB.1])⟩ (hM := by norm_num)
    (hB := ⟨by linarith, by linarith⟩)
  have hbase := And.intro (add_nonneg hlin.1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
    ((add_le_add hlin.2 le_rfl).trans (show 3 * (931 * B) + 1 / 2 ≤ 2794 * B by linarith [hB.1]))
  have hEe := tbWitMul (k := k + 6) (x := 1 + (3 / 4) / 2) (y := 1 + (3 / 4) / 2)
    (B := 2794 * B) hbase hbase (hx := by norm_num) (hy := by norm_num)
    (hB := ⟨by linarith, by linarith⟩)
  have hEa := tbWitDrop 2 ⟨he.1, by linarith⟩ hEe.1 (by linarith [hEe.2, hB.2]) (k + 4)
  have hEb := tbWitSp (k + 5) 3 (r := 2) (z := Real.exp (3 / 4 : ℝ)) (B := 47498 * B)
    ⟨hEe.1, by linarith [hEe.2]⟩ (hz := ⟨he.1, by linarith⟩) (hB := ⟨by linarith, by linarith⟩)
  have hInv := tbWitMul (k := k + 4) (x := 1) (y := 1 + 1 / 4) (E₁ := 1 / 2) (B := 142496 * B)
    ⟨by norm_num, by linarith [hB.1]⟩
    ⟨add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hEb.1),
      (add_le_add (le_refl (1 / 2 : ℝ)) (add_le_add (le_refl (1 / 2 : ℝ)) hEb.2)).trans
        (by linarith [hB.1])⟩
    (hx := by norm_num) (hy := by norm_num) (hB := ⟨by linarith, by linarith⟩)
  have hW := tbWitMul (k := k + 3) (x := Real.exp (3 / 4 : ℝ)) (y := 1 + 1 / 4) (B := 2422432 * B)
    ⟨hEa.1, by linarith [hEa.2, hEe.2, hB.1]⟩
    ⟨hInv.1, by linarith [hInv.2]⟩ (hx := ⟨he.1, by linarith⟩) (hy := by norm_num)
    (hB := ⟨by linarith, by linarith⟩)
  have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
  have hVd := tbWitDrop 9 ⟨hM.1, by linarith⟩ hV.1 (by linarith [hV.2, hB.2, h9]) (k + 3)
  have hOut := tbWitMm k (x := Real.exp (3 / 4 : ℝ) * (1 + 1 / 4)) (y := M) (B := 41181344 * B)
    ⟨hW.1, by linarith [hW.2]⟩ ⟨hVd.1, by linarith [hVd.2, hV.2, hB.1, h9]⟩
    (hx := ⟨by nlinarith, by nlinarith⟩) (hy := ⟨hM.1, by linarith⟩)
    (hB := ⟨by linarith, by linarith⟩)
  dsimp only [ckksSelfAttentionErr, ckksMatTransposeErr, ckksRowSoftmaxErr, ckksDivErr,
    ckksInvErr, ckksInvLoopErr, ckksExpErr, expBaseErr, repeatSquareErr]
  simp only [show (∏ i : Fin 1, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val))) = 1 + 1 / 4 by simp, pow_one,
    abs_of_nonneg hα.1, show (1 : ℕ) < 2 by decide, ↓reduceIte,
    show (2 * 2 - 1 : ℕ) = 3 by decide, show ((2 ^ 3 : ℕ) : ℝ) / 2 = 4 by norm_num,
    show (fun _ : Fin 1 => (1 : ℝ) / 2) = ![1 / 2] from
      funext fun x => (Fin.eq_zero x).symm ▸ rfl,
    show k + 3 + 1 + 1 + 1 + 1 = k + 7 by omega, show k + 3 + 1 + 1 + 1 = k + 6 by omega,
    show k + 3 + 1 + 1 = k + 5 by omega, show k + 3 + 1 = k + 4 by omega,
    show k + 7 + 1 = k + 8 by omega, show k + 8 + 3 = k + 11 by omega,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, show (1 + 1 + 7 : ℕ) = 9 by omega,
    show (1 + 1 : ℕ) = 2 by omega]
  exact ⟨hOut.1, hOut.2.trans (by linarith [hB.1])⟩

private theorem tbWitFfn (k : ℕ) {M_H E_H E_W B : ℝ} (hMH : 0 ≤ M_H ∧ M_H ≤ 8)
    (hEH : 0 ≤ E_H ∧ E_H ≤ B) (hEW : 0 ≤ E_W ∧ E_W ≤ B)
    (hk : k ≤ 22 := by omega) (hB : 10 ^ 7 ≤ B ∧ B ≤ 10 ^ 38 := by norm_num) :
    0 ≤ ckksFFNErr tbWitParams 2 1 1 k (1 / 2) M_H (1 / 8) (1 / 8) E_H E_W E_W (1 / 4) (1 / 4) 4 ∧
      ckksFFNErr tbWitParams 2 1 1 k (1 / 2) M_H (1 / 8) (1 / 8) E_H E_W E_W (1 / 4) (1 / 4) 4 ≤
        10 ^ 11 * B := by
  have hZ := tbWitMm (k + 9) (x := M_H) (y := 1 / 8) (B := B) hEH hEW
    (hx := ⟨hMH.1, by linarith⟩) (hy := by norm_num) (hB := ⟨hB.1, by linarith⟩)
  have hlin := tbWitLin (k + 8) (c := 1 / 2) (M := 1 / 4) (B := 310 * B)
    ⟨hZ.1, by linarith [hZ.2]⟩ (hM := by norm_num) (hB := ⟨by linarith, by linarith⟩)
  have hbase := And.intro (add_nonneg hlin.1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
    ((add_le_add hlin.2 le_rfl).trans (show 3 * (310 * B) + 1 / 2 ≤ 931 * B by linarith [hB.1]))
  have hEe := tbWitMul (k := k + 7) (x := 1 + (1 / 4) / 2) (y := 1 + (1 / 4) / 2)
    (B := 931 * B) hbase hbase (hx := by norm_num) (hy := by norm_num)
    (hB := ⟨by linarith, by linarith⟩)
  have hEcd := tbWitLin (k + 6) (c := 1 / 2) (M := 1 + expApprox 1 (1 / 4)) (B := 15828 * B)
    ⟨add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hEe.1,
      (add_le_add (le_refl (1 / 2 : ℝ)) hEe.2).trans (by linarith [hB.1])⟩
    (hM := by norm_num [expApprox])
    (hB := ⟨by linarith, by linarith⟩)
  have hEi := tbWitMul (k := k + 5) (x := 1) (y := 1 + 1 / 4) (E₁ := 1 / 2) (B := 47486 * B)
    ⟨by norm_num, by linarith [hB.1]⟩
    ⟨add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hEcd.1),
      (add_le_add (le_refl (1 / 2 : ℝ)) (add_le_add (le_refl (1 / 2 : ℝ)) hEcd.2)).trans
        (by linarith [hB.1])⟩
    (hx := by norm_num) (hy := by norm_num) (hB := ⟨by linarith, by linarith⟩)
  have hEsig := tbWitLin (k + 4) (c := 1 / 2) (M := 1 + 1 / 4) (B := 807262 * B)
    ⟨hEi.1, by linarith [hEi.2]⟩ (hM := by norm_num) (hB := ⟨by linarith, by linarith⟩)
  have hZd := tbWitDrop 5 (M := 1 / 4) (by norm_num) hZ.1 (by linarith [hZ.2, hB.2]) (k + 4)
  have hG := tbWitMul (k := k + 3) (x := 1 / 4) (y := (1 / 2) * (1 + 1 / 4)) (B := 2421786 * B)
    ⟨hZd.1, by linarith [hZd.2, hZ.2, hB.1]⟩
    ⟨hEsig.1, by linarith [hEsig.2]⟩ (hx := by norm_num) (hy := by norm_num)
    (hB := ⟨by linarith, by linarith⟩)
  have hOut := tbWitMm k (x := (1 / 4) * ((1 / 2) * (1 + 1 / 4))) (y := 1 / 8) (B := 41170362 * B)
    ⟨hG.1, by linarith [hG.2]⟩ ⟨hEW.1, by linarith [hEW.2, hB.1]⟩ (hx := by norm_num)
    (hy := by norm_num) (hB := ⟨by linarith, by linarith⟩)
  dsimp only [ckksFFNErr, ckksSiluErr, ckksSigmoidErr, ckksScaledSigmoidErr, ckksInvErr,
    ckksInvLoopErr, ckksExpErr, expBaseErr, repeatSquareErr]
  simp only [show (∏ i : Fin 1, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val))) = 1 + 1 / 4 by simp, pow_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    show (fun _ : Fin 1 => (1 : ℝ) / 2) = ![1 / 2] from
      funext fun x => (Fin.eq_zero x).symm ▸ rfl,
    show k + 3 + 1 + 1 + 4 = k + 9 by omega, show k + 3 + 1 + 1 + 1 + 1 = k + 7 by omega,
    show k + 3 + 1 + 1 + 1 = k + 6 by omega, show k + 3 + 1 + 1 = k + 5 by omega,
    show k + 3 + 1 = k + 4 by omega, show k + 7 + 1 = k + 8 by omega,
    show (1 + 1 + 3 : ℕ) = 5 by omega]
  exact ⟨hOut.1, hOut.2.trans (by linarith [hB.1])⟩

private theorem tbWit_blk_hom_err_lt :
    ckksTransformerBlockErr tbWitParams 2 1 1 1 0 1 (1 / 2) 1 (1 / 8) 12 12 (1 / 2) (9 / 16)
      (3 / 4) (1 / 4) (1 / 4) (1 / 4) 4 < (2 : ℝ) ^ 350 := by
  set M_n : ℝ := Real.sqrt 1 * 1 * (Real.sqrt (1 / 2 : ℝ))⁻¹
  have hmn32 : M_n ≤ 3 / 2 := by simpa only [M_n, Real.sqrt_one, one_mul] using tbWit_inv_sqrt_half
  have hMn : 0 ≤ M_n ∧ M_n ≤ 2 := ⟨by positivity, by linarith⟩
  have hR1 := tbWitRms 32 (M_X := 1) (c_lo := 1 / 2) (M_b := 9 / 16) (E := 12) (B := 10 ^ 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hXn1d := tbWitDrop 1 (M := M_n) ⟨hMn.1, by linarith⟩ hR1.1 (by linarith [hR1.2]) 31
  have hQ := tbWitMm 28 (x := M_n) (y := 1 / 8) (E₂ := 12) (B := 2 * 10 ^ 13)
    ⟨hXn1d.1, by linarith [hXn1d.2, hR1.2]⟩ (by norm_num) ⟨hMn.1, by linarith⟩ (by norm_num)
  have hKV := tbWitMm 29 (x := M_n) (y := 1 / 8) (E₂ := 12) (B := 10 ^ 13)
    ⟨hR1.1, by linarith [hR1.2]⟩ (by norm_num) ⟨hMn.1, by linarith⟩ (by norm_num)
  have hA := tbWitAttn 17 (M := 2 * M_n * (1 / 8)) (B := 10 ^ 16)
    ⟨by positivity, by linarith⟩ ⟨hQ.1, by linarith [hQ.2]⟩ ⟨hKV.1, by linarith [hKV.2]⟩
    ⟨hKV.1, by linarith [hKV.2]⟩ (hB := by norm_num)
  have hXd := tbWitDrop 20 (M := 1) (E := 12) (by norm_num) (by norm_num) (by norm_num) 17
  set E_Xd := dropLevelsErr tbWitParams 1 20 17 12
  set E_A := ckksSelfAttentionErr tbWitParams 2 1 1 17 (2 * M_n * (1 / 8)) (2 * M_n * (1 / 8))
    (2 * M_n * (1 / 8)) _ _ _ (3 / 4) (1 / 4) 4
  have hEXA : 0 ≤ E_Xd + E_A ∧ E_Xd + E_A ≤ 2 * 10 ^ 27 :=
    ⟨by linarith [hXd.1, hA.1], by linarith [hXd.2, hA.2, (by norm_num : ((20 : ℕ) : ℝ) = 20)]⟩
  set M_H1 : ℝ := 1 + (2 : ℝ) * (Real.exp (3 / 4 : ℝ) * (1 + (1 / 4 : ℝ))) * (2 * M_n * (1 / 8))
  have hMH1 : 0 ≤ M_H1 ∧ M_H1 ≤ 4 := ⟨by positivity, by
    have := mul_le_mul tbWit_exp34_le hmn32 hMn.1 (by norm_num)
    dsimp only [M_H1]
    linarith⟩
  have hR2 := tbWitRms 12 (M_X := M_H1) (c_lo := 1 / 2) (M_b := 9 / 16) (B := 2 * 10 ^ 27)
    hMH1 (by norm_num) (by norm_num) hEXA (hB := by norm_num)
  have hMH1n : 0 ≤ Real.sqrt 1 * M_H1 * (Real.sqrt (1 / 2 : ℝ))⁻¹ ∧
      Real.sqrt 1 * M_H1 * (Real.sqrt (1 / 2 : ℝ))⁻¹ ≤ 8 :=
    ⟨by positivity, by
      simp only [Real.sqrt_one, one_mul]
      linarith [mul_le_mul_of_nonneg_left tbWit_inv_sqrt_half hMH1.1, hMH1.2]⟩
  have hF := tbWitFfn 0 (M_H := Real.sqrt 1 * M_H1 * (Real.sqrt (1 / 2 : ℝ))⁻¹) (E_W := 12)
    (B := 10 ^ 34) hMH1n ⟨hR2.1, by linarith [hR2.2]⟩ (by norm_num) (hB := by norm_num)
  have hH1d := tbWitDrop 17 (M := M_H1) ⟨hMH1.1, by linarith⟩ hEXA.1
    (by linarith [hEXA.2, (by norm_num : 2 * (10 : ℝ) ^ 27 + ((17 : ℕ) : ℝ) * 100 ≤ 10 ^ 52)]) 0
  have h_eq : ckksTransformerBlockErr tbWitParams 2 1 1 1 0 1 (1 / 2) 1 (1 / 8) 12 12 (1 / 2)
      (9 / 16) (3 / 4) (1 / 4) (1 / 4) (1 / 4) 4 =
      dropLevelsErr tbWitParams M_H1 17 0 (E_Xd + E_A) +
        ckksFFNErr tbWitParams 2 1 1 0 (1 / 2) (Real.sqrt 1 * M_H1 * (Real.sqrt (1 / 2 : ℝ))⁻¹)
          (1 / 8) (1 / 8)
          (ckksRowRmsNormErr tbWitParams 2 1 12 1 M_H1 (1 / 2) (9 / 16) (E_Xd + E_A)) 12 12
          (1 / 4) (1 / 4) 4 := by
    dsimp only [ckksTransformerBlockErr]
    simp only [Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one, one_ne_zero, ↓reduceIte,
      show 0 + (1 + 1 + 10) + (2 * 1 + 3) + (1 + 1 + 10) + 3 = 32 by omega,
      show 0 + (1 + 1 + 10) + (2 * 1 + 3) + (1 + 1 + 9) + 3 = 31 by omega,
      show 0 + (1 + 1 + 10) + (2 * 1 + 3) + (1 + 1 + 9) = 28 by omega,
      show 0 + (1 + 1 + 10) + (2 * 1 + 3) + (1 + 1 + 10) = 29 by omega,
      show 0 + (1 + 1 + 10) + (2 * 1 + 3) = 17 by omega, show 0 + (1 + 1 + 10) = 12 by omega,
      show (1 + 1 + 10 + 3 + (2 * 1 + 3) : ℕ) = 20 by omega, Nat.cast_ofNat]
    rfl
  rw [h_eq]
  have h17 : ((17 : ℕ) : ℝ) = 17 := by norm_num
  calc _ ≤ (2 * 10 ^ 27 + 1700) + 10 ^ 45 := by linarith [hH1d.2, hEXA.2, hF.2, h17]
    _ < (10 : ℝ) ^ 46 := by norm_num
    _ < (2 : ℝ) ^ 160 := by norm_num
    _ ≤ (2 : ℝ) ^ 350 := pow_le_pow_right₀ (by norm_num) (by omega)

private noncomputable abbrev tbWitX : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, 1 / 2], ![1, 0]]
private noncomputable abbrev tbWitW : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
private noncomputable abbrev tbWitXn := rowRmsNormApprox 1 1 (1 / 2) tbWitX
private noncomputable abbrev tbWitS := Matrix.of fun a b =>
  ((1 / Real.sqrt 2) • ((tbWitXn * tbWitW) * (tbWitXn * tbWitW).transpose)) a b - 7 / 10
private noncomputable abbrev tbWitH1 := tbWitX + rowSoftmaxApprox 1 1 tbWitS * (tbWitXn * tbWitW)
private noncomputable abbrev tbWitH1e := tbWitX + exactAttention
  (exactRowRmsNorm (1 / 2) tbWitX * tbWitW) (exactRowRmsNorm (1 / 2) tbWitX * tbWitW)
  (exactRowRmsNorm (1 / 2) tbWitX * tbWitW)

private theorem tbWit_sq34 :
    (115 / 100 : ℝ) ≤ 1 / Real.sqrt (3 / 4 : ℝ) ∧ 1 / Real.sqrt (3 / 4 : ℝ) ≤ 116 / 100 := by
  have hp : 0 < Real.sqrt (3 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hhi : Real.sqrt (3 / 4 : ℝ) ≤ 100 / 115 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlo : (100 / 116 : ℝ) ≤ Real.sqrt (3 / 4 : ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩

private theorem tbWit_W_mul (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    (M * tbWitW) a b = (1 / 8) * M a b := by simp [tbWitW, mul_comm]

private theorem tbWit_blk_xn_bounds :
    (∀ a b, |tbWitX a b| ≤ 1) ∧
    (∀ a b, tbWitXn a b = if a = 0 then (9 / 8) * tbWitX a b else tbWitX a b) ∧
    (∀ a b, |tbWitXn a b| ≤ 1) ∧
    (∀ a b, exactRowRmsNorm (1 / 2) tbWitX a b =
      if a = 0 then (1 / Real.sqrt (3 / 4)) * tbWitX a b else tbWitX a b) ∧
    (∀ a b, |exactRowRmsNorm (1 / 2) tbWitX a b| ≤ 1) ∧
    (∀ a b, |tbWitXn a b - exactRowRmsNorm (1 / 2) tbWitX a b| ≤ 1 / 50) := by
  have hXn (a b : Fin 2) : tbWitXn a b = if a = 0 then (9 / 8) * tbWitX a b else tbWitX a b := by
    fin_cases a <;> fin_cases b <;> norm_num [tbWitXn, rowRmsNormApprox, rmsNormApprox,
      invSqrtApprox, wilkesPair, tbWitX, Fin.sum_univ_two]
  have hXe (a b : Fin 2) : exactRowRmsNorm (1 / 2) tbWitX a b =
      if a = 0 then (1 / Real.sqrt (3 / 4)) * tbWitX a b else tbWitX a b := by
    fin_cases a <;> fin_cases b <;> norm_num [exactRowRmsNorm, rmsNorm, tbWitX, Fin.sum_univ_two,
      div_eq_mul_inv, mul_comm]
  have h43 : (115 / 100 : ℝ) ≤ Real.sqrt 4 / Real.sqrt 3 ∧ Real.sqrt 4 / Real.sqrt 3 ≤ 116 / 100 :=
    by simpa only [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), one_div, inv_div] using tbWit_sq34
  refine ⟨fun a b => by fin_cases a <;> fin_cases b <;> norm_num [tbWitX], hXn,
    fun a b => by fin_cases a <;> fin_cases b <;> norm_num [hXn, tbWitX], hXe, fun a b => ?_,
    fun a b => ?_⟩
  · rw [hXe]
    fin_cases a <;> fin_cases b <;>
      simp only [tbWitX, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, one_ne_zero] <;>
      rw [abs_le] <;> exact ⟨by linarith [tbWit_sq34.1], by linarith [tbWit_sq34.2]⟩
  · rw [hXn, hXe]
    fin_cases a <;> fin_cases b <;>
      simp only [tbWitX, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, one_ne_zero, sub_self, abs_zero] <;>
      norm_num <;> rw [abs_le] <;> exact ⟨by linarith [h43.1], by linarith [h43.2]⟩

private theorem tbWit_blk_sm_dot_bd (a b : Fin 2) :
    (0 ≤ 1 / Real.sqrt 2 * ((tbWitXn * tbWitW) * (tbWitXn * tbWitW).transpose) a b ∧
      1 / Real.sqrt 2 * ((tbWitXn * tbWitW) * (tbWitXn * tbWitW).transpose) a b ≤ 1 / 64) ∧
    (0 ≤ 1 / Real.sqrt 2 * ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
        (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose) a b ∧
      1 / Real.sqrt 2 * ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
        (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose) a b ≤ 1 / 64) := by
  obtain ⟨_, hXn_val, _, hXne_val, _, _⟩ := tbWit_blk_xn_bounds
  have hs2 : 0 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 1 :=
    ⟨by positivity, (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))⟩
  have hdot1 : 0 ≤ ((tbWitXn * tbWitW) * (tbWitXn * tbWitW).transpose) a b ∧
      ((tbWitXn * tbWitW) * (tbWitXn * tbWitW).transpose) a b ≤ 1 / 64 := by
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, tbWit_W_mul, hXn_val, tbWitX,
        Fin.sum_univ_two]
  have hdot2 : 0 ≤ ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
      (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose) a b ∧
      ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
      (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose) a b ≤ 1 / 64 := by
    have h43 : (115 / 100 : ℝ) ≤ Real.sqrt 4 / Real.sqrt 3 ∧
        Real.sqrt 4 / Real.sqrt 3 ≤ 116 / 100 := by
      simpa only [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), one_div, inv_div] using tbWit_sq34
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hXne_val, Fin.sum_univ_two] <;>
      norm_num [tbWitX] <;>
      nlinarith [h43.1, h43.2]
  exact ⟨⟨mul_nonneg hs2.1.le hdot1.1, by nlinarith⟩, ⟨mul_nonneg hs2.1.le hdot2.1, by nlinarith⟩⟩

private theorem tbWit_blk_sm_bounds :
    (∀ a b, |tbWitS a b| ≤ 3 / 4) ∧ (∀ a, |1 - ∑ k : Fin 2, expApprox 1 (tbWitS a k)| ≤ 1 / 4) ∧
    (∀ a b, 47 / 100 ≤ rowSoftmaxApprox 1 1 tbWitS a b ∧
      rowSoftmaxApprox 1 1 tbWitS a b ≤ 51 / 100) ∧
    (∀ a b, 48 / 100 ≤ softmax ((1 / Real.sqrt 2) • ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
        (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose) a) b ∧
      softmax ((1 / Real.sqrt 2) • ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
        (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose) a) b ≤ 52 / 100) := by
  have he_ap (a k : Fin 2) : 4225 / 10000 ≤ expApprox 1 (tbWitS a k) ∧
      expApprox 1 (tbWitS a k) ≤ 4356 / 10000 := by
    have h := (tbWit_blk_sm_dot_bd a k).1
    have hlo : (65 / 100 : ℝ) ≤ 1 + tbWitS a k / 2 := by
      dsimp only [tbWitS, Matrix.of_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
      linarith [h.1]
    have hhi : 1 + tbWitS a k / 2 ≤ 66 / 100 := by
      dsimp only [tbWitS, Matrix.of_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
      linarith [h.2]
    rw [show expApprox 1 (tbWitS a k) = (1 + tbWitS a k / 2) ^ 2 by
      norm_num [expApprox]]
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨fun a b => by
      have h := (tbWit_blk_sm_dot_bd a b).1
      dsimp only [tbWitS, Matrix.of_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, abs_le]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun a => by
      simp only [Fin.sum_univ_two, abs_le]
      exact ⟨by linarith [(he_ap a 0).2, (he_ap a 1).2],
        by linarith [(he_ap a 0).1, (he_ap a 1).1]⟩,
    fun a b => by
      have hinv : 11288 / 10000 ≤ invApprox 1 (∑ k : Fin 2, expApprox 1 (tbWitS a k)) ∧
          invApprox 1 (∑ k : Fin 2, expApprox 1 (tbWitS a k)) ≤ 11550 / 10000 := by
        simp only [invApprox, Fin.sum_univ_two, Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one]
        exact ⟨by linarith [(he_ap a 0).2, (he_ap a 1).2],
          by linarith [(he_ap a 0).1, (he_ap a 1).1]⟩
      rw [rowSoftmaxApprox, Matrix.of_apply, softmaxApprox]
      exact ⟨by nlinarith [(he_ap a b).1, hinv.1], by nlinarith [(he_ap a b).2, hinv.2]⟩,
    fun a b => by
      let r_a := ((1 / Real.sqrt 2) • ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
        (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose)) a
      have he (k : Fin 2) : 1 ≤ Real.exp (r_a k) ∧ Real.exp (r_a k) ≤ 64 / 63 := by
        have hk := (tbWit_blk_sm_dot_bd a k).2
        refine ⟨Real.one_le_exp
          (by simpa only [r_a, Matrix.smul_apply, smul_eq_mul] using hk.1), ?_⟩
        have h1 := Real.add_one_le_exp (-r_a k)
        rw [Real.exp_neg] at h1
        have h2 := mul_le_mul_of_nonneg_left (show (63 / 64 : ℝ) ≤ (Real.exp (r_a k))⁻¹ by
          have : r_a k ≤ 1 / 64 := by simpa only [r_a, Matrix.smul_apply, smul_eq_mul] using hk.2
          linarith) (Real.exp_pos (r_a k)).le
        rw [mul_inv_cancel₀ (Real.exp_pos (r_a k)).ne'] at h2
        linarith
      change 48 / 100 ≤ softmax r_a b ∧ softmax r_a b ≤ 52 / 100
      simp only [softmax, Fin.sum_univ_two]
      exact ⟨(le_div_iff₀ (by linarith [(he 0).1, (he 1).1])).mpr
          (by linarith [(he b).1, (he 0).2, (he 1).2]),
        (div_le_iff₀ (by linarith [(he 0).1, (he 1).1])).mpr
          (by linarith [(he b).2, (he 0).1, (he 1).1])⟩⟩

private theorem tbWit_blk_h1_diff_and_ex :
    (∀ a b, |tbWitH1 a b - tbWitH1e a b| ≤ 1 / 50) ∧ (∀ a b, |tbWitH1e a b| ≤ 5 / 4) := by
  obtain ⟨hMX, _, hXn_bd, _, hXne_bd, hXn_diff⟩ := tbWit_blk_xn_bounds
  obtain ⟨_, _, hsm_ap, hsm_ex⟩ := tbWit_blk_sm_bounds
  refine ⟨fun a b => by
      let r_a := ((1 / Real.sqrt 2) • ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
        (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose)) a
      simp only [tbWitH1, tbWitH1e, exactAttention, exactRowSoftmax, Matrix.add_apply]
      rw [Matrix.mul_apply, Matrix.mul_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have hterm (k : Fin 2) : |rowSoftmaxApprox 1 1 tbWitS a k * (tbWitXn * tbWitW) k b -
          exactRowSoftmax ((1 / Real.sqrt 2) • ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
            (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose)) a k *
            (exactRowRmsNorm (1 / 2) tbWitX * tbWitW) k b| ≤ 1 / 100 := by
        rw [tbWit_W_mul, tbWit_W_mul, exactRowSoftmax, Matrix.of_apply]
        have hsm : 48 / 100 ≤ softmax r_a k ∧ softmax r_a k ≤ 52 / 100 := hsm_ex a k
        have hs_d : |rowSoftmaxApprox 1 1 tbWitS a k - softmax r_a k| ≤ 1 / 20 :=
          abs_le.mpr ⟨by linarith [(hsm_ap a k).1, hsm.2], by linarith [(hsm_ap a k).2, hsm.1]⟩
        have hrw : rowSoftmaxApprox 1 1 tbWitS a k * ((1 / 8) * tbWitXn k b) -
            softmax r_a k * ((1 / 8) * exactRowRmsNorm (1 / 2) tbWitX k b) =
            (1 / 8) * ((rowSoftmaxApprox 1 1 tbWitS a k - softmax r_a k) * tbWitXn k b +
              softmax r_a k * (tbWitXn k b - exactRowRmsNorm (1 / 2) tbWitX k b)) := by ring
        have hsub_le : |softmax r_a k| ≤ 52 / 100 :=
          abs_le.mpr ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
        have ht1 := mul_le_mul hs_d (hXn_bd k b) (abs_nonneg _) (by norm_num)
        have ht2 := mul_le_mul hsub_le (hXn_diff k b) (abs_nonneg _) (by norm_num)
        have htri := abs_add_le ((rowSoftmaxApprox 1 1 tbWitS a k - softmax r_a k) * tbWitXn k b)
          (softmax r_a k * (tbWitXn k b - exactRowRmsNorm (1 / 2) tbWitX k b))
        rw [abs_mul, abs_mul] at htri
        rw [hrw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ => hterm k).trans_eq (by norm_num)),
    fun a b => by
      have hAe : |exactAttention (exactRowRmsNorm (1 / 2) tbWitX * tbWitW)
          (exactRowRmsNorm (1 / 2) tbWitX * tbWitW)
          (exactRowRmsNorm (1 / 2) tbWitX * tbWitW) a b| ≤ 1 / 4 := by
        let r_a := ((1 / Real.sqrt 2) • ((exactRowRmsNorm (1 / 2) tbWitX * tbWitW) *
          (exactRowRmsNorm (1 / 2) tbWitX * tbWitW).transpose)) a
        rw [exactAttention, exactRowSoftmax, Matrix.mul_apply, Fin.sum_univ_two, tbWit_W_mul,
          tbWit_W_mul]
        have ht (k : Fin 2) :
            |softmax r_a k * ((1 / 8) * exactRowRmsNorm (1 / 2) tbWitX k b)| ≤ 1 / 8 := by
          have hsm : 48 / 100 ≤ softmax r_a k ∧ softmax r_a k ≤ 52 / 100 := hsm_ex a k
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
            abs_of_nonneg (by linarith [hsm.1])]
          nlinarith [hsm.2, hXne_bd k b, abs_nonneg (exactRowRmsNorm (1 / 2) tbWitX k b)]
        simpa only [Matrix.of_apply, Nat.cast_ofNat, r_a,
          show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] using
          (abs_add_le _ _).trans (add_le_add (ht 0) (ht 1))
      exact (abs_add_le (tbWitX a b) _).trans (by linarith [hMX a b, hAe])⟩

private theorem tbWit_blk_h1_bounds :
    (∀ a b, |tbWitH1 a b| ≤ 5 / 4) ∧
    (∀ a, 1 / 2 ≤ 1 * ((∑ l : Fin 2, tbWitH1 a l ^ 2) / 2 + 1 / 2) ∧
      1 * ((∑ l : Fin 2, tbWitH1 a l ^ 2) / 2 + 1 / 2) ≤ 25 / 16) := by
  obtain ⟨hMX, _, hXn_bd, _, _, _⟩ := tbWit_blk_xn_bounds
  obtain ⟨_, _, hsm_ap, _⟩ := tbWit_blk_sm_bounds
  have hAttn_bd (a b : Fin 2) : |(rowSoftmaxApprox 1 1 tbWitS * (tbWitXn * tbWitW)) a b| ≤ 3 / 16 :=
    by
    rw [Matrix.mul_apply, Fin.sum_univ_two, tbWit_W_mul, tbWit_W_mul]
    have ht (k : Fin 2) : |rowSoftmaxApprox 1 1 tbWitS a k * ((1 / 8) * tbWitXn k b)| ≤ 3 / 32 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
        abs_of_nonneg (by linarith [(hsm_ap a k).1])]
      nlinarith [(hsm_ap a k).2, hXn_bd k b, abs_nonneg (tbWitXn k b)]
    linarith [abs_add_le (rowSoftmaxApprox 1 1 tbWitS a 0 * ((1 / 8) * tbWitXn 0 b))
      (rowSoftmaxApprox 1 1 tbWitS a 1 * ((1 / 8) * tbWitXn 1 b)), ht 0, ht 1]
  have hsq_le {u c : ℝ} (h : |u| ≤ c) : u ^ 2 ≤ c ^ 2 := by
    simpa only [sq, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg u) h
  refine ⟨fun a b => (abs_add_le (tbWitX a b) _).trans (by linarith [hMX a b, hAttn_bd a b]),
    fun a => by
      rw [Fin.sum_univ_two, one_mul]
      refine ⟨by nlinarith [sq_nonneg (tbWitH1 a 0), sq_nonneg (tbWitH1 a 1)], ?_⟩
      have hbd (r c : Fin 2) : |tbWitH1 r c| ≤ |tbWitX r c| + 3 / 16 :=
        (abs_add_le (tbWitX r c) ((rowSoftmaxApprox 1 1 tbWitS * (tbWitXn * tbWitW)) r c)).trans
          (add_le_add le_rfl (hAttn_bd r c))
      fin_cases a
      · have h0 := hsq_le (c := 11 / 16) ((hbd 0 0).trans (by norm_num [tbWitX]))
        have h1 := hsq_le (c := 11 / 16) ((hbd 0 1).trans (by norm_num [tbWitX]))
        change (tbWitH1 0 0 ^ 2 + tbWitH1 0 1 ^ 2) / 2 + 1 / 2 ≤ 25 / 16
        linarith
      · have h0 := hsq_le (c := 19 / 16) ((hbd 1 0).trans (by norm_num [tbWitX]))
        have h1 := hsq_le (c := 3 / 16) ((hbd 1 1).trans (by norm_num [tbWitX]))
        change (tbWitH1 1 0 ^ 2 + tbWitH1 1 1 ^ 2) / 2 + 1 / 2 ≤ 25 / 16
        linarith⟩

private theorem tbWit_ffn_ex_le (i j : Fin 2) :
    |exactFFN (exactRowRmsNorm (1 / 2) tbWitH1e) tbWitW tbWitW i j| ≤ 5 / 128 := by
  have hH1e_bd := tbWit_blk_h1_diff_and_ex.2
  have hms : (1 / 2 : ℝ) ≤ (∑ l : Fin 2, tbWitH1e i l ^ 2) / 2 + 1 / 2 := by
    rw [Fin.sum_univ_two]
    nlinarith [sq_nonneg (tbWitH1e i 0), sq_nonneg (tbWitH1e i 1)]
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ((∑ l : Fin 2, tbWitH1e i l ^ 2) / 2 + 1 / 2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hhn : |exactRowRmsNorm (1 / 2) tbWitH1e i j| ≤ 5 / 2 := by
    rw [exactRowRmsNorm, Matrix.of_apply, rmsNorm, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr (by nlinarith [hH1e_bd i j, hsq])
  have hz : |(exactRowRmsNorm (1 / 2) tbWitH1e * tbWitW) i j| ≤ 5 / 16 := by
    rw [tbWit_W_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith
  have hsig_nn : 0 ≤ Real.sigmoid ((exactRowRmsNorm (1 / 2) tbWitH1e * tbWitW) i j) :=
    (Real.sigmoid_def _).symm ▸ inv_nonneg.mpr (by positivity)
  rw [exactFFN, tbWit_W_mul, Matrix.of_apply, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), silu, abs_mul, abs_of_nonneg hsig_nn]
  have hsig_hi : Real.sigmoid ((exactRowRmsNorm (1 / 2) tbWitH1e * tbWitW) i j) ≤ 1 := by
    rw [Real.sigmoid_def]
    exact inv_le_one_of_one_le₀
      (by linarith [Real.exp_pos (-(exactRowRmsNorm (1 / 2) tbWitH1e * tbWitW) i j)])
  nlinarith

private theorem tbWit_blk_analytic_bounds (i j : Fin 2) :
    (∀ a b, |tbWitH1 a b| ≤ 5 / 4) ∧
    (∀ a, 1 / 2 ≤ 1 * ((∑ l : Fin 2, tbWitH1 a l ^ 2) / 2 + 1 / 2) ∧
      1 * ((∑ l : Fin 2, tbWitH1 a l ^ 2) / 2 + 1 / 2) ≤ 25 / 16) ∧
    (∀ a b, |(rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) a b| ≤ 1 / 4) ∧
    (∀ a b, |1 - (1 / 2) * (1 + expApprox 1
      (-(rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) a b))| ≤ 1 / 4) ∧
    (∀ a b, |((1 / Real.sqrt 2) • ((tbWitXn * tbWitW) * (tbWitXn * tbWitW).transpose)) a b -
      7 / 10| ≤ 3 / 4) ∧
    (∀ a, |1 - ∑ k : Fin 2, expApprox 1 (tbWitS a k)| ≤ 1 / 4) ∧
    |transformerBlockApprox 1 1 1 1 (1 / 2) (7 / 10) (1 / 2)
      tbWitX tbWitW tbWitW tbWitW tbWitW tbWitW i j| ≤ 2 ∧
    |transformerBlockApprox 1 1 1 1 (1 / 2) (7 / 10) (1 / 2)
      tbWitX tbWitW tbWitW tbWitW tbWitW tbWitW i j -
      exactTransformerBlock (1 / 2) tbWitX tbWitW tbWitW tbWitW tbWitW tbWitW i j| ≤ 1 / 5 := by
  obtain ⟨hB_sm, hMy_sm, _, _⟩ := tbWit_blk_sm_bounds
  obtain ⟨hH1_bd, hms2⟩ := tbWit_blk_h1_bounds
  have hH1_diff := tbWit_blk_h1_diff_and_ex.1
  have hH1n_bd (a b : Fin 2) : |rowRmsNormApprox 1 1 (1 / 2) tbWitH1 a b| ≤ 2 := by
    have hms_lo : ∀ _ : (1 : ℕ) ≠ 0, ∀ u, (1 / 2 : ℝ) ≤ 1 * ((∑ l, tbWitH1 u l ^ 2) / 2 + 1 / 2) :=
      fun _ u => (hms2 u).1
    have hms_hi : ∀ _ : (1 : ℕ) ≠ 0, ∀ u, 1 * ((∑ l, tbWitH1 u l ^ 2) / 2 + 1 / 2) ≤ 4 :=
      fun _ u => (hms2 u).2.trans (by norm_num)
    have h_inv := abs_invSqrt_scaled_le (r := 1) (c_lo := 1 / 2) (by norm_num)
      (fun h => hms_lo h a) (fun h => hms_hi h a)
    simp only [one_ne_zero, ↓reduceIte] at h_inv
    rw [rowRmsNormApprox, Matrix.of_apply, rmsNormApprox, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 1), Real.sqrt_one, one_mul]
    exact (mul_le_mul (hH1_bd a b) (h_inv.trans tbWit_inv_sqrt_half) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  have hB_ffn (a b : Fin 2) : |(rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) a b| ≤ 1 / 4 := by
    rw [tbWit_W_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [hH1n_bd a b]
  have hMy_silu (a b : Fin 2) : |1 - (1 / 2) * (1 + expApprox 1
      (-(rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) a b))| ≤ 1 / 4 := by
    have hz := abs_le.mp (hB_ffn a b)
    have h1 : (7 / 8 : ℝ) ≤ 1 + (-(rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) a b) / 2 := by
      linarith
    have h2 : 1 + (-(rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) a b) / 2 ≤ 9 / 8 := by
      linarith
    rw [abs_le, show expApprox 1 (-(rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) a b) =
      (1 + (-(rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) a b) / 2) ^ 2 by
      norm_num [expApprox]]
    exact ⟨by nlinarith, by nlinarith⟩
  have hffn_ap : |ffnApprox 1 1 (1 / 2) (rowRmsNormApprox 1 1 (1 / 2) tbWitH1) tbWitW tbWitW i j| ≤
      1 / 32 := by
    have hm := abs_le.mp (hMy_silu i j)
    have hlo : 0 ≤ sigmoidApprox 1 1 (1 / 2)
        ((rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) i j) := by
      simp only [sigmoidApprox, invApprox, Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one]
      linarith
    have hhi : sigmoidApprox 1 1 (1 / 2)
        ((rowRmsNormApprox 1 1 (1 / 2) tbWitH1 * tbWitW) i j) ≤ 1 := by
      simp only [sigmoidApprox, invApprox, Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one]
      linarith
    rw [ffnApprox, tbWit_W_mul, Matrix.of_apply, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), siluApprox, abs_mul, abs_of_nonneg hlo]
    nlinarith [hB_ffn i j]
  refine ⟨hH1_bd, hms2, hB_ffn, hMy_silu, hB_sm, hMy_sm,
    (abs_add_le _ _).trans (by linarith [hH1_bd i j, hffn_ap]), ?_⟩
  change |(tbWitH1 i j + ffnApprox 1 1 (1 / 2) (rowRmsNormApprox 1 1 (1 / 2) tbWitH1) tbWitW
    tbWitW i j) - (tbWitH1e i j + exactFFN (exactRowRmsNorm (1 / 2) tbWitH1e) tbWitW tbWitW i j)| ≤
    1 / 5
  have htri := abs_add_le (tbWitH1 i j - tbWitH1e i j)
    (ffnApprox 1 1 (1 / 2) (rowRmsNormApprox 1 1 (1 / 2) tbWitH1) tbWitW tbWitW i j -
      exactFFN (exactRowRmsNorm (1 / 2) tbWitH1e) tbWitW tbWitW i j)
  rw [show (tbWitH1 i j + ffnApprox 1 1 (1 / 2) (rowRmsNormApprox 1 1 (1 / 2) tbWitH1) tbWitW
      tbWitW i j) - (tbWitH1e i j + exactFFN (exactRowRmsNorm (1 / 2) tbWitH1e) tbWitW tbWitW i j)
    = (tbWitH1 i j - tbWitH1e i j) + (ffnApprox 1 1 (1 / 2) (rowRmsNormApprox 1 1 (1 / 2) tbWitH1)
      tbWitW tbWitW i j - exactFFN (exactRowRmsNorm (1 / 2) tbWitH1e) tbWitW tbWitW i j) by ring]
  linarith [hH1_diff i j, (abs_sub _ _).trans (add_le_add hffn_ap (tbWit_ffn_ex_le i j))]

private theorem tbWit_rms1_ok (P : LeveledParams 3) (hr : 2 * 2 = 2 ^ 3 / 2)
    {sKey aInt eInt : Negacyclic ℤ 8} (hs : ∀ l : Fin 8, |sKey.coeffs l| ≤ P.secretBound)
    (he : ∀ l : Fin 8, |eInt.coeffs l| ≤ P.kskBound)
    (hE : ∀ j : Fin 4, ‖embedInt (pow_ne_zero 3 two_ne_zero)
      (encode (by decide : 1 ≤ 3) (P.Δ 37) (fun l => ((matToVec tbWitX ((finCongr hr).symm l) :
        ℝ) : ℂ)) + eInt) j - (P.Δ 37 : ℂ) * ((matToVec tbWitX ((finCongr hr).symm j) : ℝ) : ℂ)‖ ≤
      12)
    (hq : P.Δ 32 * (1 * (Real.sqrt (3 / 4 : ℝ))⁻¹) +
      ckksRowRmsNormErr P 2 1 32 1 1 (3 / 4) (1 / 4) 12 < (P.q 32 : ℝ) / 2)
    (hhom : ckksRowRmsNormErr P 2 1 32 1 1 (3 / 4) (1 / 4) 12 / P.Δ 32 < 1 / 8) (i j : Fin 2) :
    ‖decrypt (pow_ne_zero 3 two_ne_zero) (P.Δ 32) (castPoly sKey)
        (ckksRowRmsNorm P hr (tbWitRlk P sKey aInt eInt) 1 32 (tbWitRot P sKey aInt eInt _) 1
          (1 / 2) (encrypt (castPoly (q := P.q 37) sKey) (castPoly aInt)
            (encode (by decide : 1 ≤ 3) (P.Δ 37)
              (fun l => ((matToVec tbWitX ((finCongr hr).symm l) : ℝ) : ℂ))) eInt))
        (finCongr hr (finProdFinEquiv (i, j))) - (exactRowRmsNorm (1 / 2) tbWitX i j : ℂ)‖ <
      1 / 4 := by
  have hrlk : P.ValidRelinKeys sKey (tbWitRlk P sKey aInt eInt) :=
    ⟨hs, fun _ => ⟨fun _ => eInt, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩⟩
  have hMX (a b : Fin 2) : |tbWitX a b| ≤ 1 := by fin_cases a <;> fin_cases b <;> norm_num [tbWitX]
  have hms1 (a : Fin 2) : 3 / 4 ≤ 1 * ((∑ l : Fin 2, tbWitX a l ^ 2) / 2 + 1 / 2) ∧
      1 * ((∑ l : Fin 2, tbWitX a l ^ 2) / 2 + 1 / 2) ≤ 1 := by
    fin_cases a <;> norm_num [tbWitX, Fin.sum_univ_two]
  have hq' : P.Δ 32 * (1 * (Real.sqrt 1 * if (1 : ℕ) = 0 then 1 else (Real.sqrt (3 / 4 : ℝ))⁻¹)) +
      ckksRowRmsNormErr P 2 1 32 1 1 (3 / 4) (1 / 4) 12 < (P.q 32 : ℝ) / 2 := by
    simpa only [Real.sqrt_one, one_mul, one_ne_zero, ↓reduceIte] using hq
  let ct_X : Ciphertext 8 (P.q 37) := encrypt (castPoly (q := P.q 37) sKey) (castPoly aInt)
    (encode (by decide : 1 ≤ 3) (P.Δ 37)
      (fun l => ((matToVec tbWitX ((finCongr hr).symm l) : ℝ) : ℂ))) eInt
  have hdec := decrypt_ckksRowRmsNorm_error_le P hr hrlk (tbWitRot P sKey aInt eInt _)
    (fun _ _ _ _ => ⟨fun _ => eInt, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩) 1 (1 / 2) ct_X _
    tbWitX
    (B := 1) (c_lo := 3 / 4) (M_b := 1 / 4) (E_in := 12) (by norm_num) hMX i j
    (fun h => absurd h one_ne_zero) (fun _ => by norm_num) (fun _ a => (hms1 a).1)
    (fun _ a => (hms1 a).2.trans (by norm_num))
    (fun _ a => abs_le.mpr ⟨by linarith [(hms1 a).1], by linarith [(hms1 a).2]⟩)
    (phase_encrypt (castPoly (q := P.q 37) sKey) (castPoly aInt) _ eInt) hE hq'
  have han : |exactRowRmsNorm (1 / 2) tbWitX i j| *
      |1 * ((∑ l : Fin 2, tbWitX i l ^ 2) / 2 + 1 / 2) - 1| ^ (2 ^ 1) ≤ 1 / 8 := by
    have hsr : (1 / 2 : ℝ) ≤ Real.sqrt ((∑ l : Fin 2, tbWitX i l ^ 2) / 2 + 1 / 2) :=
      (Real.le_sqrt (by norm_num) (by linarith [(hms1 i).1])).mpr (by linarith [(hms1 i).1])
    have hex : |exactRowRmsNorm (1 / 2) tbWitX i j| ≤ 2 := by
      rw [exactRowRmsNorm, Matrix.of_apply, rmsNorm, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by linarith [(hms1 i).1]))]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith [(hms1 i).1]))).mpr
        (by nlinarith [hMX i j, hsr])
    nlinarith [pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [(hms1 i).1], by linarith [(hms1 i).2]⟩ :
        |1 * ((∑ l : Fin 2, tbWitX i l ^ 2) / 2 + 1 / 2) - 1| ≤ 1 / 4) 2]
  exact (hdec.trans_lt (add_lt_add_of_lt_of_le hhom han)).trans_eq (by norm_num)

private theorem tbWit_blk_ok (P : LeveledParams 3) (hr : 2 * 2 = 2 ^ 3 / 2)
    {sKey aInt eInt : Negacyclic ℤ 8} (hs : ∀ l : Fin 8, |sKey.coeffs l| ≤ P.secretBound)
    (he : ∀ l : Fin 8, |eInt.coeffs l| ≤ P.kskBound)
    (hE : ∀ (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (l : Fin 4),
      ‖embedInt (pow_ne_zero 3 two_ne_zero)
          (encode (by decide : 1 ≤ 3) (P.Δ k)
            (fun l' => ((matToVec M ((finCongr hr).symm l') : ℝ) : ℂ)) + eInt) l -
        (P.Δ k : ℂ) * ((matToVec M ((finCongr hr).symm l) : ℝ) : ℂ)‖ ≤ 12)
    (hnowrap : P.Δ 0 * 2 + ckksTransformerBlockErr P 2 1 1 1 0 1 (1 / 2) 1 (1 / 8) 12 12
      (1 / 2) (9 / 16) (3 / 4) (1 / 4) (1 / 4) (1 / 4) 4 < (P.q 0 : ℝ) / 2)
    (hdiv : ckksTransformerBlockErr P 2 1 1 1 0 1 (1 / 2) 1 (1 / 8) 12 12 (1 / 2) (9 / 16)
      (3 / 4) (1 / 4) (1 / 4) (1 / 4) 4 / P.Δ 0 < 1 / 20) (i j : Fin 2) :
    let keys : TransformerBlockKeys P 1 1 1 0 :=
      ⟨tbWitRot P sKey aInt eInt _, tbWitMMKeys P sKey aInt eInt _,
       tbWitMMKeys P sKey aInt eInt _, tbWitMMKeys P sKey aInt eInt _,
       tbWitRot P sKey aInt eInt _, tbWitMMKeys P sKey aInt eInt _,
       tbWitRot P sKey aInt eInt _, tbWitMMKeys P sKey aInt eInt _,
       tbWitRot P sKey aInt eInt _, tbWitMMKeys P sKey aInt eInt _,
       tbWitMMKeys P sKey aInt eInt _⟩
    let diags := encodeTransformerBlockDiags (by decide : 1 ≤ 3) P hr 1 1 1 0
    let enc (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) := encrypt (castPoly (q := P.q k) sKey)
      (castPoly aInt) (encode (by decide : 1 ≤ 3) (P.Δ k) fun l =>
        ((matToVec M ((finCongr hr).symm l) : ℝ) : ℂ)) eInt
    ‖decrypt (pow_ne_zero 3 two_ne_zero) (P.Δ 0) (castPoly sKey)
        (ckksTransformerBlock P hr (tbWitRlk P sKey aInt eInt) 1 1 1 0 keys diags 1 (1 / 2)
          (7 / 10) (1 / 2) (enc 37 tbWitX) (enc 31 tbWitW) (enc 32 tbWitW) (enc 32 tbWitW)
          (enc 12 tbWitW) (enc 3 tbWitW)) (finCongr hr (finProdFinEquiv (i, j))) -
      (exactTransformerBlock (1 / 2) tbWitX tbWitW tbWitW tbWitW tbWitW tbWitW i j : ℂ)‖ <
      1 / 4 := by
  intro keys diags enc
  have hrlk : P.ValidRelinKeys sKey (tbWitRlk P sKey aInt eInt) :=
    ⟨hs, fun _ => ⟨fun _ => eInt, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩⟩
  have hdiags : ValidTransformerBlockDiags P hr 1 1 1 0 4 diags := by
    simpa only [show ((2 ^ 3 : ℕ) : ℝ) / 2 = 4 by norm_num] using
      validTransformerBlockDiags_encodeTransformerBlockDiags (by decide : 1 ≤ 3) P hr 1 1 1 0
  have hms1 (a : Fin 2) : 3 / 4 ≤ 1 * ((∑ l : Fin 2, tbWitX a l ^ 2) / 2 + 1 / 2) ∧
      1 * ((∑ l : Fin 2, tbWitX a l ^ 2) / 2 + 1 / 2) ≤ 1 := by
    fin_cases a <;> norm_num [tbWitX, Fin.sum_univ_two]
  have hanal := tbWit_blk_analytic_bounds
  obtain ⟨_, hms2, hB_ffn, hMy_silu, hB_sm, hMy_sm, _, _⟩ := hanal i j
  have hdec := decrypt_ckksTransformerBlock_error_le P hr hrlk keys diags
    (tbWit_validKeys P hr hs he) hdiags 1 (1 / 2) (7 / 10) (1 / 2)
    (enc 37 tbWitX) (enc 31 tbWitW) (enc 32 tbWitW) (enc 32 tbWitW) (enc 12 tbWitW) (enc 3 tbWitW)
    _ _ _ _ _ _ tbWitX tbWitW tbWitW tbWitW tbWitW tbWitW
    (M_X := 1) (M_W := 1 / 8) (E_X := 12) (E_W := 12) (c_lo := 1 / 2) (M_b := 9 / 16)
    (B_sm := 3 / 4) (M_y_sm := 1 / 4) (B_ffn := 1 / 4) (M_y_silu := 1 / 4) (ε_diag := 4)
    (M_out := 2) (E_blk := 1 / 5)
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [tbWitX])
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [tbWitW])
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [tbWitW])
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [tbWitW])
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [tbWitW])
    (fun a b => by fin_cases a <;> fin_cases b <;> norm_num [tbWitW])
    (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _)
    (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _)
    (hE 37 tbWitX) (hE 31 tbWitW) (hE 32 tbWitW) (hE 32 tbWitW) (hE 12 tbWitW) (hE 3 tbWitW)
    (fun _ => by norm_num) (fun _ a => by linarith [(hms1 a).1])
    (fun _ a => by linarith [(hms1 a).2])
    (fun _ a => abs_le.mpr ⟨by linarith [(hms1 a).1], by linarith [(hms1 a).2]⟩)
    hB_sm (fun _ u => by simpa only [Matrix.of_apply, Nat.cast_ofNat] using hMy_sm u)
    (fun _ a => by simpa only [Nat.cast_ofNat] using (hms2 a).1)
    (fun _ a => by simpa only [Nat.cast_ofNat] using (hms2 a).2.trans (by norm_num))
    (fun _ a => by
      simpa only [Nat.cast_ofNat] using
        abs_le.mpr ⟨by linarith [(hms2 a).1], by linarith [(hms2 a).2]⟩)
    hB_ffn (fun _ => hMy_silu) (fun a b => (hanal a b).2.2.2.2.2.2.1) hnowrap i j
    (hanal i j).2.2.2.2.2.2.2
  linarith

private theorem tbWit_rms1_hq
    (hR1_13 : ckksRowRmsNormErr tbWitParams 2 1 32 1 1 (3 / 4) (1 / 4) 12 ≤ 10 ^ 13)
    (h13 : (10 ^ 13 : ℝ) < (2 : ℝ) ^ 360) (hhalf : (3 : ℝ) < (2 : ℝ) ^ 360 / 2) :
    tbWitParams.Δ 32 * (1 * (Real.sqrt (3 / 4 : ℝ))⁻¹) +
      ckksRowRmsNormErr tbWitParams 2 1 32 1 1 (3 / 4) (1 / 4) 12 < (tbWitParams.q 32 : ℝ) / 2 := by
  have hs34 : (Real.sqrt (3 / 4 : ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h32 : (2 : ℝ) ^ 360 ≤ (2 : ℝ) ^ (360 + 360 * 32) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hq32 : (tbWitParams.q 32 : ℝ) = (2 : ℝ) ^ 360 * (2 : ℝ) ^ (360 + 360 * 32) := by
    change (tbWitQ 32 : ℝ) = _
    rw [tbWitQ_def, Nat.cast_pow, Nat.cast_ofNat,
      show 720 + 360 * 32 = 360 + (360 + 360 * 32) by omega, pow_add]
  rw [show tbWitParams.Δ 32 = (2 : ℝ) ^ 360 from rfl, hq32]
  generalize (2 : ℝ) ^ 360 = D at h13 hhalf h32 ⊢
  have hD : 0 < D := lt_trans (by norm_num) h13
  have h1 : D * (1 * (Real.sqrt (3 / 4 : ℝ))⁻¹) +
      ckksRowRmsNormErr tbWitParams 2 1 32 1 1 (3 / 4) (1 / 4) 12 ≤ D * 3 := by
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 * (Real.sqrt (3 / 4 : ℝ))⁻¹ ≤ 2 by linarith [hs34]) hD.le
    linarith [hmul, hR1_13.trans h13.le]
  have h2 := mul_lt_mul_of_pos_left hhalf hD
  rw [show D * (D / 2) = D * D / 2 by ring] at h2
  have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h32 hD.le)
    (by norm_num : (0 : ℝ) ≤ 2)
  exact lt_of_le_of_lt h1 (h2.trans_le h3)

/-- Closed non-degenerate `r = 2, m = 3` (`2 × 2` packed token matrix with distinct row norms
`ms₀ = 3 / 4`, `ms₁ = 1`, `W_* = (1 / 8) • 1`, `s = 1`, `ε = 1 / 2`, `c_sm = 7 / 10`,
`c_silu = 1 / 2`, `r_rms = r_exp = r_inv = 1`) witness with decryption error `< 1 / 4`. -/
private example (i j : Fin 2) :
    let hr : 2 * 2 = 2 ^ 3 / 2 := by decide
    let aInt : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![3, 1, 2, -1, 1, 0, -2, 1]
    let rlk := tbWitRlk tbWitParams argmaxWitKey aInt argmaxWitNoise
    let keys : TransformerBlockKeys tbWitParams 1 1 1 0 :=
      ⟨tbWitRot tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitMMKeys tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitMMKeys tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitMMKeys tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitRot tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitMMKeys tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitRot tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitMMKeys tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitRot tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitMMKeys tbWitParams argmaxWitKey aInt argmaxWitNoise _,
       tbWitMMKeys tbWitParams argmaxWitKey aInt argmaxWitNoise _⟩
    let diags := encodeTransformerBlockDiags (by decide : 1 ≤ 3) tbWitParams hr 1 1 1 0
    let enc (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :=
      encrypt (castPoly (q := tbWitParams.q k) argmaxWitKey)
        (castPoly aInt) (encode (by decide : 1 ≤ 3) (tbWitParams.Δ k) fun l =>
          ((matToVec M ((finCongr hr).symm l) : ℝ) : ℂ)) argmaxWitNoise
    ‖decrypt (pow_ne_zero 3 two_ne_zero) (tbWitParams.Δ 32) (castPoly argmaxWitKey)
        (ckksRowRmsNorm tbWitParams hr rlk 1 32
          (tbWitRot tbWitParams argmaxWitKey aInt argmaxWitNoise _) 1 (1 / 2) (enc _ tbWitX))
        (finCongr hr (finProdFinEquiv (i, j))) - (exactRowRmsNorm (1 / 2) tbWitX i j : ℂ)‖ <
      1 / 4 ∧
    ‖decrypt (pow_ne_zero 3 two_ne_zero) (tbWitParams.Δ 0) (castPoly argmaxWitKey)
        (ckksTransformerBlock tbWitParams hr rlk 1 1 1 0 keys diags 1 (1 / 2) (7 / 10) (1 / 2)
          (enc _ tbWitX) (enc _ tbWitW) (enc _ tbWitW) (enc _ tbWitW) (enc _ tbWitW) (enc _ tbWitW))
        (finCongr hr (finProdFinEquiv (i, j))) -
      (exactTransformerBlock (1 / 2) tbWitX tbWitW tbWitW tbWitW tbWitW tbWitW i j : ℂ)‖ <
      1 / 4 := by
  intro hr aInt _rlk _keys _diags _enc
  have hs : ∀ l : Fin 8, |argmaxWitKey.coeffs l| ≤ 1 := fun l => by
    fin_cases l <;> decide
  have he : ∀ l : Fin 8, |argmaxWitNoise.coeffs l| ≤ 1 := fun l => by
    fin_cases l <;> decide
  have hE (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (l : Fin 4) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (encode (by decide : 1 ≤ 3) (tbWitParams.Δ k)
            (fun l' => ((matToVec M ((finCongr hr).symm l') : ℝ) : ℂ)) + argmaxWitNoise) l -
        (tbWitParams.Δ k : ℂ) * ((matToVec M ((finCongr hr).symm l) : ℝ) : ℂ)‖ ≤ 12 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) _ _ argmaxWitNoise (B := 1)
      (fun t => by exact_mod_cast he t) l).trans (by norm_num)
  have hR1_13 : ckksRowRmsNormErr tbWitParams 2 1 32 1 1 (3 / 4) (1 / 4) 12 ≤ 10 ^ 13 := by
    have h := (tbWitRms 32 (M_X := 1) (c_lo := 3 / 4) (M_b := 1 / 4) (E := 12) (B := 10 ^ 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    norm_num at h ⊢
    exact h
  have h13 : (10 ^ 13 : ℝ) < (2 : ℝ) ^ 360 := lt_of_lt_of_le (by norm_num) tbWit_pow104_le_pow360
  have h350 : (2 : ℝ) ^ 350 ≤ (2 : ℝ) ^ 360 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hhalf : (3 : ℝ) < (2 : ℝ) ^ 360 / 2 := (lt_div_iff₀ (by norm_num)).mpr
    (lt_trans (by norm_num : (3 : ℝ) * 2 < 10 ^ 13) h13)
  constructor
  · exact tbWit_rms1_ok tbWitParams hr hs he (hE 37 tbWitX) (tbWit_rms1_hq hR1_13 h13 hhalf) (by
      rw [div_lt_iff₀ (tbWitParams.Δ_pos 32)]
      exact lt_of_le_of_lt hR1_13 (lt_of_lt_of_le (by norm_num : (10 : ℝ) ^ 13 <
        (1 / 8 : ℝ) * (10 : ℝ) ^ 104) (mul_le_mul_of_nonneg_left tbWit_pow104_le_pow360
        (by norm_num : (0 : ℝ) ≤ 1 / 8)))) i j
  · exact @tbWit_blk_ok tbWitParams hr argmaxWitKey aInt argmaxWitNoise hs he hE
      (pow2_nowrap tbCfg (by
        dsimp only [tbCfg]
        rw [show (2 : ℝ) ^ 720 = (2 : ℝ) ^ 360 * (2 : ℝ) ^ 360 by rw [← pow_add]]
        have hhom := tbWit_blk_hom_err_lt
        have hD : (0 : ℝ) < (2 : ℝ) ^ 360 := by positivity
        generalize (2 : ℝ) ^ 360 = D at hhalf h350 hD ⊢
        generalize (2 : ℝ) ^ 350 = E at hhom h350
        have h2 := mul_lt_mul_of_pos_left hhalf hD
        rw [show D * (D / 2) = D * D / 2 by ring] at h2
        linarith))
      (by
        rw [div_lt_iff₀ (tbWitParams.Δ_pos 0)]
        have hhom := tbWit_blk_hom_err_lt
        change _ < (1 / 20 : ℝ) * (2 : ℝ) ^ 360
        rw [show (2 : ℝ) ^ 360 = (2 : ℝ) ^ 350 * (2 : ℝ) ^ 10 by rw [← pow_add]]
        have h10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
        rw [h10]
        have hE : (0 : ℝ) < (2 : ℝ) ^ 350 := by positivity
        generalize (2 : ℝ) ^ 350 = E at hhom hE ⊢
        linarith) i j

end TransformerBlockWitnesses

/-! ### Windowed and Sparse Relinearization-Key Zero-Secret Dummy Witnesses -/

section RelinKeyZeroSecretDummyWitnesses

private theorem relinKey_ne_dummy_of_isKSK_zero_err {s_key : Negacyclic ℤ (2 ^ 1)}
    (hs1 : (s_key ^ 2).coeffs 1 = -2)
    {k : ℕ}
    (ksk : KeySwitchKey (2 ^ 1) ((snParams 1).q k) ((snParams 1).ksLen k))
    (e : Fin ((snParams 1).ksLen k) → Negacyclic ℤ (2 ^ 1))
    (hisksk : IsKSK (snParams 1).b (castPoly s_key) ((castPoly s_key) ^ 2) ksk e)
    (he0 : e ⟨0, by simp [snParams]⟩ = 0) :
    ksk ≠ ⟨fun _ => ⟨0, 0⟩⟩ := by
  intro hdummy
  have hph := hisksk ⟨0, by simp [snParams]⟩
  rw [hdummy, he0, map_zero, add_zero, ← map_pow] at hph
  simp only [Ciphertext.phase, zero_mul, sub_zero, pow_zero, one_smul] at hph
  have hc := congrArg (fun p => p.coeffs 1) hph
  change (0 : ZMod ((snParams 1).q k)) = ((s_key ^ 2).coeffs 1 : ZMod ((snParams 1).q k)) at hc
  rw [hs1] at hc
  have hdvd : (((snParams 1).q k : ℕ) : ℤ) ∣ (-2 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) ((snParams 1).q k)).mp hc.symm
  have hq : (2 : ℤ) < ((snParams 1).q k : ℕ) := by
    have hpow : 2 < 2 ^ (44 + 34 * k) :=
      lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hpow
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) (dvd_neg.mp hdvd)
  omega

-- Regression witness 1 (`ckksWindowRelinKeyLaw` and `ckksChebRelinKeyLaw`): distinct ternary
-- secrets `sPos = ![1, -1]`, `sNeg = ![-1, 1]`, and `0` produce the identical constant dummy key
-- `⟨fun _ => ⟨0, 0⟩⟩` at inactive levels `k = 0` and `k = 3`, while active level `k = 1` produces
-- a genuine non-dummy `IsKSK` key encrypting `sPos ^ 2`.
private example :
    let P := snParams 1
    let sPos : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
    let sNeg : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 1]
    sPos ≠ sNeg ∧
      sPos ^ 2 ≠ 0 ∧
      (∀ i, |sPos.coeffs i| ≤ (P.secretBound : ℤ)) ∧
      (∀ s_key ∈ ({sPos, sNeg, 0} : Set (Negacyclic ℤ (2 ^ 1))),
        (∀ k ∈ ({0, 3} : Set ℕ),
          (ckksWindowRelinKeyLaw P 0 1 s_key (fun _ => PMF.pure 0)).map (fun rlk => rlk k) =
            PMF.pure ⟨fun _ => ⟨0, 0⟩⟩ ∧
          (ckksChebRelinKeyLaw P 1 0 0 s_key (fun _ => PMF.pure 0)).map (fun rlk => rlk k) =
            PMF.pure ⟨fun _ => ⟨0, 0⟩⟩)) ∧
      (∀ rlk ∈ (ckksWindowRelinKeyLaw P 0 1 sPos (fun _ => PMF.pure 0)).support,
        (∃ e, IsKSK P.b (castPoly sPos) ((castPoly sPos) ^ 2) (rlk 1) e ∧
          ∀ j, e j = 0) ∧ rlk 1 ≠ ⟨fun _ => ⟨0, 0⟩⟩) ∧
      (∀ rlk ∈ (ckksChebRelinKeyLaw P 1 0 0 sPos (fun _ => PMF.pure 0)).support,
        (∃ e, IsKSK P.b (castPoly sPos) ((castPoly sPos) ^ 2) (rlk 1) e ∧
          ∀ j, e j = 0) ∧ rlk 1 ≠ ⟨fun _ => ⟨0, 0⟩⟩) := by
  intro P sPos sNeg
  have hsq1 : (sPos ^ 2).coeffs 1 = -2 := by decide
  have hne : sPos ≠ sNeg := fun h => by
    have h0 := congrArg (fun p => p.coeffs 0) h
    simp [sPos, sNeg] at h0
  have hsq_ne : sPos ^ 2 ≠ 0 := fun h => by
    have h1 := congrArg (fun p => p.coeffs 1) h
    simp [hsq1] at h1
  refine ⟨hne, hsq_ne, fun i => by fin_cases i <;> decide, ?_, ?_, ?_⟩
  · intro s_key _ k hk
    rcases hk with rfl | rfl <;>
      exact ⟨ckksWindowRelinKeyLaw_map_inactive P s_key _ _ (by omega),
        ckksWindowRelinKeyLaw_map_inactive P s_key _ _ (by omega)⟩
  · intro rlk hmem
    obtain ⟨e, hisksk, he_supp⟩ :=
      exists_isKSK_of_mem_support_ckksWindowRelinKeyLaw P sPos _ hmem ⟨0, by decide⟩
    have he0 : ∀ j, e j = 0 := fun j => (PMF.mem_support_pure_iff 0 (e j)).mp (he_supp j)
    exact ⟨⟨e, hisksk, he0⟩, relinKey_ne_dummy_of_isKSK_zero_err hsq1 _ e hisksk (he0 _)⟩
  · intro rlk hmem
    obtain ⟨e, hisksk, he_supp⟩ :=
      exists_isKSK_of_mem_support_ckksWindowRelinKeyLaw P sPos _ hmem ⟨0, by decide⟩
    have he0 : ∀ j, e j = 0 := fun j => (PMF.mem_support_pure_iff 0 (e j)).mp (he_supp j)
    exact ⟨⟨e, hisksk, he0⟩, relinKey_ne_dummy_of_isKSK_zero_err hsq1 _ e hisksk (he0 _)⟩

-- Regression witness 2 (`ckksSparseRelinKeyLaw`): proves both outer inactive and internal gap
-- levels emit `PMF.pure ⟨fun _ => ⟨0, 0⟩⟩` independent of `s_key` for an explicit non-contiguous
-- sparse schedule `![1, 4, 6]`, alongside positive non-dummy `IsKSK` witnesses at active levels
-- `1` and `4`.
private example :
    let P := snParams 1
    let sPos : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
    let sNeg : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 1]
    let sched : Fin 3 → ℕ := ![1, 4, 6]
    (∀ s_key ∈ ({sPos, sNeg, 0} : Set (Negacyclic ℤ (2 ^ 1))),
      ∀ k ∈ ({0, 2, 3, 5, 7} : Set ℕ),
        (ckksSparseRelinKeyLaw P sched s_key (fun _ => PMF.pure 0)).map (fun rlk => rlk k) =
          PMF.pure ⟨fun _ => ⟨0, 0⟩⟩) ∧
    (∀ rlk ∈ (ckksSparseRelinKeyLaw P sched sPos (fun _ => PMF.pure 0)).support,
      ((∃ e, IsKSK P.b (castPoly sPos) ((castPoly sPos) ^ 2) (rlk 1) e ∧
          ∀ j, e j = 0) ∧ rlk 1 ≠ ⟨fun _ => ⟨0, 0⟩⟩) ∧
      ((∃ e, IsKSK P.b (castPoly sPos) ((castPoly sPos) ^ 2) (rlk 4) e ∧
          ∀ j, e j = 0) ∧ rlk 4 ≠ ⟨fun _ => ⟨0, 0⟩⟩)) := by
  intro P sPos sNeg sched
  have hsq1 : (sPos ^ 2).coeffs 1 = -2 := by decide
  have hinj : Function.Injective sched := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [sched] at h ⊢
  refine ⟨fun s_key _ k hk => ?_, fun rlk hmem => ⟨?_, ?_⟩⟩
  · rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      exact ckksSparseRelinKeyLaw_map_off_schedule P sched s_key _ _ fun i => by
        fin_cases i <;> decide
  · obtain ⟨e, hisksk, he_supp⟩ :=
      exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P hinj sPos _ hmem ⟨0, by decide⟩
    have he0 : ∀ j, e j = 0 := fun j => (PMF.mem_support_pure_iff 0 (e j)).mp (he_supp j)
    exact ⟨⟨e, hisksk, he0⟩, relinKey_ne_dummy_of_isKSK_zero_err hsq1 _ e hisksk (he0 _)⟩
  · obtain ⟨e, hisksk, he_supp⟩ :=
      exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P hinj sPos _ hmem ⟨1, by decide⟩
    have he0 : ∀ j, e j = 0 := fun j => (PMF.mem_support_pure_iff 0 (e j)).mp (he_supp j)
    exact ⟨⟨e, hisksk, he0⟩, relinKey_ne_dummy_of_isKSK_zero_err hsq1 _ e hisksk (he0 _)⟩

end RelinKeyZeroSecretDummyWitnesses

section MatMulNativeWitnesses

private noncomputable def mmNativeΔ (q : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 => Real.sqrt (mmNativeΔ q ℓ * (q (ℓ + 1) : ℝ) / (q ℓ : ℝ))

private theorem mmNativeΔ_pos (q : ℕ → ℕ) (hq : ∀ ℓ, 0 < q ℓ) : ∀ ℓ, 0 < mmNativeΔ q ℓ
  | 0 => by simp [mmNativeΔ]
  | ℓ + 1 => by
    have hprev := mmNativeΔ_pos q hq ℓ
    have h1 : (0 : ℝ) < q (ℓ + 1) := by exact_mod_cast hq (ℓ + 1)
    have h0 : (0 : ℝ) < q ℓ := by exact_mod_cast hq ℓ
    exact Real.sqrt_pos.mpr (by positivity)

private noncomputable def mmNativeParams (m : ℕ) (q : ℕ → ℕ) (hq : ∀ ℓ, 0 < q ℓ)
    (hqb : ∀ ℓ, q ℓ ≤ 64) : LeveledParams m where
  q := q
  q_pos := hq
  Δ := mmNativeΔ q
  Δ_pos := mmNativeΔ_pos q hq
  scale_step ℓ := by
    have hprev := (mmNativeΔ_pos q hq ℓ).le
    have h1 : (0 : ℝ) < q (ℓ + 1) := by exact_mod_cast hq (ℓ + 1)
    have h0 : (0 : ℝ) < q ℓ := by exact_mod_cast hq ℓ
    rw [mmNativeΔ, Real.sq_sqrt (by positivity)]
    field_simp
  b := 3
  ksLen _ := 2
  q_le_gadget ℓ := by simpa using hqb ℓ
  kskBound := 0
  secretBound := 0
  freshBound := 0

private def mmNativeQ (q3 q2 q1 q0 : ℕ) : ℕ → ℕ
  | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3

private def mmNativeKskFrom {d q ℓ : ℕ} (ls : List (List ℕ × List ℕ)) : KeySwitchKey d q ℓ :=
  ⟨fun j => ⟨Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).1.getD i.val 0 : ZMod q),
             Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).2.getD i.val 0 : ZMod q)⟩⟩

private def mmNativePolyZFrom {d : ℕ} (ls : List ℤ) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => ls.getD i.val 0

private def mmNativeCtFrom {d q : ℕ} (p : List ℕ × List ℕ) : Ciphertext d q :=
  ⟨Negacyclic.ofCoeffs fun i => (p.1.getD i.val 0 : ZMod q),
   Negacyclic.ofCoeffs fun i => (p.2.getD i.val 0 : ZMod q)⟩

private def mmRotTop : List (List (List ℕ × List ℕ)) :=
  [ [([1, 2, 3, 4, 5, 6, 7, 8], [2, 4, 6, 8, 1, 3, 5, 7]),
     ([3, 1, 4, 1, 5, 9, 2, 6], [5, 3, 5, 8, 9, 7, 9, 3])],
    [([2, 3, 5, 7, 11, 13, 17, 1], [1, 1, 2, 3, 5, 8, 13, 2]),
     ([4, 6, 8, 10, 12, 14, 16, 18], [3, 6, 9, 12, 15, 18, 2, 5])],
    [([7, 5, 3, 1, 2, 4, 6, 8], [9, 7, 5, 3, 1, 8, 6, 4]),
     ([1, 3, 5, 7, 9, 11, 13, 15], [2, 5, 8, 11, 14, 17, 1, 4])],
    [([6, 2, 8, 4, 10, 12, 14, 16], [11, 9, 7, 5, 3, 1, 13, 15]),
     ([8, 7, 6, 5, 4, 3, 2, 1], [4, 3, 2, 1, 8, 7, 6, 5])] ]

private def mmRotMid : List (List (List ℕ × List ℕ)) :=
  [ [([1, 3, 2, 4, 5, 7, 6, 8], [2, 1, 4, 3, 6, 5, 8, 7]),
     ([9, 8, 7, 6, 5, 4, 3, 2], [1, 4, 7, 10, 13, 16, 2, 5])],
    [([3, 6, 9, 12, 15, 1, 4, 7], [5, 10, 15, 3, 8, 13, 1, 6]),
     ([2, 5, 8, 11, 14, 0, 3, 6], [4, 8, 12, 16, 3, 7, 11, 15])],
    [([1, 2, 4, 8, 16, 15, 13, 9], [3, 5, 9, 1, 2, 4, 8, 16]),
     ([6, 12, 7, 14, 11, 5, 10, 3], [7, 14, 11, 5, 10, 3, 6, 12])],
    [([4, 9, 14, 2, 7, 12, 0, 5], [8, 13, 1, 6, 11, 16, 4, 9]),
     ([10, 5, 0, 12, 7, 2, 14, 9], [1, 5, 9, 13, 0, 4, 8, 12])] ]

private def mmRlk : List (List ℕ × List ℕ) :=
  [ ([1, 2, 3, 4, 5, 6, 7, 8], [8, 7, 6, 5, 4, 3, 2, 1]),
    ([2, 4, 6, 8, 10, 12, 1, 3], [3, 5, 7, 9, 11, 0, 2, 4]) ]

private def mmDiags : CKKSMatMulDiagsResidues :=
  ⟨ [ [1, 0, -1, 2, 0, 1, -1, 0], [0, 1, 1, 0, -1, 2, 0, 1],
      [-1, 2, 0, 1, 1, 0, 1, -1], [2, -1, 1, 0, 0, 1, -1, 1] ],
    [ [0, 2, -1, 1, 1, 0, 2, -1], [1, -1, 0, 2, 0, 1, -1, 2],
      [2, 0, 1, -1, -1, 1, 0, 1], [-1, 1, 2, 0, 1, -1, 2, 0] ],
    [ [ [1, -1, 2, 0, 1, 0, -1, 1], [0, 1, -1, 2, 0, 1, 1, -1],
        [2, 0, 1, -1, 1, -1, 0, 1], [-1, 1, 0, 1, 2, 0, 1, -1] ],
      [ [0, 2, 1, -1, 1, 1, 0, -1], [1, 0, -1, 1, 2, 0, -1, 1],
        [-1, 1, 2, 0, -1, 1, 1, 0], [2, -1, 0, 1, 0, -1, 1, 1] ] ],
    [ [ [2, 1, 0, -1, 1, -1, 1, 0], [-1, 0, 1, 2, 0, -1, 1, 1],
        [1, -1, 2, 1, 0, 1, -1, 0], [0, 1, -1, 0, 2, 1, 0, -1] ],
      [ [1, 1, -1, 0, 2, 0, 1, -1], [0, -1, 2, 1, -1, 0, 1, 1],
        [2, 0, -1, 1, 1, -1, 0, 2], [-1, 2, 1, 0, 0, 1, -1, 1] ] ] ⟩

private def mmCtA : List ℕ × List ℕ := ([3, 5, 7, 11, 13, 17, 1, 2], [4, 6, 8, 10, 12, 14, 16, 18])
private def mmCtB : List ℕ × List ℕ := ([2, 3, 5, 7, 11, 13, 17, 0], [1, 4, 9, 16, 6, 15, 5, 14])

-- Active m = 3, r = 2, d = 8 pinned native output and exact agreement with CKKS.ckksMatMul.
private example :
    let wP : CKKSMatMulLevelParams := ⟨3, 19, 17, 13, 11, 2, 2, 2⟩
    let wKeys : CKKSMatMulKeysResidues := ⟨mmRotTop, mmRotMid, mmRlk⟩
    let P := mmNativeParams 3 (mmNativeQ 19 17 13 11)
      (by rintro (_ | _ | _ | _) <;> simp [mmNativeQ])
      (by rintro (_ | _ | _ | _) <;> simp [mmNativeQ])
    let keys : MatMulKeys P 0 :=
      ⟨fun k => mmNativeKskFrom (mmRotTop.getD k.val []),
       fun k => mmNativeKskFrom (mmRotMid.getD k.val []),
       mmNativeKskFrom mmRlk⟩
    let diags : MatMulDiags 3 2 :=
      ⟨fun δ => mmNativePolyZFrom (mmDiags.diagSigma.getD δ.val []),
       fun δ => mmNativePolyZFrom (mmDiags.diagTau.getD δ.val []),
       fun k δ => mmNativePolyZFrom ((mmDiags.diagPhi.getD k.val []).getD δ.val []),
       fun k δ => mmNativePolyZFrom ((mmDiags.diagPsi.getD k.val []).getD δ.val [])⟩
    let ctA := mmNativeCtFrom (d := 8) (q := P.q 3) mmCtA
    let ctB := mmNativeCtFrom (d := 8) (q := P.q 3) mmCtB
    let out := ([6, 10, 2, 8, 1, 3, 1, 10], [4, 1, 1, 10, 0, 9, 9, 9])
    ckksMatMulResidues 8 2 wP wKeys mmDiags mmCtA mmCtB = out ∧
      ctResidues (ckksMatMul P 0 rfl keys diags ctA ctB) = out := by
  intro wP wKeys P keys diags ctA ctB out
  have hpin : ckksMatMulResidues 8 2 wP wKeys mmDiags mmCtA mmCtB = out := by decide +kernel
  have hP : ckksMatMulLevelParams P 0 = wP := rfl
  have hK : ckksMatMulKeysResidues keys = wKeys :=
    CKKSMatMulKeysResidues.ext (by decide) (by decide) (by decide)
  have hD : ckksMatMulDiagsResidues diags = mmDiags :=
    CKKSMatMulDiagsResidues.ext (by decide) (by decide) (by decide) (by decide)
  have hA : ctResidues ctA = mmCtA := by decide
  have hB : ctResidues ctB = mmCtB := by decide
  refine ⟨hpin, ?_⟩
  rw [← ckksMatMulResidues_eq P 0 rfl keys diags ctA ctB, hP, hK, hD, hA, hB]
  exact hpin

-- Boundary agreements for q_i = 1 individually at every level on m = 1, r = 1.
private example (i : Fin 4) :
    let q := match i with
      | 0 => mmNativeQ 1 17 13 11 | 1 => mmNativeQ 19 1 13 11
      | 2 => mmNativeQ 19 17 1 11 | 3 => mmNativeQ 19 17 13 1
    let P := mmNativeParams 1 q
      (fun ℓ => by fin_cases i <;> rcases ℓ with _ | _ | _ | _ <;> simp [q, mmNativeQ])
      (fun ℓ => by fin_cases i <;> rcases ℓ with _ | _ | _ | _ <;> simp [q, mmNativeQ])
    let k : MatMulKeys P 0 :=
      ⟨fun _ => mmNativeKskFrom [], fun _ => mmNativeKskFrom [], mmNativeKskFrom []⟩
    let d : MatMulDiags 1 1 := ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩
    ckksMatMulResidues 2 1 (ckksMatMulLevelParams P 0) (ckksMatMulKeysResidues k)
        (ckksMatMulDiagsResidues d) (ctResidues (0 : Ciphertext 2 (P.q 3)))
        (ctResidues (0 : Ciphertext 2 (P.q 3))) =
      ctResidues (ckksMatMul P 0 rfl k d 0 0) := by
  intro q P k d
  exact ckksMatMulResidues_eq P 0 rfl k d 0 0

end MatMulNativeWitnesses

/-! ### Public-Key Canonical CKKS Word Decryption Tests -/

section PublicKeyCanonicalCKKSWordTests

open Cslib.Crypto.RLWE.PublicKey Turing.MultiTapeTM

/-- Universal fail-closed rejection of trailing body garbage, unreduced leading body residues,
empty ciphertexts, and malformed secret keys in `ckksPhaseWord`, plus `none` and invalid phase
words in `ckksDecodePhaseWord`. -/
example (d q : ℕ) (hd : 2 ≤ d) (Δ : ℝ) (sk matW : List Bool) (b0 : ℕ)
    (bs : List ℕ) (g k : ℕ) (hlen : (b0 :: bs).length = d) (hk : 1 ≤ k) :
    let hd0 : d ≠ 0 := by omega
    let ctTrail := encProd encBits (encList encNat) (matW, (b0 :: bs) ++ [g])
    let ctUnred := encProd encBits (encList encNat) (matW, (b0 + k * q) :: bs)
    ckksPhaseWord d q sk ctTrail = none ∧
    ckksPhaseWord d q sk ctUnred = none ∧
    ckksPhaseWord d q sk [] = none ∧
    ckksPhaseWord d q [] ctTrail = none ∧
    ckksPhaseWord d q [true] ctTrail = none ∧
    ckksDecodePhaseWord hd0 q Δ none = none ∧
    ckksDecodePhaseWord hd0 q Δ (some []) = none ∧
    ckksDecodePhaseWord hd0 q Δ (some [true]) = none ∧
    ckksDecodePhaseWord hd0 q Δ (some (encList encNat ((b0 + k * q) :: bs))) = none := by
  intro hd0 ctTrail ctUnred
  have hle : q ≤ k * q := by simpa using Nat.mul_le_mul_right q hk
  have htrail : validPKWord d q ctTrail = false := by
    simp only [validPKWord, ctTrail, Decoder.decode_enc, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    left
    right
    simp only [List.length_append, List.length_singleton]
    omega
  have hunred : validPKWord d q ctUnred = false := by
    simp only [validPKWord, ctUnred, Decoder.decode_enc, List.all_cons, Bool.and_eq_false_iff]
    right
    left
    exact decide_eq_false (by omega)
  have hnil : validMsgWord d q [] = false := by
    have hdec : (Decoder.list Decoder.nat).decode [] = [] := by simp [Decoder.list, frames_nil]
    simp only [validMsgWord, hdec, List.length_nil, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left
    right
    omega
  have htrue : validMsgWord d q [true] = false := by
    have hdec : (Decoder.list Decoder.nat).decode [true] = [0] := by
      simp [Decoder.list, Decoder.nat, frames_of_ne_nil (by decide : ([true] : List Bool) ≠ []),
        ofBits]
    simp only [validMsgWord, hdec, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left
    left
    rw [encList_cons, encList_nil, List.append_nil]
    cases encNat 0 with
    | nil => decide
    | cons _ _ => simp [delimit_cons]
  have hmsgUnred : validMsgWord d q (encList encNat ((b0 + k * q) :: bs)) = false := by
    simp only [validMsgWord, Decoder.decode_enc, List.all_cons, Bool.and_eq_false_iff]
    right
    left
    exact decide_eq_false (by omega)
  simp only [ckksPhaseWord_eq_none_iff, ckksDecodePhaseWord_eq_none_iff, validPKWord_nil,
    htrail, hunred, hnil, htrue, hmsgUnred, or_true, true_or, Option.some.injEq,
    exists_eq_left', and_self]

/-- Positive canonical round-trip and negative non-canonical rejections for `ckksPhaseWord` and
`ckksDecodePhaseWord` at `d = 2, q = 307, Δ = 100`. -/
example (ct : Ciphertext 2 307) :
    let hd : (2 : ℕ) ≠ 0 := by decide
    let sk := encList encNat [1, 2]
    (ckksPhaseWord 2 307 sk (encodeCiphertext ct)).isSome = true ∧
    ckksDecodePhaseWord hd 307 100 (ckksPhaseWord 2 307 sk (encodeCiphertext ct)) =
      some (CKKS.decrypt hd 100 (decodePolyResidues 2 307 [1, 2]) ct) ∧
    ckksDecodePhaseWord hd 307 100 (some (encList encNat [0, 0, 0])) = none := by
  intro hd sk
  have hsk : validMsgWord 2 307 sk = true :=
    validMsgWord_encList (d := 2) (q := 307) rfl (by decide)
  have hbadLen : validMsgWord 2 307 (encList encNat [0, 0, 0]) = false := by
    simp only [validMsgWord, Decoder.decode_enc, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left
    right
    decide
  refine ⟨?_, ckksDecodePhaseWord_ckksPhaseWord hd 100 [1, 2] hsk ct, ?_⟩
  · rw [ckksPhaseWord_eq [1, 2] hsk ct]
    rfl
  · exact (ckksDecodePhaseWord_eq_none_iff hd 307 100 _).mpr (.inr ⟨_, rfl, hbadLen⟩)

end PublicKeyCanonicalCKKSWordTests

section NativeLeveledWitnesses

private def leveledWitRlk (k : ℕ) : List (List ℕ × List ℕ) :=
  List.ofFn fun j : Fin (2 * k + 3) =>
    ([(2 * k + 3 * j.val + 5) % 2 ^ (5 + 4 * k), (3 * k + 5 * j.val + 7) % 2 ^ (5 + 4 * k)],
     [(5 * k + 7 * j.val + 11) % 2 ^ (5 + 4 * k), (7 * k + 11 * j.val + 13) % 2 ^ (5 + 4 * k)])

private def leveledWitKeys (top : ℕ) : CKKSLeveledKeysResidues where
  qs := List.ofFn fun k : Fin (top + 1) => 2 ^ (5 + 4 * k.val)
  deltas := List.replicate (top + 1) 16
  b := 2
  ksLens := List.ofFn fun k : Fin (top + 1) => 2 * k.val + 3
  rlks := List.ofFn fun k : Fin (top + 1) => leveledWitRlk k.val

private def witSignStep : List (List ℤ) := [[0, -4], [0, 20]]
private def witCompLeaf : List (List ℤ) := [[0, -2], [8, 10]]
private def witCtA : List ℕ × List ℕ := ([12, 5], [27, 3])
private def witCtB : List ℕ × List ℕ := ([7, 9], [20, 14])
private def witKeyS : List ℤ := [-1, 1]
private def witMaskA : List ℕ := [17, 29]
private def witMaskB : List ℕ := [11, 23]
private def witMsgA : List ℤ := [48, -12]
private def witMsgB : List ℤ := [16, 4]
private def witErrA : List ℤ := [1, -1]
private def witErrB : List ℤ := [-1, 2]

private def leveledWitCtR (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) : List ℕ × List ℕ :=
  let q := 2 ^ (5 + 4 * lvl)
  ckksEncryptResidues 2 q (witKeyS.map fun c => (c % (q : ℤ)).toNat) aL mL eL

private def leveledWitSKey : Negacyclic ℤ (2 ^ 1) :=
  Negacyclic.ofCoeffs fun i => witKeyS.getD i.val 0

private theorem witStepEq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ : ℕ) :
    signStepLeafTables P 1 ℓ = [witSignStep] := by
  simp only [signStepLeafTables, chebBSGSLeafCoeffs, hΔ,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebQuot,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebRem, witSignStep,
    signStepCoeffs, List.ofFn_succ, List.ofFn_zero]
  norm_num

private theorem witCompEq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ : ℕ) :
    chebBSGSLeafCoeffs P 1 1 ℓ compStepCoeffs = witCompLeaf := by
  simp only [chebBSGSLeafCoeffs, hΔ, Cslib.ForMathlib.Polynomial.Chebyshev.chebQuot,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebRem, witCompLeaf, compStepCoeffs,
    List.ofFn_succ, List.ofFn_zero]
  norm_num

private theorem leveledWitKeysEq_of (top : ℕ) (P : LeveledParams 1)
    (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (hΔ : ∀ j, P.Δ j = 16) (hb : P.b = 2) (hks : ∀ j, P.ksLen j = 2 * j + 3)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k))
    (hrlk : ∀ k, kskResidues (rlk k) = leveledWitRlk k) :
    leveledKeysResidues P rlk top = leveledWitKeys top := by
  simp only [leveledKeysResidues, leveledWitKeys, hQ, hΔ, hb, hks, hrlk,
    show round (16 : ℝ) = 16 by norm_num, List.ofFn_const]

private theorem leveledWitPolyRes_eq (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (aL : List ℕ) (ha : aL.length = 2) (hbound : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :
    polyResidues (decodePolyResidues (2 ^ 1) (P.q lvl) aL).coeffs = aL :=
  polyResidues_decodePolyResidues_eq_self (d := 2 ^ 1) (q := P.q lvl) ha
    fun r hr => Nat.mod_eq_of_lt (hQ lvl ▸ hbound r hr)

private theorem leveledWitMkCtR_eq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ)
    (hm : mL.length = 2) (he : eL.length = 2) (ha : aL.length = 2)
    (hbound : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :
    ctResidues (encrypt (castPoly (q := P.q lvl) leveledWitSKey)
      (decodePolyResidues (2 ^ 1) (P.q lvl) aL)
      (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
      (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)) = leveledWitCtR lvl mL eL aL := by
  have : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
  dsimp only [leveledWitCtR]
  rw [← ckksEncryptResidues_eq (fun _ => (P.q_pos lvl).ne'),
    ← intResidues_castPoly (fun _ => P.q_pos lvl),
    leveledWitPolyRes_eq P hQ lvl aL ha hbound]
  simp only [leveledWitSKey, Negacyclic.coeffs_ofCoeffs, hQ,
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) (0 : ℤ) hm,
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) (0 : ℤ) he,
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) (0 : ℤ) (show witKeyS.length = 2 ^ 1 by rfl)]
  rfl

private theorem leveledWit_params_exists :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      (∀ j, P.q j = 2 ^ (5 + 4 * j)) ∧ (∀ j, P.Δ j = 16) ∧ P.b = 2 ∧
      (∀ j, P.ksLen j = 2 * j + 3) ∧ (∀ k, kskResidues (rlk k) = leveledWitRlk k) := by
  let P : LeveledParams 1 :=
    ⟨fun ℓ => 2 ^ (5 + 4 * ℓ), fun _ => Nat.pow_pos (by decide),
     fun _ => 16, fun _ => by norm_num,
     fun ℓ => by
       have : (2 : ℝ) ^ (5 + 4 * (ℓ + 1)) = (2 : ℝ) ^ (5 + 4 * ℓ) * 16 := by
         rw [show 5 + 4 * (ℓ + 1) = (5 + 4 * ℓ) + 4 by omega, pow_add]
         norm_num
       have hpos : (2 : ℝ) ^ (5 + 4 * ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
       rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, this]
       field_simp,
     2, fun ℓ => 2 * ℓ + 3, fun _ => Nat.pow_le_pow_right (by decide) (by omega), 1, 1, 1⟩
  let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) :=
    ⟨fun j => ⟨Negacyclic.ofCoeffs fun i =>
        (((leveledWitRlk k).getD j.val ([], [])).1.getD i.val 0),
      Negacyclic.ofCoeffs fun i =>
        (((leveledWitRlk k).getD j.val ([], [])).2.getD i.val 0)⟩⟩
  refine ⟨P, rlk, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun k => ?_⟩
  simp only [kskResidues, ctResidues, polyResidues, rlk, leveledWitRlk, P, List.ofFn_succ,
    List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
    ZMod.val_natCast]
  have hmod (n : ℕ) : n % 2 ^ (5 + 4 * k) % 2 ^ (5 + 4 * k) = n % 2 ^ (5 + 4 * k) :=
    Nat.mod_mod _ _
  simp [hmod]

-- Active evaluations on `leveledWitCtR` matching `leveledWit_params_exists` (`top = 7`,
-- `q ℓ = 2 ^ (5 + 4 * ℓ), Δ ℓ = 16, b = 2, ksLen ℓ = 2 * ℓ + 3`) for `k = 0, 1`.
private example :
    let K := leveledWitKeys 7
    leveledWitCtR 0 witMsgA witErrA witMaskA = ([17, 29], [3, 7]) ∧
    leveledWitCtR 3 witMsgA witErrA witMaskA = ([17, 29], [3, 131047]) ∧
    leveledWitCtR 3 witMsgB witErrB witMaskB = ([11, 23], [131053, 131066]) ∧
    leveledWitCtR 4 witMsgA witErrA witMaskA = ([17, 29], [3, 2097127]) ∧
    leveledWitCtR 6 witMsgA witErrA witMaskA = ([17, 29], [3, 536870887]) ∧
    leveledWitCtR 6 witMsgB witErrB witMaskB = ([11, 23], [536870893, 536870906]) ∧
    leveledWitCtR 7 witMsgA witErrA witMaskA = ([17, 29], [3, 8589934567]) ∧
    ckksIterSignResidues 2 0 K [] (leveledWitCtR 0 witMsgA witErrA witMaskA) =
      ([17, 29], [3, 7]) ∧
    ckksIterSignResidues 2 0 K [witSignStep] (leveledWitCtR 3 witMsgA witErrA witMaskA) =
      ([5, 29], [8, 29]) ∧
    ckksCompareResidues 2 0 K [] witCompLeaf (leveledWitCtR 3 witMsgA witErrA witMaskA)
      (leveledWitCtR 3 witMsgB witErrB witMaskB) = ([19, 31], [4, 3]) ∧
    ckksCompareResidues 2 0 K [witSignStep] witCompLeaf
      (leveledWitCtR 6 witMsgA witErrA witMaskA) (leveledWitCtR 6 witMsgB witErrB witMaskB) =
      ([19, 24], [23, 28]) ∧
    ckksReluResidues 2 0 K [] witCompLeaf (leveledWitCtR 4 witMsgA witErrA witMaskA) =
      ([30, 14], [15, 19]) ∧
    ckksReluResidues 2 0 K [witSignStep] witCompLeaf (leveledWitCtR 7 witMsgA witErrA witMaskA) =
      ([13, 27], [23, 26]) ∧
    ckksIterSignDecryptResidues 2 0 K [] witKeyS witMaskA witMsgA witErrA = [-15, -13] ∧
    ckksIterSignDecryptResidues 2 0 K [witSignStep] witKeyS witMaskA witMsgA witErrA = [10, -11] ∧
    ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
      witErrA witMsgB witErrB = [-10, 15] ∧
    ckksCompareDecryptResidues 2 0 K [witSignStep] witCompLeaf witKeyS witMaskA witMaskB
      witMsgA witErrA witMsgB witErrB = [2, 1] ∧
    ckksReluDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMsgA witErrA = [-5, 3] ∧
    ckksReluDecryptResidues 2 0 K [witSignStep] witCompLeaf witKeyS witMaskA witMsgA
      witErrA = [-1, 8] := by
  decide +kernel

-- Boundary witnesses: `d = 0`, raw-input `q ℓ = 1` collapse (`qs` overwritten to `1` while
-- `top = 7 ≥ 0`), genuine `top = 0 < ℓ = 1` collapse with `P.q ℓ = 1`, and `k = 0` identity
-- decrypt failure when `top < ℓ`.
private example :
    let K := leveledWitKeys 7
    let q1Keys : CKKSLeveledKeysResidues := { K with qs := List.replicate 8 1 }
    ckksIterSignResidues 0 0 K [witSignStep] ([], []) = ([], []) ∧
    ckksIterSignResidues 2 0 q1Keys [witSignStep] witCtA = ([0, 0], [0, 0]) ∧
    ckksCompareResidues 2 0 q1Keys [witSignStep] witCompLeaf witCtA witCtB = ([0, 0], [0, 0]) ∧
    ckksReluResidues 2 0 q1Keys [witSignStep] witCompLeaf witCtA = ([0, 0], [0, 0]) ∧
    ckksIterSignDecryptResidues 2 0 q1Keys [witSignStep] witKeyS witMaskA witMsgA witErrA =
      [0, 0] ∧
    ckksCompareDecryptResidues 2 0 q1Keys [witSignStep] witCompLeaf witKeyS witMaskA witMaskB
      witMsgA witErrA witMsgB witErrB = [0, 0] ∧
    ckksReluDecryptResidues 2 0 q1Keys [witSignStep] witCompLeaf witKeyS witMaskA witMsgA witErrA =
      [0, 0] := by
  decide +kernel

private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let ct0 : Ciphertext (2 ^ 1) (P.q 4) := 0
    let ctR : Ciphertext (2 ^ 1) (P.q 5) := 0
    let s0 : Negacyclic ℤ (2 ^ 1) := 0
    let m5 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => [5, 0].getD i.val 0
    ckksIterSignResidues 2 1 (leveledKeysResidues P rlk1 0) (signStepLeafTables P 1 1)
        (ctResidues ct0) = ctResidues (ckksIterSign P rlk1 1 1 ct0) ∧
    ckksCompareResidues 2 1 (leveledKeysResidues P rlk1 0) (signStepLeafTables P 0 4)
        (chebBSGSLeafCoeffs P 1 1 1 compStepCoeffs) (ctResidues ct0) (ctResidues ct0) =
      ctResidues (ckksCompare P rlk1 0 1 ct0 ct0) ∧
    ckksReluResidues 2 1 (leveledKeysResidues P rlk1 0) (signStepLeafTables P 0 5)
        (chebBSGSLeafCoeffs P 1 1 2 compStepCoeffs) (ctResidues ctR) =
      ctResidues (ckksRelu P rlk1 0 1 ctR) ∧
    ckksIterSignDecryptResidues 2 1 (leveledKeysResidues P rlk1 0) (signStepLeafTables P 0 1)
        (List.ofFn s0.coeffs) (polyResidues (0 : Negacyclic (ZMod (P.q 1)) (2 ^ 1)).coeffs)
        (List.ofFn m5.coeffs) (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs) ≠
      List.ofFn (centerLiftPoly ((ckksIterSign P rlk1 0 1
        (encrypt (castPoly s0) 0 m5 0)).phase (castPoly (q := P.q 1) s0))).coeffs := by
  intro P rlk1 ct0 ctR s0 m5
  refine ⟨ckksIterSignResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) ct0,
    ckksCompareResidues_eq (top := 0) P rlk1 (fun h => absurd rfl h) ct0 ct0,
    ckksReluResidues_eq (top := 0) P rlk1 (fun h => absurd rfl h) ctR, ?_⟩
  have hph0 : ((ckksIterSign P rlk1 0 1 (encrypt (castPoly s0) 0 m5 0)).phase
      (castPoly (q := P.q 1) s0)) = 0 := by
    ext i
    exact Subsingleton.elim (α := ZMod 1) _ 0
  rw [hph0]
  simp only [ckksIterSignDecryptResidues, signStepLeafTables, List.length_nil, mul_zero, add_zero,
    leveledKeysResidues, P, List.ofFn_succ, List.ofFn_zero, List.getD_cons_succ, List.getD_nil,
    centerLiftPoly, Negacyclic.coeffs_ofCoeffs, ckksIterSignResidues, List.foldl_nil,
    ckksEncryptResidues, ckksDecryptIntResidues, polyResidues, subResidues, padResidues,
    negacyclicMulResidues, s0, m5]
  decide +kernel

-- Isolated `≠` separations for `stepLeaves`, `compLeaves`, `rlks`, and canonical `top - 1`
-- bundles (`leveledWitKeys 2/5/6`) on both non-decrypt and decrypt pipelines.
private example :
    let K := leveledWitKeys 7
    let ctS := leveledWitCtR 3 witMsgA witErrA witMaskA
    let ctCA := leveledWitCtR 6 witMsgA witErrA witMaskA
    let ctCB := leveledWitCtR 6 witMsgB witErrB witMaskB
    let ctR := leveledWitCtR 7 witMsgA witErrA witMaskA
    ckksIterSignResidues 2 0 K [[[0, -4], [0, 21]]] ctS ≠
      ckksIterSignResidues 2 0 K [witSignStep] ctS ∧
    ckksCompareResidues 2 0 K [witSignStep] [[0, -2], [8, 11]] ctCA ctCB ≠
      ckksCompareResidues 2 0 K [witSignStep] witCompLeaf ctCA ctCB ∧
    ckksIterSignResidues 2 0 { K with rlks := K.rlks.set 1 [([1, 2], [3, 4])] } [witSignStep] ctS ≠
      ckksIterSignResidues 2 0 K [witSignStep] ctS ∧
    ckksIterSignResidues 2 0 (leveledWitKeys 2) [witSignStep] ctS ≠
      ckksIterSignResidues 2 0 K [witSignStep] ctS ∧
    ckksCompareResidues 2 0 (leveledWitKeys 5) [witSignStep] witCompLeaf ctCA ctCB ≠
      ckksCompareResidues 2 0 K [witSignStep] witCompLeaf ctCA ctCB ∧
    ckksReluResidues 2 0 (leveledWitKeys 6) [witSignStep] witCompLeaf ctR ≠
      ckksReluResidues 2 0 K [witSignStep] witCompLeaf ctR ∧
    ckksIterSignDecryptResidues 2 0 (leveledWitKeys 2) [witSignStep]
        witKeyS witMaskA witMsgA witErrA ≠
      ckksIterSignDecryptResidues 2 0 K [witSignStep] witKeyS witMaskA witMsgA witErrA ∧
    ckksCompareDecryptResidues 2 0 (leveledWitKeys 5) [witSignStep]
        witCompLeaf witKeyS witMaskA witMaskB witMsgA witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 K [witSignStep] witCompLeaf witKeyS witMaskA witMaskB
        witMsgA witErrA witMsgB witErrB ∧
    ckksReluDecryptResidues 2 0 (leveledWitKeys 6) [witSignStep]
        witCompLeaf witKeyS witMaskA witMsgA witErrA ≠
      ckksReluDecryptResidues 2 0 K [witSignStep] witCompLeaf witKeyS witMaskA witMsgA
        witErrA := by
  decide +kernel

-- Isolated `≠` separations for `s_key`, `a_a`, `a_b`, `msg_a`, `msg_b`, `e_a`, and `e_b`.
private example :
    let K := leveledWitKeys 7
    ckksCompareDecryptResidues 2 0 K [] witCompLeaf [1, 1] witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS [18, 29] witMaskB witMsgA
        witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA [12, 23] witMsgA
        witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB [49, -12]
        witErrA witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA [17, 4] witErrB ≠
      ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        [2, -1] witMsgB witErrB ≠
      ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB ∧
    ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB [0, 2] ≠
      ckksCompareDecryptResidues 2 0 K [] witCompLeaf witKeyS witMaskA witMaskB witMsgA
        witErrA witMsgB witErrB := by
  decide +kernel

-- Genuine `LeveledParams 1` link witnesses tying `*_eq` at `k = 0` and `k = 1` to concrete outputs.
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (ℓ : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q ℓ) leveledWitSKey) (decodePolyResidues (2 ^ 1) (P.q ℓ) aL)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      ctResidues (ckksIterSign P rlk 0 0 (mkCt 0 witMsgA witErrA witMaskA)) = ([17, 29], [3, 7]) ∧
      ctResidues (ckksIterSign P rlk 1 0 (mkCt 3 witMsgA witErrA witMaskA)) = ([5, 29], [8, 29]) ∧
      ctResidues (ckksCompare P rlk 0 0 (mkCt 3 witMsgA witErrA witMaskA)
          (mkCt 3 witMsgB witErrB witMaskB)) = ([19, 31], [4, 3]) ∧
      ctResidues (ckksCompare P rlk 1 0 (mkCt 6 witMsgA witErrA witMaskA)
          (mkCt 6 witMsgB witErrB witMaskB)) = ([19, 24], [23, 28]) ∧
      ctResidues (ckksRelu P rlk 0 0 (mkCt 4 witMsgA witErrA witMaskA)) = ([30, 14], [15, 19]) ∧
      ctResidues (ckksRelu P rlk 1 0 (mkCt 7 witMsgA witErrA witMaskA)) = ([13, 27], [23, 26]) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 7 P hQ hΔ hb hks rlk hrlk
  have hm := fun lvl mL eL aL hm he ha hb' => leveledWitMkCtR_eq_of P hQ lvl mL eL aL hm he ha hb'
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksIterSignResidues_eq (top := 7) P rlk (fun h => absurd rfl h),
      hk, show signStepLeafTables P 0 0 = [] from rfl, hm 0 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksIterSignResidues_eq (top := 7) P rlk (fun _ _ => by omega),
      hk, witStepEq_of P hΔ 0, hm 3 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksCompareResidues_eq (top := 7) P rlk (fun _ => by omega),
      hk, show signStepLeafTables P 0 (0 + 3) = [] from rfl, witCompEq_of P hΔ 0,
      hm 3 _ _ _ rfl rfl rfl (by decide), hm 3 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksCompareResidues_eq (top := 7) P rlk (fun _ => by omega),
      hk, witStepEq_of P hΔ 3, witCompEq_of P hΔ 0, hm 6 _ _ _ rfl rfl rfl (by decide),
      hm 6 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksReluResidues_eq (top := 7) P rlk (fun _ => by omega),
      hk, show signStepLeafTables P 0 (0 + 1 + 3) = [] from rfl, witCompEq_of P hΔ 1,
      hm 4 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksReluResidues_eq (top := 7) P rlk (fun _ => by omega),
      hk, witStepEq_of P hΔ 4, witCompEq_of P hΔ 1, hm 7 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (ℓ : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q ℓ) leveledWitSKey) (decodePolyResidues (2 ^ 1) (P.q ℓ) aL)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) leveledWitSKey) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) leveledWitSKey))).coeffs
      let cS (k : ℕ) := ckksIterSign P rlk k 0 (mkCt (0 + 3 * k) witMsgA witErrA witMaskA)
      (pC (cS 0) = [-15, -13] ∧ dec [-15, -13] = dC (cS 0)) ∧
      (pC (cS 1) = [10, -11] ∧ dec [10, -11] = dC (cS 1)) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 7 P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn leveledWitSKey.coeffs = witKeyS :=
    List.ofFn_getD_eq_of_length (0 : ℤ) (show witKeyS.length = 2 by rfl)
  have hz (l : List ℤ) (hl : l.length = 2 ^ 1) :
      List.ofFn (fun i : Fin (2 ^ 1) => l.getD i.val 0) = l :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) (0 : ℤ) hl
  have hp := fun lvl aL ha hb' => leveledWitPolyRes_eq P hQ lvl aL ha hb'
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) := decodePolyResidues (2 ^ 1) (P.q lvl) l
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksIterSignDecryptResidues_eq (k := 0) (top := 7) P rlk (fun _ => by omega)
      leveledWitSKey (aN 0 witMaskA) (mZ witMsgA) (mZ witErrA)
    have h := decode_ckksIterSignDecryptResidues_eq_decrypt (k := 0) (top := 7) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 0 witMaskA) (mZ witMsgA) (mZ witErrA)
    rw [hk, show signStepLeafTables P 0 0 = [] from rfl, hs, hp 0 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl] at e h
    have r : ckksIterSignDecryptResidues 2 0 (leveledWitKeys 7) [] witKeyS witMaskA witMsgA
        witErrA = [-15, -13] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksIterSignDecryptResidues_eq (k := 1) (top := 7) P rlk (fun _ => by omega)
      leveledWitSKey (aN 3 witMaskA) (mZ witMsgA) (mZ witErrA)
    have h := decode_ckksIterSignDecryptResidues_eq_decrypt (k := 1) (top := 7) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 3 witMaskA) (mZ witMsgA) (mZ witErrA)
    rw [hk, witStepEq_of P hΔ 0, hs, hp 3 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl] at e h
    have r : ckksIterSignDecryptResidues 2 0 (leveledWitKeys 7) [witSignStep] witKeyS witMaskA
        witMsgA witErrA = [10, -11] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (ℓ : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q ℓ) leveledWitSKey) (decodePolyResidues (2 ^ 1) (P.q ℓ) aL)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) leveledWitSKey) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) leveledWitSKey))).coeffs
      let cC (k : ℕ) := ckksCompare P rlk k 0 (mkCt (0 + 3 * (k + 1)) witMsgA witErrA witMaskA)
        (mkCt (0 + 3 * (k + 1)) witMsgB witErrB witMaskB)
      (pC (cC 0) = [-10, 15] ∧ dec [-10, 15] = dC (cC 0)) ∧
      (pC (cC 1) = [2, 1] ∧ dec [2, 1] = dC (cC 1)) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 7 P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn leveledWitSKey.coeffs = witKeyS :=
    List.ofFn_getD_eq_of_length (0 : ℤ) (show witKeyS.length = 2 by rfl)
  have hz (l : List ℤ) (hl : l.length = 2 ^ 1) :
      List.ofFn (fun i : Fin (2 ^ 1) => l.getD i.val 0) = l :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) (0 : ℤ) hl
  have hp := fun lvl aL ha hb' => leveledWitPolyRes_eq P hQ lvl aL ha hb'
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) := decodePolyResidues (2 ^ 1) (P.q lvl) l
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksCompareDecryptResidues_eq (k := 0) (top := 7) P rlk (fun _ => by omega)
      leveledWitSKey (aN 3 witMaskA) (aN 3 witMaskB)
      (mZ witMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    have h := decode_ckksCompareDecryptResidues_eq_decrypt (k := 0) (top := 7) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 3 witMaskA) (aN 3 witMaskB)
      (mZ witMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    rw [hk, show signStepLeafTables P 0 (0 + 3) = [] from rfl, witCompEq_of P hΔ 0, hs,
      hp 3 _ rfl (by decide), hp 3 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl, hz witMsgB rfl, hz witErrB rfl] at e h
    have r : ckksCompareDecryptResidues 2 0 (leveledWitKeys 7) [] witCompLeaf witKeyS witMaskA
        witMaskB witMsgA witErrA witMsgB witErrB = [-10, 15] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksCompareDecryptResidues_eq (k := 1) (top := 7) P rlk (fun _ => by omega)
      leveledWitSKey (aN 6 witMaskA) (aN 6 witMaskB)
      (mZ witMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    have h := decode_ckksCompareDecryptResidues_eq_decrypt (k := 1) (top := 7) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 6 witMaskA) (aN 6 witMaskB)
      (mZ witMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    rw [hk, witStepEq_of P hΔ 3, witCompEq_of P hΔ 0, hs, hp 6 _ rfl (by decide),
      hp 6 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl, hz witMsgB rfl, hz witErrB rfl] at e h
    have r : ckksCompareDecryptResidues 2 0 (leveledWitKeys 7) [witSignStep] witCompLeaf witKeyS
        witMaskA witMaskB witMsgA witErrA witMsgB witErrB = [2, 1] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (ℓ : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q ℓ) leveledWitSKey) (decodePolyResidues (2 ^ 1) (P.q ℓ) aL)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) leveledWitSKey) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) leveledWitSKey))).coeffs
      let cR (k : ℕ) := ckksRelu P rlk k 0 (mkCt (0 + 1 + 3 * (k + 1)) witMsgA witErrA witMaskA)
      (pC (cR 0) = [-5, 3] ∧ dec [-5, 3] = dC (cR 0)) ∧
      (pC (cR 1) = [-1, 8] ∧ dec [-1, 8] = dC (cR 1)) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 7 P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn leveledWitSKey.coeffs = witKeyS :=
    List.ofFn_getD_eq_of_length (0 : ℤ) (show witKeyS.length = 2 by rfl)
  have hz (l : List ℤ) (hl : l.length = 2 ^ 1) :
      List.ofFn (fun i : Fin (2 ^ 1) => l.getD i.val 0) = l :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) (0 : ℤ) hl
  have hp := fun lvl aL ha hb' => leveledWitPolyRes_eq P hQ lvl aL ha hb'
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) := decodePolyResidues (2 ^ 1) (P.q lvl) l
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksReluDecryptResidues_eq (k := 0) (top := 7) P rlk (fun _ => by omega)
      leveledWitSKey (aN 4 witMaskA) (mZ witMsgA) (mZ witErrA)
    have h := decode_ckksReluDecryptResidues_eq_decrypt (k := 0) (top := 7) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 4 witMaskA) (mZ witMsgA) (mZ witErrA)
    rw [hk, show signStepLeafTables P 0 (0 + 1 + 3) = [] from rfl, witCompEq_of P hΔ 1, hs,
      hp 4 _ rfl (by decide), hz witMsgA rfl, hz witErrA rfl] at e h
    have r : ckksReluDecryptResidues 2 0 (leveledWitKeys 7) [] witCompLeaf witKeyS witMaskA witMsgA
        witErrA = [-5, 3] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksReluDecryptResidues_eq (k := 1) (top := 7) P rlk (fun _ => by omega)
      leveledWitSKey (aN 7 witMaskA) (mZ witMsgA) (mZ witErrA)
    have h := decode_ckksReluDecryptResidues_eq_decrypt (k := 1) (top := 7) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 7 witMaskA) (mZ witMsgA) (mZ witErrA)
    rw [hk, witStepEq_of P hΔ 4, witCompEq_of P hΔ 1, hs, hp 7 _ rfl (by decide),
      hz witMsgA rfl, hz witErrA rfl] at e h
    have r : ckksReluDecryptResidues 2 0 (leveledWitKeys 7) [witSignStep] witCompLeaf witKeyS
        witMaskA witMsgA witErrA = [-1, 8] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

private def eisW : WilkesStepConsts := ⟨-8, 4, 12⟩
private def eisMsgA : List ℤ := [20, 12]

-- Active evaluations for `r = 0, 2` across all six exp/inv/div/sqrt/invSqrt evaluators.
private example :
    let K := leveledWitKeys 5
    ckksRepeatSquareResidues 2 0 0 K (leveledWitCtR 0 eisMsgA witErrA witMaskA) =
      ([17, 29], [7, 31]) ∧
    ckksRepeatSquareResidues 2 2 0 K (leveledWitCtR 2 eisMsgA witErrA witMaskA) =
      ([10, 2], [25, 9]) ∧
    ckksExpResidues 2 0 0 K 16 (leveledWitCtR 1 eisMsgA witErrA witMaskA) = ([17, 29], [23, 31]) ∧
    ckksExpResidues 2 2 0 K 4 (leveledWitCtR 3 eisMsgA witErrA witMaskA) = ([19, 26], [13, 16]) ∧
    ckksInvResidues 2 0 0 K (leveledWitCtR 0 eisMsgA witErrA witMaskA) = ([0, 0], [16, 0]) ∧
    ckksInvResidues 2 2 0 K (leveledWitCtR 2 eisMsgA witErrA witMaskA) = ([25, 26], [15, 7]) ∧
    ckksDivResidues 2 0 0 K (leveledWitCtR 1 eisMsgA witErrA witMaskA)
      (leveledWitCtR 1 witMsgB witErrB witMaskB) = ([17, 29], [7, 31]) ∧
    ckksDivResidues 2 2 0 K (leveledWitCtR 1 eisMsgA witErrA witMaskA)
      (leveledWitCtR 3 witMsgB witErrB witMaskB) = ([15, 21], [13, 22]) ∧
    ckksSqrtResidues 2 0 K [] (leveledWitCtR 0 eisMsgA witErrA witMaskA) = ([17, 29], [7, 31]) ∧
    ckksSqrtResidues 2 0 K [eisW, eisW] (leveledWitCtR 4 eisMsgA witErrA witMaskA) =
      ([25, 14], [27, 19]) ∧
    ckksInvSqrtResidues 2 0 K [] (leveledWitCtR 0 eisMsgA witErrA witMaskA) = ([0, 0], [16, 0]) ∧
    ckksInvSqrtResidues 2 0 K [eisW, eisW] (leveledWitCtR 4 eisMsgA witErrA witMaskA) =
      ([17, 26], [28, 12]) := by
  decide +kernel

private example :
    let K := leveledWitKeys 5
    ckksExpDecryptResidues 2 0 0 K 16 witKeyS witMaskA eisMsgA witErrA = [5, 11] ∧
    ckksExpDecryptResidues 2 2 0 K 4 witKeyS witMaskA eisMsgA witErrA = [-6, -9] ∧
    ckksInvDecryptResidues 2 0 0 K witKeyS witMaskA eisMsgA witErrA = [16, 0] ∧
    ckksInvDecryptResidues 2 2 0 K witKeyS witMaskA eisMsgA witErrA = [2, 8] ∧
    ckksDivDecryptResidues 2 0 0 K witKeyS witMaskA witMaskB eisMsgA witErrA witMsgB
      witErrB = [-11, 11] ∧
    ckksDivDecryptResidues 2 2 0 K witKeyS witMaskA witMaskB eisMsgA witErrA witMsgB
      witErrB = [-15, -4] ∧
    ckksSqrtDecryptResidues 2 0 K [] witKeyS witMaskA eisMsgA witErrA = [-11, 11] ∧
    ckksSqrtDecryptResidues 2 0 K [eisW, eisW] witKeyS witMaskA eisMsgA witErrA = [2, 8] ∧
    ckksInvSqrtDecryptResidues 2 0 K [] witKeyS witMaskA eisMsgA witErrA = [16, 0] ∧
    ckksInvSqrtDecryptResidues 2 0 K [eisW, eisW] witKeyS witMaskA eisMsgA witErrA =
      [7, -11] := by
  decide +kernel

-- Boundary witnesses: `d = 0`, raw-input `q ℓ = 1` collapse (`qs` overwritten to `1` while
-- `top = 5 ≥ 0`, including `r = 10`), and non-`q1` `r > qs.length` clamping (`qs.length = 6`).
private example :
    let K := leveledWitKeys 5
    let q1 : CKKSLeveledKeysResidues := { K with qs := List.replicate 6 1 }
    let ct := leveledWitCtR 4 eisMsgA witErrA witMaskA
    ckksRepeatSquareResidues 0 2 0 K ([], []) = ([], []) ∧
    ckksExpResidues 0 2 0 K 4 ([], []) = ([], []) ∧
    ckksInvResidues 0 2 0 K ([], []) = ([], []) ∧
    ckksDivResidues 0 2 0 K ([], []) ([], []) = ([], []) ∧
    ckksSqrtResidues 0 0 K [eisW] ([], []) = ([], []) ∧
    ckksInvSqrtResidues 0 0 K [eisW] ([], []) = ([], []) ∧
    ckksRepeatSquareResidues 2 10 0 q1 ct = ([0, 0], [0, 0]) ∧
    ckksExpResidues 2 10 0 q1 4 ct = ([0, 0], [0, 0]) ∧
    ckksInvResidues 2 10 0 q1 ct = ([0, 0], [0, 0]) ∧
    ckksDivResidues 2 10 0 q1 ct ct = ([0, 0], [0, 0]) ∧
    ckksSqrtResidues 2 0 q1 [eisW, eisW] ct = ([0, 0], [0, 0]) ∧
    ckksInvSqrtResidues 2 0 q1 [eisW, eisW] ct = ([0, 0], [0, 0]) := by
  decide +kernel

private example :
    let K := leveledWitKeys 5
    let ct := leveledWitCtR 5 eisMsgA witErrA witMaskA
    ckksRepeatSquareResidues 2 10 0 K ct = ([15, 0], [7, 23]) ∧
    ckksRepeatSquareResidues 2 6 0 K ct = ([15, 0], [7, 23]) ∧
    ckksInvResidues 2 10 0 K ct = ckksInvResidues 2 7 0 K ct ∧
    ckksInvResidues 2 10 0 K ct = ([0, 0], [0, 0]) ∧
    ckksInvResidues 2 5 0 K ct = ([24, 6], [4, 18]) := by
  decide +kernel

-- Linked `top = 0 < ℓ = 1` (`P.q 1 = 1`) collapses across all six evaluators and
-- `ckksSqrtDecryptResidues` failure at `r = 0, P.q 1 = 1, top = 0 < ℓ = 1`.
private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let K := leveledKeysResidues P rlk1 0
    ckksRepeatSquareResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksExpResidues 2 1 1 K 0 (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksInvResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksDivResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1))))
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1 + 1)))) = ([0, 0], [0, 0]) ∧
    ckksSqrtResidues 2 1 K (ckksWilkesConsts P 1 1)
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 2 * 1)))) = ([0, 0], [0, 0]) ∧
    ckksInvSqrtResidues 2 1 K (ckksWilkesConsts P 1 1)
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 2 * 1)))) = ([0, 0], [0, 0]) := by
  intro P rlk1 K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ckksRepeatSquareResidues_eq P rlk1 (fun _ h => absurd rfl h) 0).trans
      (ctResidues_q1 P rfl _)
  · exact (ckksExpResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksInvResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksDivResidues_eq P rlk1 (fun h => absurd rfl h) 0 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksSqrtResidues_eq P rlk1 (fun _ h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksInvSqrtResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)

private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let s0 : Negacyclic ℤ (2 ^ 1) := 0
    let m5 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => [5, 0].getD i.val 0
    ckksSqrtDecryptResidues 2 1 (leveledKeysResidues P rlk1 0) (ckksWilkesConsts P 0 1)
        (List.ofFn s0.coeffs) (polyResidues (0 : Negacyclic (ZMod (P.q 1)) (2 ^ 1)).coeffs)
        (List.ofFn m5.coeffs) (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs) ≠
      List.ofFn (centerLiftPoly ((ckksSqrt P rlk1 0 1
        (encrypt (castPoly s0) 0 m5 0)).phase (castPoly (q := P.q 1) s0))).coeffs := by
  intro P rlk1 s0 m5
  have : Subsingleton (ZMod (P.q 1)) := inferInstance
  have hp : (ckksSqrt P rlk1 0 1 (encrypt (castPoly s0) 0 m5 0)).phase
      (castPoly (q := P.q 1) s0) = 0 := by
    ext i
    exact Subsingleton.elim _ 0
  rw [hp]
  simp only [ckksSqrtDecryptResidues, ckksWilkesConsts, List.length_nil, mul_zero, add_zero,
    leveledKeysResidues, P, List.ofFn_succ, List.ofFn_zero, List.getD_cons_succ, List.getD_nil,
    centerLiftPoly, Negacyclic.coeffs_ofCoeffs, ckksSqrtResidues, ckksEncryptResidues,
    ckksDecryptIntResidues, polyResidues, subResidues, padResidues, negacyclicMulResidues, s0, m5]
  decide +kernel

-- Isolated `≠` separations for `invTwoPow`, all three `WilkesStepConsts` fields, `rlks`,
-- canonical `top - 1` bundles (`leveledWitKeys 1/2/3`), and all `ckksDivDecryptResidues` inputs.
private example :
    let K := leveledWitKeys 5
    let ct2 := leveledWitCtR 2 eisMsgA witErrA witMaskA
    let ct3 := leveledWitCtR 3 eisMsgA witErrA witMaskA
    let ct4 := leveledWitCtR 4 eisMsgA witErrA witMaskA
    let ct1 := leveledWitCtR 1 eisMsgA witErrA witMaskA
    let ct3b := leveledWitCtR 3 witMsgB witErrB witMaskB
    let badRlk := { K with rlks := K.rlks.set 1 [([1, 2], [3, 4])] }
    ckksExpResidues 2 2 0 K 5 ct3 ≠ ckksExpResidues 2 2 0 K 4 ct3 ∧
    ckksSqrtResidues 2 0 K [⟨-7, 4, 12⟩, eisW] ct4 ≠ ckksSqrtResidues 2 0 K [eisW, eisW] ct4 ∧
    ckksSqrtResidues 2 0 K [⟨-8, 5, 12⟩, eisW] ct4 ≠ ckksSqrtResidues 2 0 K [eisW, eisW] ct4 ∧
    ckksSqrtResidues 2 0 K [⟨-8, 4, 13⟩, eisW] ct4 ≠ ckksSqrtResidues 2 0 K [eisW, eisW] ct4 ∧
    ckksRepeatSquareResidues 2 2 0 badRlk ct2 ≠ ckksRepeatSquareResidues 2 2 0 K ct2 ∧
    ckksExpResidues 2 2 0 badRlk 4 ct3 ≠ ckksExpResidues 2 2 0 K 4 ct3 ∧
    ckksInvResidues 2 2 0 badRlk ct2 ≠ ckksInvResidues 2 2 0 K ct2 ∧
    ckksDivResidues 2 2 0 badRlk ct1 ct3b ≠ ckksDivResidues 2 2 0 K ct1 ct3b ∧
    ckksSqrtResidues 2 0 badRlk [eisW, eisW] ct4 ≠ ckksSqrtResidues 2 0 K [eisW, eisW] ct4 ∧
    ckksInvSqrtResidues 2 0 badRlk [eisW, eisW] ct4 ≠
      ckksInvSqrtResidues 2 0 K [eisW, eisW] ct4 := by
  decide +kernel

private example :
    let K := leveledWitKeys 5
    let ct1 := leveledWitCtR 1 eisMsgA witErrA witMaskA
    let ct2 := leveledWitCtR 2 eisMsgA witErrA witMaskA
    let ct3 := leveledWitCtR 3 eisMsgA witErrA witMaskA
    let ct4 := leveledWitCtR 4 eisMsgA witErrA witMaskA
    let ct3b := leveledWitCtR 3 witMsgB witErrB witMaskB
    ckksRepeatSquareResidues 2 2 0 (leveledWitKeys 1) ct2 ≠
      ckksRepeatSquareResidues 2 2 0 K ct2 ∧
    ckksExpResidues 2 2 0 (leveledWitKeys 2) 4 ct3 ≠ ckksExpResidues 2 2 0 K 4 ct3 ∧
    ckksInvResidues 2 2 0 (leveledWitKeys 1) ct2 ≠ ckksInvResidues 2 2 0 K ct2 ∧
    ckksDivResidues 2 2 0 (leveledWitKeys 2) ct1 ct3b ≠ ckksDivResidues 2 2 0 K ct1 ct3b ∧
    ckksSqrtResidues 2 0 (leveledWitKeys 3) [eisW, eisW] ct4 ≠
      ckksSqrtResidues 2 0 K [eisW, eisW] ct4 ∧
    ckksInvSqrtResidues 2 0 (leveledWitKeys 3) [eisW, eisW] ct4 ≠
      ckksInvSqrtResidues 2 0 K [eisW, eisW] ct4 ∧
    ckksExpDecryptResidues 2 2 0 (leveledWitKeys 2) 4 witKeyS witMaskA eisMsgA witErrA ≠
      ckksExpDecryptResidues 2 2 0 K 4 witKeyS witMaskA eisMsgA witErrA ∧
    ckksInvDecryptResidues 2 2 0 (leveledWitKeys 1) witKeyS witMaskA eisMsgA witErrA ≠
      ckksInvDecryptResidues 2 2 0 K witKeyS witMaskA eisMsgA witErrA ∧
    ckksDivDecryptResidues 2 2 0 (leveledWitKeys 2) witKeyS witMaskA witMaskB eisMsgA witErrA
      witMsgB witErrB ≠ ckksDivDecryptResidues 2 2 0 K witKeyS witMaskA witMaskB eisMsgA witErrA
      witMsgB witErrB ∧
    ckksSqrtDecryptResidues 2 0 (leveledWitKeys 3) [eisW, eisW] witKeyS witMaskA eisMsgA witErrA ≠
      ckksSqrtDecryptResidues 2 0 K [eisW, eisW] witKeyS witMaskA eisMsgA witErrA ∧
    ckksInvSqrtDecryptResidues 2 0 (leveledWitKeys 3) [eisW, eisW] witKeyS witMaskA eisMsgA
      witErrA ≠ ckksInvSqrtDecryptResidues 2 0 K [eisW, eisW] witKeyS witMaskA eisMsgA witErrA := by
  decide +kernel

private example :
    let K := leveledWitKeys 5
    let ref := ckksDivDecryptResidues 2 2 0 K witKeyS witMaskA witMaskB eisMsgA witErrA
      witMsgB witErrB
    ckksDivDecryptResidues 2 2 0 K [1, 1] witMaskA witMaskB eisMsgA witErrA witMsgB witErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 K witKeyS [18, 29] witMaskB eisMsgA witErrA witMsgB witErrB ≠
      ref ∧
    ckksDivDecryptResidues 2 2 0 K witKeyS witMaskA [12, 23] eisMsgA witErrA witMsgB witErrB ≠
      ref ∧
    ckksDivDecryptResidues 2 2 0 K witKeyS witMaskA witMaskB [21, 12] witErrA witMsgB witErrB ≠
      ref ∧
    ckksDivDecryptResidues 2 2 0 K witKeyS witMaskA witMaskB eisMsgA [2, -1] witMsgB witErrB ≠
      ref ∧
    ckksDivDecryptResidues 2 2 0 K witKeyS witMaskA witMaskB eisMsgA witErrA [17, 4] witErrB ≠
      ref ∧
    ckksDivDecryptResidues 2 2 0 K witKeyS witMaskA witMaskB eisMsgA witErrA witMsgB [0, 2] ≠
      ref := by
  decide +kernel

private theorem eisWilkesEq (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) :
    ckksWilkesConsts P 2 0 = [eisW, eisW] := by
  simp only [ckksWilkesConsts, eisW, hΔ]
  norm_num

-- Genuine `LeveledParams 1` link witnesses tying `*_eq`, `*DecryptResidues_eq`, and
-- `decode_*DecryptResidues_eq_decrypt` at `r = 2` to the concrete outputs above.
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) leveledWitSKey)
          (decodePolyResidues (2 ^ 1) (P.q lvl) aL)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      ctResidues (ckksRepeatSquare P rlk 2 0 (mkCt 2 eisMsgA witErrA witMaskA)) =
        ([10, 2], [25, 9]) ∧
      ctResidues (ckksExp P rlk 2 0 (mkCt 3 eisMsgA witErrA witMaskA)) = ([19, 26], [13, 16]) ∧
      ctResidues (ckksInv P rlk 2 0 (mkCt 2 eisMsgA witErrA witMaskA)) = ([25, 26], [15, 7]) ∧
      ctResidues (ckksDiv P rlk 2 0 (mkCt 1 eisMsgA witErrA witMaskA)
        (mkCt 3 witMsgB witErrB witMaskB)) = ([15, 21], [13, 22]) ∧
      ctResidues (ckksSqrt P rlk 2 0 (mkCt 4 eisMsgA witErrA witMaskA)) = ([25, 14], [27, 19]) ∧
      ctResidues (ckksInvSqrt P rlk 2 0 (mkCt 4 eisMsgA witErrA witMaskA)) =
        ([17, 26], [28, 12]) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 5 P hQ hΔ hb hks rlk hrlk
  have hinv : round (P.Δ (0 + 2 + 1) * ((1 : ℝ) / 2 ^ 2)) = 4 := by
    rw [hΔ]
    norm_num
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksRepeatSquareResidues_eq (top := 5) P rlk (fun _ _ => by omega), hk,
      leveledWitMkCtR_eq_of P hQ 2 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksExpResidues_eq (top := 5) P rlk (fun _ => by omega), hk, hinv,
      leveledWitMkCtR_eq_of P hQ 3 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksInvResidues_eq (top := 5) P rlk (fun _ => by omega), hk,
      leveledWitMkCtR_eq_of P hQ 2 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksDivResidues_eq (top := 5) P rlk (fun _ => by omega), hk,
      leveledWitMkCtR_eq_of P hQ 1 _ _ _ rfl rfl rfl (by decide),
      leveledWitMkCtR_eq_of P hQ 3 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksSqrtResidues_eq (top := 5) P rlk (fun _ _ => by omega), hk, eisWilkesEq P hΔ,
      leveledWitMkCtR_eq_of P hQ 4 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksInvSqrtResidues_eq (top := 5) P rlk (fun _ => by omega), hk, eisWilkesEq P hΔ,
      leveledWitMkCtR_eq_of P hQ 4 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) leveledWitSKey)
          (decodePolyResidues (2 ^ 1) (P.q lvl) aL)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) leveledWitSKey) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) leveledWitSKey))).coeffs
      let cE := ckksExp P rlk 2 0 (mkCt 3 eisMsgA witErrA witMaskA)
      let cI := ckksInv P rlk 2 0 (mkCt 2 eisMsgA witErrA witMaskA)
      let cD := ckksDiv P rlk 2 0 (mkCt 1 eisMsgA witErrA witMaskA)
        (mkCt 3 witMsgB witErrB witMaskB)
      (pC cE = [-6, -9] ∧ dec [-6, -9] = dC cE) ∧ (pC cI = [2, 8] ∧ dec [2, 8] = dC cI) ∧
      (pC cD = [-15, -4] ∧ dec [-15, -4] = dC cD) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 5 P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn leveledWitSKey.coeffs = witKeyS :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2 ^ 1) := List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 hl
  have hp := leveledWitPolyRes_eq P hQ
  have hinv : round (P.Δ (0 + 2 + 1) * ((1 : ℝ) / 2 ^ 2)) = 4 := by
    rw [hΔ]
    norm_num
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) := decodePolyResidues (2 ^ 1) (P.q lvl) l
  refine ⟨P, rlk, ?_, ?_, ?_⟩
  · have e := ckksExpDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      leveledWitSKey (aN 3 witMaskA) (mZ eisMsgA) (mZ witErrA)
    have h := decode_ckksExpDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 3 witMaskA) (mZ eisMsgA) (mZ witErrA)
    rw [hk, hinv, hs, hp 3 _ rfl (by decide), hz eisMsgA rfl, hz witErrA rfl] at e h
    have r : ckksExpDecryptResidues 2 2 0 (leveledWitKeys 5) 4 witKeyS witMaskA eisMsgA witErrA =
        [-6, -9] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksInvDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      leveledWitSKey (aN 2 witMaskA) (mZ eisMsgA) (mZ witErrA)
    have h := decode_ckksInvDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 2 witMaskA) (mZ eisMsgA) (mZ witErrA)
    rw [hk, hs, hp 2 _ rfl (by decide), hz eisMsgA rfl, hz witErrA rfl] at e h
    have r : ckksInvDecryptResidues 2 2 0 (leveledWitKeys 5) witKeyS witMaskA eisMsgA witErrA =
        [2, 8] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksDivDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      leveledWitSKey (aN 1 witMaskA) (aN 3 witMaskB)
      (mZ eisMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    have h := decode_ckksDivDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 1 witMaskA) (aN 3 witMaskB)
      (mZ eisMsgA) (mZ witErrA) (mZ witMsgB) (mZ witErrB)
    rw [hk, hs, hp 1 _ rfl (by decide), hp 3 _ rfl (by decide), hz eisMsgA rfl, hz witErrA rfl,
      hz witMsgB rfl, hz witErrB rfl] at e h
    have r : ckksDivDecryptResidues 2 2 0 (leveledWitKeys 5) witKeyS witMaskA witMaskB eisMsgA
        witErrA witMsgB witErrB = [-15, -4] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) leveledWitSKey)
          (decodePolyResidues (2 ^ 1) (P.q lvl) aL)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) leveledWitSKey) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) leveledWitSKey))).coeffs
      let cS := ckksSqrt P rlk 2 0 (mkCt 4 eisMsgA witErrA witMaskA)
      let cIS := ckksInvSqrt P rlk 2 0 (mkCt 4 eisMsgA witErrA witMaskA)
      (pC cS = [2, 8] ∧ dec [2, 8] = dC cS) ∧ (pC cIS = [7, -11] ∧ dec [7, -11] = dC cIS) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 5 P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn leveledWitSKey.coeffs = witKeyS :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2 ^ 1) := List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 hl
  have hp := leveledWitPolyRes_eq P hQ
  have hws := eisWilkesEq P hΔ
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) := decodePolyResidues (2 ^ 1) (P.q lvl) l
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksSqrtDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      leveledWitSKey (aN 4 witMaskA) (mZ eisMsgA) (mZ witErrA)
    have h := decode_ckksSqrtDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 4 witMaskA) (mZ eisMsgA) (mZ witErrA)
    rw [hk, hws, hs, hp 4 _ rfl (by decide), hz eisMsgA rfl, hz witErrA rfl] at e h
    have r : ckksSqrtDecryptResidues 2 0 (leveledWitKeys 5) [eisW, eisW] witKeyS witMaskA eisMsgA
        witErrA = [2, 8] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksInvSqrtDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      leveledWitSKey (aN 4 witMaskA) (mZ eisMsgA) (mZ witErrA)
    have h := decode_ckksInvSqrtDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) leveledWitSKey (aN 4 witMaskA) (mZ eisMsgA) (mZ witErrA)
    rw [hk, hws, hs, hp 4 _ rfl (by decide), hz eisMsgA rfl, hz witErrA rfl] at e h
    have r : ckksInvSqrtDecryptResidues 2 0 (leveledWitKeys 5) [eisW, eisW] witKeyS witMaskA
        eisMsgA witErrA = [7, -11] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

end NativeLeveledWitnesses

section NativeMaxSortWitnesses

open Cslib.Crypto.RLWE.CKKS

private def msQ1Keys : CKKSLeveledKeysResidues :=
  ⟨1 :: List.ofFn fun k : Fin 12 => 2 ^ (5 + 4 * (k.val + 1)), List.replicate 13 16, 2,
   List.ofFn fun k : Fin 13 => 2 * k.val + 3,
   [] :: List.ofFn fun k : Fin 12 => leveledWitRlk (k.val + 1)⟩
private def msIn0 : CKKSPlainInput := ⟨witMaskA, witMsgA, witErrA⟩
private def msIn1 : CKKSPlainInput := ⟨witMaskB, witMsgB, witErrB⟩
private def msIn2 : CKKSPlainInput := ⟨[7, 13], [-20, 32], [2, 0]⟩
private def msIn3 : CKKSPlainInput := ⟨[5, 19], [8, -24], [0, -2]⟩
private def msWitR0 (r : ℕ) : List CKKSReluRoundLeaves := List.replicate r ⟨[], witCompLeaf⟩
private def msWitR1 (r : ℕ) : List CKKSReluRoundLeaves :=
  List.replicate r ⟨[witSignStep], witCompLeaf⟩
private def msCtR (lvl : ℕ) (inp : CKKSPlainInput) : List ℕ × List ℕ :=
  leveledWitCtR lvl inp.msg inp.e inp.a
private def msL2 (lvl : ℕ) := [msCtR lvl msIn0, msCtR lvl msIn1]
private def msL4 (lvl : ℕ) := [msCtR lvl msIn0, msCtR lvl msIn1, msCtR lvl msIn2, msCtR lvl msIn3]
private def msI4 := [msIn0, msIn1, msIn2, msIn3]
private def msZ2 : List (List ℕ × List ℕ) := [([], []), ([], [])]
private def msMkA {P : LeveledParams 1} (lvl : ℕ) (inp : CKKSPlainInput) :=
  decodePolyResidues (2 ^ 1) (P.q lvl) inp.a
private def msMkZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
private def msMkCt {P : LeveledParams 1} (lvl : ℕ) (inp : CKKSPlainInput) :
    Ciphertext (2 ^ 1) (P.q lvl) :=
  encrypt (castPoly (q := P.q lvl) leveledWitSKey) (msMkA lvl inp) (msMkZ inp.msg) (msMkZ inp.e)
private def msPair {α : Type} (x y : α) : Fin (BitonicSort.arity 1) → α :=
  fun i => if i.val = 0 then x else y
private def msCts1 {P : LeveledParams 1} (lvl : ℕ) :=
  Vector.ofFn fun i => encrypt (castPoly (q := P.q lvl) leveledWitSKey)
    (msPair (msMkA (P := P) lvl msIn0) (msMkA lvl msIn1) i)
    (msPair (msMkZ msIn0.msg) (msMkZ msIn1.msg) i)
    (msPair (msMkZ msIn0.e) (msMkZ msIn1.e) i)

private theorem msWitR0Eq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ r : ℕ) :
    stageRoundLeaves P 0 ℓ r = msWitR0 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stageRoundLeaves, reluRoundLeaves, List.replicate_succ, msWitR0,
      show signStepLeafTables P 0 _ = [] from rfl, witCompEq_of P hΔ]
    exact congrArg (⟨[], witCompLeaf⟩ :: ·) ih

private theorem msWitR1Eq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ r : ℕ) :
    stageRoundLeaves P 1 ℓ r = msWitR1 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stageRoundLeaves, reluRoundLeaves, List.replicate_succ, msWitR1,
      witStepEq_of P hΔ, witCompEq_of P hΔ]
    exact congrArg (⟨[witSignStep], witCompLeaf⟩ :: ·) ih

private theorem msMkCtR_eq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (inp : CKKSPlainInput) (ha : inp.a.length = 2) (hm : inp.msg.length = 2)
    (he : inp.e.length = 2) (hbd : ∀ r ∈ inp.a, r < 2 ^ (5 + 4 * lvl)) :
    ctResidues (msMkCt (P := P) lvl inp) = msCtR lvl inp :=
  leveledWitMkCtR_eq_of P hQ lvl inp.msg inp.e inp.a hm he ha hbd

private theorem msCts1Res (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j)) (lvl : ℕ)
    (h0 : ∀ r ∈ msIn0.a, r < 2 ^ (5 + 4 * lvl)) (h1 : ∀ r ∈ msIn1.a, r < 2 ^ (5 + 4 * lvl)) :
    (List.ofFn fun p => ctResidues ((msCts1 (P := P) lvl).get p)) =
      [msCtR lvl msIn0, msCtR lvl msIn1] := by
  rw [show (List.ofFn fun p => ctResidues ((msCts1 (P := P) lvl).get p)) =
      [ctResidues ((msCts1 (P := P) lvl).get ⟨0, by decide⟩),
       ctResidues ((msCts1 (P := P) lvl).get ⟨1, by decide⟩)] from rfl]
  simp only [msCts1, Vector.get_ofFn, msPair, ↓reduceIte, one_ne_zero]
  rw [show encrypt (castPoly leveledWitSKey) (msMkA lvl msIn0) (msMkZ msIn0.msg) (msMkZ msIn0.e) =
      msMkCt lvl msIn0 from rfl,
    show encrypt (castPoly leveledWitSKey) (msMkA lvl msIn1) (msMkZ msIn1.msg) (msMkZ msIn1.e) =
      msMkCt lvl msIn1 from rfl,
    msMkCtR_eq_of P hQ lvl msIn0 rfl rfl rfl h0, msMkCtR_eq_of P hQ lvl msIn1 rfl rfl rfl h1]

private theorem msPairInps_eq (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j)) (lvl : ℕ)
    (h0 : ∀ r ∈ msIn0.a, r < 2 ^ (5 + 4 * lvl)) (h1 : ∀ r ∈ msIn1.a, r < 2 ^ (5 + 4 * lvl)) :
    (List.ofFn fun i => CKKSPlainInput.mk
      (polyResidues (msPair (msMkA (P := P) lvl msIn0) (msMkA lvl msIn1) i).coeffs)
      (List.ofFn (msPair (msMkZ msIn0.msg) (msMkZ msIn1.msg) i).coeffs)
      (List.ofFn (msPair (msMkZ msIn0.e) (msMkZ msIn1.e) i).coeffs)) = [msIn0, msIn1] := by
  rw [show ∀ f : Fin (BitonicSort.arity 1) → CKKSPlainInput,
      List.ofFn f = [f ⟨0, by decide⟩, f ⟨1, by decide⟩] from fun _ => rfl]
  have hz (l : List ℤ) (hl : l.length = 2 ^ 1) : List.ofFn (msMkZ l).coeffs = l :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 hl
  simp only [msPair, ↓reduceIte, one_ne_zero, msMkA,
    leveledWitPolyRes_eq P hQ lvl msIn0.a rfl h0, leveledWitPolyRes_eq P hQ lvl msIn1.a rfl h1,
    hz msIn0.msg rfl, hz msIn0.e rfl, hz msIn1.msg rfl, hz msIn1.e rfl]

-- Active evaluations for `Abs`, `CompareSwap`, `TournamentMax` (`k = 0`), and `CompareLayer`
-- (`ℓ = 0`).
private example :
    let K := leveledWitKeys 12
    ckksAbsResidues 2 0 K [] (msCtR 1 msIn0) = ([28, 7], [17, 28]) ∧
    ckksAbsResidues 2 0 K [witSignStep] (msCtR 4 msIn0) = ([9, 7], [24, 25]) ∧
    ckksCompareSwapResidues 2 0 K [] witCompLeaf (msCtR 4 msIn0) (msCtR 4 msIn1) =
      (([5, 7], [1, 24]), ([23, 13], [15, 9])) ∧
    ckksCompareSwapResidues 2 0 K [witSignStep] witCompLeaf (msCtR 7 msIn0) (msCtR 7 msIn1) =
      (([9, 14], [30, 17]), ([19, 6], [18, 16])) ∧
    ckksTournamentMaxResidues 2 0 K (msWitR0 0) [msCtR 0 msIn0] = ([17, 29], [3, 7]) ∧
    ckksTournamentMaxResidues 2 0 K (msWitR0 1) (msL2 4) = ([23, 13], [15, 9]) ∧
    ckksTournamentMaxResidues 2 0 K (msWitR0 2) (msL4 8) = ([31, 6], [23, 1]) ∧
    ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf true [] = [] ∧
    ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf true (msL2 4) =
      [([5, 7], [1, 24]), ([23, 13], [15, 9])] ∧
    ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf false (msL2 4) =
      [([23, 13], [15, 9]), ([5, 7], [1, 24])] ∧
    ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf true (msL4 4) =
      [([12, 25], [12, 14]), ([27, 21], [8, 22]), ([12, 17], [17, 19]), ([21, 21], [21, 28])] ∧
    ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf false (msL4 4) =
      [([12, 17], [17, 19]), ([21, 21], [21, 28]), ([12, 25], [12, 14]), ([27, 21], [8, 22])] := by
  decide +kernel

-- Active evaluations for `Merge` (`k = 0`), `Sort` (`k = 0`), and all four centered-integer-decrypt
-- pipelines (multi-round `k = 0`; `k = 1, r = 1` witnesses follow below).
private example :
    let K := leveledWitKeys 12
    ckksBitonicMergeResidues 2 0 K (msWitR0 0) true [msCtR 0 msIn0] = [([17, 29], [3, 7])] ∧
    ckksBitonicMergeResidues 2 0 K (msWitR0 1) true (msL2 4) =
      [([5, 7], [1, 24]), ([23, 13], [15, 9])] ∧
    ckksBitonicMergeResidues 2 0 K (msWitR0 2) true (msL4 8) =
      [([11, 19], [22, 4]), ([24, 27], [31, 20]), ([8, 31], [22, 2]), ([29, 7], [15, 25])] ∧
    ckksBitonicSortResidues 2 0 K (msWitR0 0) true [msCtR 0 msIn0] = [([17, 29], [3, 7])] ∧
    ckksBitonicSortResidues 2 0 K (msWitR0 1) true (msL2 4) =
      [([5, 7], [1, 24]), ([23, 13], [15, 9])] ∧
    ckksBitonicSortResidues 2 0 K (msWitR0 3) true (msL4 12) =
      [([28, 7], [20, 1]), ([23, 17], [12, 14]), ([26, 19], [29, 21]), ([27, 9], [29, 15])] ∧
    ckksBitonicSortResidues 2 0 K (msWitR0 3) false (msL4 12) =
      [([27, 9], [29, 15]), ([26, 19], [29, 21]), ([23, 17], [12, 14]), ([28, 7], [20, 1])] ∧
    ckksAbsDecryptResidues 2 0 K [] witKeyS msIn0.a msIn0.msg msIn0.e = [-12, 7] ∧
    ckksAbsDecryptResidues 2 0 K [witSignStep] witKeyS msIn0.a msIn0.msg msIn0.e = [8, -9] ∧
    ckksCompareSwapDecryptResidues 2 0 K [] witCompLeaf witKeyS msIn0.a msIn1.a
        msIn0.msg msIn0.e msIn1.msg msIn1.e = ([13, -6], [-13, -1]) ∧
    ckksCompareSwapDecryptResidues 2 0 K [witSignStep] witCompLeaf witKeyS msIn0.a msIn1.a
        msIn0.msg msIn0.e msIn1.msg msIn1.e = ([-11, -10], [11, 3]) ∧
    ckksTournamentMaxDecryptResidues 2 0 K (msWitR0 0) witKeyS [msIn0] = [-15, -13] ∧
    ckksTournamentMaxDecryptResidues 2 0 K (msWitR0 2) witKeyS msI4 = [-4, 8] ∧
    ckksBitonicSortDecryptResidues 2 0 K (msWitR0 0) true witKeyS [msIn0] = [[-15, -13]] ∧
    ckksBitonicSortDecryptResidues 2 0 K (msWitR0 3) true witKeyS msI4 =
      [[-9, 12], [-12, 8], [10, 14], [1, -3]] ∧
    ckksBitonicSortDecryptResidues 2 0 K (msWitR0 3) false witKeyS msI4 =
      [[1, -3], [10, 14], [-12, 8], [-9, 12]] := by
  decide +kernel

-- Degenerate boundaries: `d = 0` and `q ℓ = 1` (raw `msQ1Keys` fixture with `q 0 = 1`, `top = 12`).
private example :
    let K := leveledWitKeys 12
    ckksAbsResidues 0 0 K [] ([], []) = ([], []) ∧
    ckksCompareSwapResidues 0 0 K [] witCompLeaf ([], []) ([], []) = (([], []), ([], [])) ∧
    ckksTournamentMaxResidues 0 0 K (msWitR0 1) msZ2 = ([], []) ∧
    ckksBitonicCompareLayerResidues 0 0 K [] witCompLeaf true msZ2 = msZ2 ∧
    ckksBitonicMergeResidues 0 0 K (msWitR0 1) true msZ2 = msZ2 ∧
    ckksBitonicSortResidues 0 0 K (msWitR0 1) true msZ2 = msZ2 ∧
    ckksBitonicSortDecryptResidues 0 0 K (msWitR0 1) true [] [⟨[], [], []⟩, ⟨[], [], []⟩] =
      [[], []] ∧
    ckksAbsResidues 2 0 msQ1Keys [] (msCtR 1 msIn0) = ([0, 0], [0, 0]) ∧
    ckksCompareSwapResidues 2 0 msQ1Keys [] witCompLeaf (msCtR 4 msIn0) (msCtR 4 msIn1) =
      (([0, 0], [0, 0]), ([0, 0], [0, 0])) ∧
    ckksTournamentMaxResidues 2 0 msQ1Keys (msWitR0 1) (msL2 4) = ([0, 0], [0, 0]) ∧
    ckksBitonicSortResidues 2 0 msQ1Keys (msWitR0 1) true (msL2 4) =
      msZ2.map (fun _ => ([0, 0], [0, 0])) ∧
    ckksBitonicSortDecryptResidues 2 0 msQ1Keys (msWitR0 1) true witKeyS [msIn0, msIn1] =
      [[0, 0], [0, 0]] := by
  decide +kernel

-- Genuine `LeveledParams 1` witness: `P.q 1 = 1, top = 0 < ℓ = 1` collapses to exact agreement.
private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let K0 := leveledKeysResidues P rlk1 0
    let ct5 : Ciphertext (2 ^ 1) (P.q 5) := 0
    let cv : Vector (Ciphertext (2 ^ 1) (P.q 5)) (1 + 1) := Vector.ofFn fun _ => ct5
    let cts1 {l : ℕ} : Vector (Ciphertext (2 ^ 1) (P.q l)) (BitonicSort.arity 1) :=
      Vector.ofFn fun _ => 0
    let cr (v : Vector _ _) := List.ofFn fun p => ctResidues (v.get p)
    ckksAbsResidues 2 1 K0 (signStepLeafTables P 1 2) (ctResidues ct5) =
        ctResidues (ckksAbs P rlk1 1 1 ct5) ∧
      ckksCompareSwapResidues 2 1 K0 (signStepLeafTables P 0 5)
          (chebBSGSLeafCoeffs P 1 1 2 compStepCoeffs) (ctResidues ct5) (ctResidues ct5) =
        (ctResidues (ckksCompareSwap P rlk1 0 1 ct5 ct5).1,
         ctResidues (ckksCompareSwap P rlk1 0 1 ct5 ct5).2) ∧
      ckksTournamentMaxResidues 2 1 K0 (stageRoundLeaves P 0 1 1) (cr cts1) =
        ctResidues (ckksTournamentMax P rlk1 0 1 1 cts1) ∧
      ckksBitonicCompareLayerResidues 2 1 K0 (signStepLeafTables P 0 5)
          (chebBSGSLeafCoeffs P 1 1 2 compStepCoeffs) true (cr cv) =
        cr (ckksBitonicCompareLayer P rlk1 0 1 true cv) ∧
      ckksBitonicMergeResidues 2 1 K0 (stageRoundLeaves P 0 1 1) true (cr cts1) =
        cr (ckksBitonicMerge P rlk1 0 1 1 true cts1) ∧
      ckksBitonicSortResidues 2 1 K0 (stageRoundLeaves P 0 1 (BitonicSort.numBitonicLayers 1)) true
          (cr cts1) = cr (ckksBitonicSort P rlk1 0 1 1 true cts1) := by
  intro P rlk1 K0 ct5 cv cts1 cr
  exact ⟨ckksAbsResidues_eq (top := 0) P rlk1 (fun h => absurd rfl h) ct5,
    ckksCompareSwapResidues_eq (top := 0) P rlk1 (fun h => absurd rfl h) ct5 ct5,
    ckksTournamentMaxResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) cts1,
    ckksBitonicCompareLayerResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) true cv,
    ckksBitonicMergeResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) true cts1,
    ckksBitonicSortResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) true cts1⟩

-- Genuine `LeveledParams 1` witness: `P.q 1 = 1, top = 0 < ℓ = 1, r = 0` decrypt `≠`.
private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let K0 := leveledKeysResidues P rlk1 0
    let s0 : Negacyclic ℤ (2 ^ 1) := 0
    let inp5 : CKKSPlainInput := ⟨[0, 0], [5, 0], [0, 0]⟩
    let cts0 {l : ℕ} : Vector (Ciphertext (2 ^ 1) (P.q l)) (BitonicSort.arity 0) :=
      Vector.ofFn fun _ => encrypt (castPoly s0) 0 (msMkZ [5, 0]) 0
    ckksTournamentMaxDecryptResidues 2 1 K0 [] (List.ofFn s0.coeffs) [inp5] ≠
        List.ofFn (centerLiftPoly ((ckksTournamentMax P rlk1 0 1 0 cts0).phase
          (castPoly (q := P.q 1) s0))).coeffs ∧
      ckksBitonicSortDecryptResidues 2 1 K0 [] true (List.ofFn s0.coeffs) [inp5] ≠
        List.ofFn fun p => List.ofFn (centerLiftPoly
          (((ckksBitonicSort P rlk1 0 1 0 true cts0).get p).phase
            (castPoly (q := P.q 1) s0))).coeffs := by
  intro P rlk1 K0 s0 inp5 cts0
  refine ⟨?_, ?_⟩
  · rw [centerLift_zero_of_q1 P rfl]
    simp only [ckksTournamentMaxDecryptResidues, List.foldl_nil, Nat.add_zero, K0,
      leveledKeysResidues, P, List.ofFn_succ, List.ofFn_zero, List.getD_cons_succ, List.getD_nil,
      ckksEncryptResidues, ckksDecryptIntResidues, subResidues, padResidues,
      negacyclicMulResidues, s0, inp5]
    decide +kernel
  · rw [show (List.ofFn fun p : Fin (BitonicSort.arity 0) => List.ofFn (centerLiftPoly
        (((ckksBitonicSort P rlk1 0 1 0 true cts0).get p).phase
          (castPoly (q := P.q 1) s0))).coeffs) = [[0, 0]] by
      simp only [List.ofFn_eq_map, show List.finRange (BitonicSort.arity 0) = [⟨0, by decide⟩]
        from rfl, List.map_cons, List.map_nil]
      rw [← List.ofFn_eq_map, centerLift_zero_of_q1 P rfl]
      rfl]
    simp only [ckksBitonicSortDecryptResidues, ckksBitonicSortResidues,
      ckksRunBitonicLayersResidues, List.length_singleton, show (1 : ℕ).size - 1 = 0 from rfl,
      show bitonicSortSchedule 0 = [] from rfl, List.zip_nil_left, List.foldl_nil, Nat.add_zero,
      K0, leveledKeysResidues, P, List.ofFn_eq_map, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_nil, Option.getD_none, ckksEncryptResidues, ckksDecryptIntResidues,
      subResidues, padResidues, negacyclicMulResidues, s0, inp5]
    decide +kernel

-- Genuine `LeveledParams 1` witness showing `r = 0, top = 0 < ℓ = 1` decrypt fails to match
-- `centerLiftPoly` on a non-zero message.
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let inp : CKKSPlainInput := ⟨[0, 0], [-1, 0], [0, 0]⟩
      let ctsT := Vector.ofFn fun _ : Fin (BitonicSort.arity 0) =>
        encrypt (castPoly (q := P.q (1 + 0 * (1 + 3 * (0 + 1)))) leveledWitSKey) 0
          (msMkZ [-1, 0]) 0
      let ctsS := Vector.ofFn fun _ : Fin (BitonicSort.arity 0) =>
        encrypt (castPoly (q := P.q (1 + BitonicSort.numBitonicLayers 0 * (1 + 3 * (0 + 1))))
          leveledWitSKey) 0 (msMkZ [-1, 0]) 0
      ckksTournamentMaxDecryptResidues 2 1 (leveledKeysResidues P rlk 0) [] witKeyS [inp] ≠
        List.ofFn (centerLiftPoly ((ckksTournamentMax P rlk 0 1 0 ctsT).phase
          (castPoly leveledWitSKey))).coeffs ∧
      ckksBitonicSortDecryptResidues 2 1 (leveledKeysResidues P rlk 0) [] true witKeyS [inp] ≠
        List.ofFn fun p => List.ofFn (centerLiftPoly
          (((ckksBitonicSort P rlk 0 1 0 true ctsS).get p).phase
            (castPoly leveledWitSKey))).coeffs := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk0 := leveledWitKeysEq_of 0 P hQ hΔ hb hks rlk hrlk
  have hcl : List.ofFn (centerLiftPoly (castPoly (q := P.q 1) (msMkZ [-1, 0]))).coeffs =
      [-1, 0] := by
    have hq1 : P.q 1 = 512 := by
      rw [hQ]
      decide
    rw [hq1]
    decide +kernel
  have hph : ((encrypt (castPoly (q := P.q 1) leveledWitSKey) 0 (msMkZ [-1, 0]) 0).phase
      (castPoly leveledWitSKey)) = castPoly (msMkZ [-1, 0]) := by
    rw [phase_encrypt, add_zero]
  refine ⟨P, rlk, ?_, ?_⟩
  · rw [hk0, ckksTournamentMax_zero, Vector.get_ofFn,
      show ∀ (h : 1 + 0 * (1 + 3 * (0 + 1)) = 1), congrArg P.q h ▸
        (encrypt (castPoly (q := P.q (1 + 0 * (1 + 3 * (0 + 1)))) leveledWitSKey) 0
          (msMkZ [-1, 0]) 0) =
        encrypt (castPoly (q := P.q 1) leveledWitSKey) 0 (msMkZ [-1, 0]) 0 from fun _ => rfl,
      hph, hcl]
    · decide +kernel
    · rfl
  · rw [hk0, ckksBitonicSort_zero, List.ofFn_eq_map,
      show List.finRange (BitonicSort.arity 0) = [⟨0, Nat.one_pos⟩] from rfl]
    simp only [List.map_cons, List.map_nil]
    have hL0 : BitonicSort.numBitonicLayers 0 = 0 := rfl
    have heq : (Vector.ofFn fun i : Fin (BitonicSort.arity 0) =>
        congrArg P.q (show 1 + BitonicSort.numBitonicLayers 0 * (1 + 3 * (0 + 1)) = 1 by
          simp [hL0]) ▸ (Vector.ofFn fun _ : Fin (BitonicSort.arity 0) =>
            encrypt (castPoly (q := P.q (1 + BitonicSort.numBitonicLayers 0 * (1 + 3 * (0 + 1))))
              leveledWitSKey) 0 (msMkZ [-1, 0]) 0).get i).get ⟨0, Nat.one_pos⟩ =
        encrypt (castPoly (q := P.q 1) leveledWitSKey) 0 (msMkZ [-1, 0]) 0 := by
      simp only [Vector.get_ofFn]
      exact Vector.get_ofFn _ _
    rw [heq, hph, hcl]
    decide +kernel

-- Isolated `≠` input separations (`rlks`, `stepLeaves`, `compLeaves`, and canonical `top - 1`).
private example :
    let K := leveledWitKeys 12
    ckksAbsResidues 2 0 ⟨K.qs, K.deltas, K.b, K.ksLens, K.rlks.set 1 []⟩
        [witSignStep] (msCtR 4 msIn0) ≠
      ckksAbsResidues 2 0 K [witSignStep] (msCtR 4 msIn0) ∧
    ckksAbsResidues 2 0 K [[[0, -4], [0, 21]]] (msCtR 4 msIn0) ≠
      ckksAbsResidues 2 0 K [witSignStep] (msCtR 4 msIn0) ∧
    ckksCompareSwapResidues 2 0 K [] [[0, -2], [8, 11]] (msCtR 4 msIn0) (msCtR 4 msIn1) ≠
      ckksCompareSwapResidues 2 0 K [] witCompLeaf (msCtR 4 msIn0) (msCtR 4 msIn1) ∧
    ckksAbsResidues 2 0 (leveledWitKeys 3) [witSignStep] (msCtR 4 msIn0) ≠
      ckksAbsResidues 2 0 K [witSignStep] (msCtR 4 msIn0) ∧
    ckksCompareSwapResidues 2 0 (leveledWitKeys 3) [] witCompLeaf (msCtR 4 msIn0) (msCtR 4 msIn1) ≠
      ckksCompareSwapResidues 2 0 K [] witCompLeaf (msCtR 4 msIn0) (msCtR 4 msIn1) ∧
    ckksTournamentMaxResidues 2 0 (leveledWitKeys 7) (msWitR0 2) (msL4 8) ≠
      ckksTournamentMaxResidues 2 0 K (msWitR0 2) (msL4 8) ∧
    ckksBitonicSortResidues 2 0 (leveledWitKeys 11) (msWitR0 3) true (msL4 12) ≠
      ckksBitonicSortResidues 2 0 K (msWitR0 3) true (msL4 12) := by
  decide +kernel

-- Isolated `≠` input separations (`a`, `msg`, `e`, `s_key`, `ascending`, and input order).
private example :
    let K := leveledWitKeys 12
    ckksAbsDecryptResidues 2 0 K [] witKeyS [18, 29] msIn0.msg msIn0.e ≠
      ckksAbsDecryptResidues 2 0 K [] witKeyS msIn0.a msIn0.msg msIn0.e ∧
    ckksAbsDecryptResidues 2 0 K [] witKeyS msIn0.a [49, -12] msIn0.e ≠
      ckksAbsDecryptResidues 2 0 K [] witKeyS msIn0.a msIn0.msg msIn0.e ∧
    ckksAbsDecryptResidues 2 0 K [] witKeyS msIn0.a msIn0.msg [2, -1] ≠
      ckksAbsDecryptResidues 2 0 K [] witKeyS msIn0.a msIn0.msg msIn0.e ∧
    ckksAbsDecryptResidues 2 0 K [] [1, 1] msIn0.a msIn0.msg msIn0.e ≠
      ckksAbsDecryptResidues 2 0 K [] witKeyS msIn0.a msIn0.msg msIn0.e ∧
    ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf true (msL2 4) ≠
      ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf false (msL2 4) ∧
    ckksBitonicMergeResidues 2 0 K (msWitR0 1) true (msL2 4) ≠
      ckksBitonicMergeResidues 2 0 K (msWitR0 1) false (msL2 4) ∧
    ckksBitonicSortResidues 2 0 K (msWitR0 1) true (msL2 4) ≠
      ckksBitonicSortResidues 2 0 K (msWitR0 1) false (msL2 4) ∧
    ckksBitonicSortDecryptResidues 2 0 K (msWitR0 1) true witKeyS [msIn0, msIn1] ≠
      ckksBitonicSortDecryptResidues 2 0 K (msWitR0 1) false witKeyS [msIn0, msIn1] ∧
    ckksCompareSwapResidues 2 0 K [] witCompLeaf (msCtR 4 msIn0) (msCtR 4 msIn2) ≠
      ckksCompareSwapResidues 2 0 K [] witCompLeaf (msCtR 4 msIn2) (msCtR 4 msIn0) ∧
    ckksTournamentMaxResidues 2 0 K (msWitR0 1) [msCtR 4 msIn0, msCtR 4 msIn2] ≠
      ckksTournamentMaxResidues 2 0 K (msWitR0 1) [msCtR 4 msIn2, msCtR 4 msIn0] ∧
    ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf true (msL4 4) ≠
      ckksBitonicCompareLayerResidues 2 0 K [] witCompLeaf true
        [msCtR 4 msIn1, msCtR 4 msIn0, msCtR 4 msIn2, msCtR 4 msIn3] ∧
    ckksBitonicSortDecryptResidues 2 0 K (msWitR0 3) true witKeyS msI4 ≠
      ckksBitonicSortDecryptResidues 2 0 K (msWitR0 3) true witKeyS [msIn1, msIn0, msIn2, msIn3] :=
  by decide +kernel

-- Genuine `LeveledParams 1` link witnesses tying all six `*_eq` theorems to the pinned outputs
-- (multi-round entries use `k = 0`; `k = 1, r = 1` links follow below).
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      ctResidues (ckksAbs P rlk 0 0 (msMkCt 1 msIn0)) = ([28, 7], [17, 28]) ∧
      ctResidues (ckksAbs P rlk 1 0 (msMkCt 4 msIn0)) = ([9, 7], [24, 25]) ∧
      (let p := ckksCompareSwap P rlk 0 0 (msMkCt 4 msIn0) (msMkCt 4 msIn1)
       (ctResidues p.1, ctResidues p.2) = (([5, 7], [1, 24]), ([23, 13], [15, 9]))) ∧
      ctResidues (ckksTournamentMax P rlk 0 0 1 (msCts1 4)) = ([23, 13], [15, 9]) ∧
      List.ofFn (fun i => ctResidues ((ckksBitonicCompareLayer P rlk 0 0 true
          (Vector.ofFn fun j : Fin (1 + 1) =>
            if j.val = 0 then msMkCt 4 msIn0 else msMkCt 4 msIn1)).get i)) =
        [([5, 7], [1, 24]), ([23, 13], [15, 9])] ∧
      List.ofFn (fun i => ctResidues ((ckksBitonicMerge P rlk 0 0 1 true (msCts1 4)).get i)) =
        [([5, 7], [1, 24]), ([23, 13], [15, 9])] ∧
      List.ofFn (fun i => ctResidues ((ckksBitonicSort P rlk 0 0 1 true
          (msCts1 (0 + BitonicSort.numBitonicLayers 1 * (1 + 3 * (0 + 1))))).get i)) =
        [([5, 7], [1, 24]), ([23, 13], [15, 9])] := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 12 P hQ hΔ hb hks rlk hrlk
  have hm := fun lvl inp ha hm he hbd => msMkCtR_eq_of P hQ lvl inp ha hm he hbd
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksAbsResidues_eq (top := 12) P rlk (fun _ => by omega), hk,
      show signStepLeafTables P 0 1 = [] from rfl, hm 1 msIn0 rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksAbsResidues_eq (top := 12) P rlk (fun _ => by omega), hk, witStepEq_of P hΔ 1,
      hm 4 msIn0 rfl rfl rfl (by decide)]
    decide +kernel
  · dsimp only
    rw [← ckksCompareSwapResidues_eq (top := 12) P rlk (fun _ => by omega), hk,
      show signStepLeafTables P 0 _ = [] from rfl, witCompEq_of P hΔ 1,
      hm 4 msIn0 rfl rfl rfl (by decide), hm 4 msIn1 rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksTournamentMaxResidues_eq (top := 12) P rlk (fun _ _ => by omega), hk,
      msWitR0Eq_of P hΔ 0 1, msCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel
  · rw [← ckksBitonicCompareLayerResidues_eq (top := 12) P rlk (fun _ _ => by omega), hk,
      show signStepLeafTables P 0 _ = [] from rfl, witCompEq_of P hΔ 1,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Vector.get_ofFn, Fin.val_zero, Fin.val_succ, ↓reduceIte, Nat.succ_ne_zero,
      hm 4 msIn0 rfl rfl rfl (by decide), hm 4 msIn1 rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksBitonicMergeResidues_eq (top := 12) P rlk (fun _ _ => by omega), hk,
      msWitR0Eq_of P hΔ 0 1, msCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel
  · rw [← ckksBitonicSortResidues_eq (top := 12) P rlk (fun _ _ => by decide), hk,
      show BitonicSort.numBitonicLayers 1 = 1 from rfl, msWitR0Eq_of P hΔ 0 1,
      msCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel

-- Genuine `LeveledParams 1` link witnesses for all four `*Decrypt*_eq` theorems (`k = 0`;
-- `k = 1, r = 1` multi-round decrypt links follow below).
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let c0 := encrypt (castPoly leveledWitSKey) (msMkA (P := P) 1 msIn0)
        (msMkZ msIn0.msg) (msMkZ msIn0.e)
      let cs := ckksCompareSwap P rlk 0 0
        (encrypt (castPoly leveledWitSKey) (msMkA 4 msIn0) (msMkZ msIn0.msg) (msMkZ msIn0.e))
        (encrypt (castPoly leveledWitSKey) (msMkA 4 msIn1) (msMkZ msIn1.msg) (msMkZ msIn1.e))
      let tm := ckksTournamentMax P rlk 0 0 1 (msCts1 4)
      let bs := ckksBitonicSort P rlk 0 0 1 true
        (msCts1 (0 + BitonicSort.numBitonicLayers 1 * (1 + 3 * (0 + 1))))
      List.ofFn (centerLiftPoly ((ckksAbs P rlk 0 0 c0).phase (castPoly leveledWitSKey))).coeffs =
          [-12, 7] ∧
        (List.ofFn (centerLiftPoly (cs.1.phase (castPoly leveledWitSKey))).coeffs,
         List.ofFn (centerLiftPoly (cs.2.phase (castPoly leveledWitSKey))).coeffs) =
          ([13, -6], [-13, -1]) ∧
        List.ofFn (centerLiftPoly (tm.phase (castPoly leveledWitSKey))).coeffs = [-13, -1] ∧
        (List.ofFn fun p => List.ofFn (centerLiftPoly
          ((bs.get p).phase (castPoly leveledWitSKey))).coeffs) = [[13, -6], [-13, -1]] := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 12 P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn leveledWitSKey.coeffs = witKeyS :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2 ^ 1) : List.ofFn (msMkZ l).coeffs = l :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 hl
  have hp (lvl : ℕ) (inp : CKKSPlainInput) (ha : inp.a.length = 2)
      (hbd : ∀ r ∈ inp.a, r < 2 ^ (5 + 4 * lvl)) :
      polyResidues (msMkA (P := P) lvl inp).coeffs = inp.a :=
    leveledWitPolyRes_eq P hQ lvl inp.a ha hbd
  refine ⟨P, rlk, ?_, ?_, ?_, ?_⟩
  · rw [← ckksAbsDecryptResidues_eq (k := 0) (top := 12) P rlk (fun _ => by decide), hk,
      show signStepLeafTables P 0 1 = [] from rfl, hs, hp 1 msIn0 rfl (by decide), hz _ rfl,
      hz _ rfl]
    decide +kernel
  · rw [← ckksCompareSwapDecryptResidues_eq (k := 0) (top := 12) P rlk (fun _ => by decide), hk,
      show signStepLeafTables P 0 _ = [] from rfl, witCompEq_of P hΔ 1, hs,
      hp 4 msIn0 rfl (by decide), hp 4 msIn1 rfl (by decide), hz _ rfl, hz _ rfl, hz _ rfl,
      hz _ rfl]
    decide +kernel
  · rw [msCts1, ← ckksTournamentMaxDecryptResidues_eq (k := 0) (top := 12) P rlk
      (fun _ => by decide), hk, msWitR0Eq_of P hΔ 0 1, hs,
      msPairInps_eq P hQ 4 (by decide) (by decide)]
    decide +kernel
  · rw [msCts1, ← ckksBitonicSortDecryptResidues_eq (k := 0) (top := 12) P rlk
      (fun _ => by decide), hk, show BitonicSort.numBitonicLayers 1 = 1 from rfl,
      msWitR0Eq_of P hΔ 0 1, hs, msPairInps_eq P hQ 4 (by decide) (by decide)]
    decide +kernel

-- Genuine `LeveledParams 1` link witnesses for all four `decode_*_eq_decrypt` theorems (`k = 0`).
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (msMkZ xs)
      let c0 := encrypt (castPoly leveledWitSKey) (msMkA (P := P) 1 msIn0)
        (msMkZ msIn0.msg) (msMkZ msIn0.e)
      let cs := ckksCompareSwap P rlk 0 0
        (encrypt (castPoly leveledWitSKey) (msMkA 4 msIn0) (msMkZ msIn0.msg) (msMkZ msIn0.e))
        (encrypt (castPoly leveledWitSKey) (msMkA 4 msIn1) (msMkZ msIn1.msg) (msMkZ msIn1.e))
      let tm := ckksTournamentMax P rlk 0 0 1 (msCts1 4)
      let bs := ckksBitonicSort P rlk 0 0 1 true
        (msCts1 (0 + BitonicSort.numBitonicLayers 1 * (1 + 3 * (0 + 1))))
      decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly leveledWitSKey)
          (ckksAbs P rlk 0 0 c0) = dec [-12, 7] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly leveledWitSKey) cs.1 = dec [13, -6] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly leveledWitSKey) cs.2 = dec [-13, -1] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly leveledWitSKey) tm = dec [-13, -1] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly leveledWitSKey)
          (bs.get ⟨0, by decide⟩) = dec [13, -6] := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 12 P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn leveledWitSKey.coeffs = witKeyS :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2 ^ 1) : List.ofFn (msMkZ l).coeffs = l :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 hl
  have hp (lvl : ℕ) (inp : CKKSPlainInput) (ha : inp.a.length = 2)
      (hbd : ∀ r ∈ inp.a, r < 2 ^ (5 + 4 * lvl)) :
      polyResidues (msMkA (P := P) lvl inp).coeffs = inp.a :=
    leveledWitPolyRes_eq P hQ lvl inp.a ha hbd
  have hrC : ckksCompareSwapDecryptResidues (2 ^ 1) 0 (leveledWitKeys 12) [] witCompLeaf witKeyS
      msIn0.a msIn1.a msIn0.msg msIn0.e msIn1.msg msIn1.e = ([13, -6], [-13, -1]) := by
    decide +kernel
  have ⟨hC1, hC2⟩ := decode_ckksCompareSwapDecryptResidues_eq_decrypt (k := 0) (top := 12) P rlk
    (fun _ _ => by decide) leveledWitSKey (msMkA 4 msIn0) (msMkA 4 msIn1)
    (msMkZ msIn0.msg) (msMkZ msIn0.e) (msMkZ msIn1.msg) (msMkZ msIn1.e)
  rw [hk, show signStepLeafTables P 0 _ = [] from rfl, witCompEq_of P hΔ 1, hs,
    hp 4 msIn0 rfl (by decide), hp 4 msIn1 rfl (by decide), hz _ rfl, hz _ rfl, hz _ rfl,
    hz _ rfl, hrC] at hC1 hC2
  refine ⟨P, rlk, ?_, hC1.symm, hC2.symm, ?_, ?_⟩
  · rw [← decode_ckksAbsDecryptResidues_eq_decrypt (k := 0) (top := 12) P rlk
      (fun _ _ => by decide), hk, show signStepLeafTables P 0 1 = [] from rfl, hs,
      hp 1 msIn0 rfl (by decide), hz _ rfl, hz _ rfl,
      show ckksAbsDecryptResidues (2 ^ 1) 0 (leveledWitKeys 12) [] witKeyS msIn0.a msIn0.msg
        msIn0.e = [-12, 7] by decide +kernel]
    rfl
  · rw [msCts1, ← decode_ckksTournamentMaxDecryptResidues_eq_decrypt (k := 0) (top := 12) P rlk
      (fun _ _ => by decide), hk, msWitR0Eq_of P hΔ 0 1, hs,
      msPairInps_eq P hQ 4 (by decide) (by decide),
      show ckksTournamentMaxDecryptResidues (2 ^ 1) 0 (leveledWitKeys 12) (msWitR0 1) witKeyS
        [msIn0, msIn1] = [-13, -1] by decide +kernel]
    rfl
  · rw [msCts1, ← decode_ckksBitonicSortDecryptResidues_eq_decrypt (k := 0) (top := 12) P rlk
      (fun _ _ => by decide), hk, show BitonicSort.numBitonicLayers 1 = 1 from rfl,
      msWitR0Eq_of P hΔ 0 1, hs, msPairInps_eq P hQ 4 (by decide) (by decide),
      show ckksBitonicSortDecryptResidues (2 ^ 1) 0 (leveledWitKeys 12) (msWitR0 1) true witKeyS
        [msIn0, msIn1] = [[13, -6], [-13, -1]] by decide +kernel]
    rfl

-- Active `k = 1, r = 1` (`witSignStep`, 7 levels) evaluations for tournament, merge, and sort.
private example :
    let K := leveledWitKeys 12
    ckksTournamentMaxResidues 2 0 K (msWitR1 1) (msL2 7) = ([19, 6], [18, 16]) ∧
    ckksBitonicMergeResidues 2 0 K (msWitR1 1) true (msL2 7) =
      [([9, 14], [30, 17]), ([19, 6], [18, 16])] ∧
    ckksBitonicSortResidues 2 0 K (msWitR1 1) true (msL2 7) =
      [([9, 14], [30, 17]), ([19, 6], [18, 16])] ∧
    ckksTournamentMaxDecryptResidues 2 0 K (msWitR1 1) witKeyS [msIn0, msIn1] = [11, 3] ∧
    ckksBitonicSortDecryptResidues 2 0 K (msWitR1 1) true witKeyS [msIn0, msIn1] =
      [[-11, -10], [11, 3]] := by
  decide +kernel

-- Genuine `LeveledParams 1` link witnesses for `k = 1, r = 1` (7 levels) multi-round theorems.
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let tm := ckksTournamentMax P rlk 1 0 1 (msCts1 7)
      let bm := ckksBitonicMerge P rlk 1 0 1 true (msCts1 7)
      let bs := ckksBitonicSort P rlk 1 0 1 true
        (msCts1 (0 + BitonicSort.numBitonicLayers 1 * (1 + 3 * (1 + 1))))
      ctResidues tm = ([19, 6], [18, 16]) ∧
      List.ofFn (fun i => ctResidues (bm.get i)) = [([9, 14], [30, 17]), ([19, 6], [18, 16])] ∧
      List.ofFn (fun i => ctResidues (bs.get i)) = [([9, 14], [30, 17]), ([19, 6], [18, 16])] ∧
      List.ofFn (centerLiftPoly (tm.phase (castPoly leveledWitSKey))).coeffs = [11, 3] ∧
      (List.ofFn fun p => List.ofFn (centerLiftPoly
        ((bs.get p).phase (castPoly leveledWitSKey))).coeffs) = [[-11, -10], [11, 3]] := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := leveledWit_params_exists
  have hk := leveledWitKeysEq_of 12 P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn leveledWitSKey.coeffs = witKeyS :=
    List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 rfl
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksTournamentMaxResidues_eq (k := 1) (top := 12) P rlk (fun _ _ => by omega), hk,
      msWitR1Eq_of P hΔ 0 1, msCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel
  · rw [← ckksBitonicMergeResidues_eq (k := 1) (top := 12) P rlk (fun _ _ => by omega), hk,
      msWitR1Eq_of P hΔ 0 1, msCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel
  · rw [← ckksBitonicSortResidues_eq (k := 1) (top := 12) P rlk (fun _ _ => by decide), hk,
      show BitonicSort.numBitonicLayers 1 = 1 from rfl, msWitR1Eq_of P hΔ 0 1,
      msCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel
  · rw [msCts1, ← ckksTournamentMaxDecryptResidues_eq (k := 1) (top := 12) P rlk
      (fun _ => by decide), hk, msWitR1Eq_of P hΔ 0 1, hs,
      msPairInps_eq P hQ 7 (by decide) (by decide)]
    decide +kernel
  · rw [msCts1, ← ckksBitonicSortDecryptResidues_eq (k := 1) (top := 12) P rlk
      (fun _ => by decide), hk, show BitonicSort.numBitonicLayers 1 = 1 from rfl,
      msWitR1Eq_of P hΔ 0 1, hs, msPairInps_eq P hQ 7 (by decide) (by decide)]
    decide +kernel

end NativeMaxSortWitnesses

end CslibFrontierTests.Crypto.CKKS
