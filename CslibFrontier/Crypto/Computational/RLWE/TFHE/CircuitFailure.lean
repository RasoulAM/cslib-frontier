/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian

import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic and Sub-Gaussian TFHE Gate and Circuit Failure Games

Bridges deterministic TFHE gate bootstrapping (`CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates`)
with sub-Gaussian blind-rotation and key-switching tails
(`CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian`), defining and bounding two
decryption-failure games under `8 ∣ q`. Background: TFHE gate bootstrapping
[ChillottiGamaGeorgievaIzabachene2016], Hoeffding's lemma for bounded errors [Hoeffding1963], and
sub-Gaussian concentration for weighted sums [Vershynin2018].

## Scope

* **Shared-key circuit failure (`gateCircuitErrorGame`):** samples one shared `(s_in, S, ek)` via
  `tfheEvalKeyLaw` and `n_in` fresh LWE encryptions encoding `inputs : Fin n_in → Bool` as
  `±(q / 8) + e_in i`, evaluates any De Morgan circuit `c : Circuit Boolean.signature n_in n_out`
  under `bootInterpretation`, and reports whether any output fails `decodeBool`.
  `succProbability_gateCircuitErrorGame_le` proves the generic tail union bound
  `δ_in + δ_bk + δ_ksk`, and `succProbability_gateCircuitErrorGame_le_of_subgaussian` bounds `δ_bk`
  and `δ_ksk` by union bounds over all `2 * n * ℓ * d` bootstrapping-key and `d * ℓ_ks`
  key-switching-key error entries, giving a depth-independent bound valid for a single reused
  `(bk, ksk)` with no false independence assumption across gates.
* **Single-gate failure (`gateBootErrorGame`):** samples `(s_in, S, ek)` and two fresh LWE inputs
  independently of `(bk, ksk)`, applies one bootstrapped binary gate (`BootBinGate.and`, `.or`, or
  `.xor`), and checks `decodeBool`. `succProbability_gateBootErrorGame_le_of_subgaussian` invokes
  `blindRotateNoise_subgaussian_coeff_le` (`blindRotateVarianceBound`) and
  `lweKSNoise_subgaussian_tail_le` directly, achieving a tighter additive-variance bound under
  `B_br + B_ks < q / 8`.
* **Zero-proxy convention:** following `CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian`,
  sub-Gaussian tail bounds require no positivity hypothesis on the variance proxy; at proxy `0`,
  Lean's `-t ^ 2 / 0 = 0` yields the trivial tail `2 * exp 0 = 2`.
* Contrast with related library modules:
  - `CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled` (`circuitDecodeErrorGame`) states a
    deterministic worst-case input/key tail union bound for leveled BFV circuits.
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise` (`pbsDecodeErrorGame`) considers a single
    `pbs` call with an arbitrary negacyclic LUT and key-switching error law.
* No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.gateCircuitErrorGame`: shared-key decryption-failure game for arbitrary
  De Morgan Boolean circuits evaluated under `bootInterpretation`.
* `Cslib.Crypto.RLWE.TFHE.BootBinGate`, `Cslib.Crypto.RLWE.TFHE.BootBinGate.eval`,
  `Cslib.Crypto.RLWE.TFHE.BootBinGate.apply`, `Cslib.Crypto.RLWE.TFHE.BootBinGate.marginOK`:
  bootstrapped binary gate selector (`and`, `or`, `xor`), Boolean semantics, homomorphic evaluation,
  and input-noise margin guard.
* `Cslib.Crypto.RLWE.TFHE.gateBootErrorGame`: single-gate decryption-failure game for
  `BootBinGate` on fresh inputs sampled independently of `(bk, ksk)`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_gateCircuitErrorGame_le`: generic `δ_in + δ_bk + δ_ksk`
  union bound on `gateCircuitErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_gateCircuitErrorGame_le_of_subgaussian`: depth-independent
  exponential bound on `gateCircuitErrorGame` under independent sub-Gaussian `bk` and `ksk` errors.
* `Cslib.Crypto.RLWE.TFHE.succProbability_gateBootErrorGame_le_of_subgaussian`: tighter additive-
  variance exponential bound on `gateBootErrorGame` using `blindRotateNoise_subgaussian_coeff_le`
  and `lweKSNoise_subgaussian_tail_le`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared-Key Circuit Failure Game -/

/-- Shared-key decryption-failure game for an arbitrary De Morgan Boolean circuit `c`: samples
`(s_in, S)`, fresh LWE encryptions of `inputs` with noise `inErrLaw`, and one shared evaluation key
`ek` via `tfheEvalKeyLaw`, evaluates `c` under `bootInterpretation`, and outputs `true` iff some
output fails to `decodeBool` to its Boolean value. -/
@[expose] noncomputable def gateCircuitErrorGame {d q ℓ ℓ_ks n n_in n_out : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF (Fin n_in → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (inputs : Fin n_in → Bool) (c : Circuit Boolean.signature n_in n_out) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n_in → Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let cts i := lweEncrypt (binarySecret q s_in) (a_in i) ((boolPhase q (inputs i) + e_in i : ℤ))
  pure (decide (∃ j : Fin n_out,
    decodeBool q s_in (c.eval (bootInterpretation b_g b_ks ek) cts j) ≠
      c.eval Boolean.interpretation inputs j))

/-- Generic union bound on `gateCircuitErrorGame`: under `8 ∣ q`, gadget coverage `hq_bg`/`hq_ks`,
and the uniform margin guard at `max B_init (pbsNoiseBound ...)`, the failure probability is at
most `δ_in + δ_bk + δ_ksk`. -/
theorem succProbability_gateCircuitErrorGame_le {d q ℓ ℓ_ks n n_in n_out : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks B_init B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF (Fin n_in → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hmargin : 16 * d * max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * q * (1 + n) < d * q)
    (inputs : Fin n_in → Bool) (c : Circuit Boolean.signature n_in n_out)
    (δ_in δ_bk δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_init : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure {err | ¬ ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (gateCircuitErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw inputs
        c).succProbability ≤ δ_in + δ_bk + δ_ksk := by
  have houter : (gateCircuitErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw inputs
      c).toOuterMeasure {true} ≤ (δ_in : ℝ≥0∞) + δ_bk + δ_ksk := by
    simp only [gateCircuitErrorGame, tfheEvalKeyLaw, bkLaw, lweKskLaw, pmf_norm]
    refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ {true} ((δ_bk : ℝ≥0∞) + δ_ksk)
        fun e_in _ he_in =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₀ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      (PMF.toOuterMeasure_bind_le_add bkErrLaw _ _ {true} (δ_ksk : ℝ≥0∞) fun bkErr _ hbkErr =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk =>
      (PMF.toOuterMeasure_bind_le_add kskErrLaw _ _ {true} 0 fun e_ksk _ he_ksk => ?_).trans
        (by simpa only [add_zero] using hksk)).trans
        (add_le_add hbk le_rfl)).trans ((add_le_add hin le_rfl).trans_eq (add_assoc _ _ _).symm)
    have hwt : BitString.weight s_in ≤ n := by
      simpa only [BitString.weight, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_le Finset.univ (fun i => s_in i = true)
    have hm : bootGateMarginOK d q
        (max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s_in := by
      unfold bootGateMarginOK
      nlinarith
    have hek : ValidEvalKey b_g b_ks B_rgsw B_lweks S s_in
        ⟨fun i => rgswEncrypt b_g S (if s_in i then 1 else 0) (a₀ i) (a₁ i) (bkErr.1 i) (bkErr.2 i),
          ⟨fun j r => lweEncrypt (binarySecret q s_in) (a_ksk j r)
            (2 ^ (r.val * b_ks) * S.coeffs j + (e_ksk j r : ZMod q))⟩⟩ :=
      ⟨hq_bg, hq_ks, ⟨bkErr.1, bkErr.2, fun i => isRGSW_rgswEncrypt _ _ _ (a₀ i) (a₁ i) _ _,
        fun k j i => (not_not.mp hbkErr k j i).1, fun k j i => (not_not.mp hbkErr k j i).2⟩,
        ⟨e_ksk, fun _ _ => phase_lweEncrypt _ _ _, not_not.mp he_ksk⟩⟩
    have hok : ∀ j : Fin n_out, decodeBool q s_in
        (c.eval (bootInterpretation b_g b_ks _)
          (fun i => lweEncrypt (binarySecret q s_in) (a_in i)
            ((boolPhase q (inputs i) + e_in i : ℤ) : ZMod q)) j) =
        c.eval Boolean.interpretation inputs j :=
      decodeBool_circuit_eval hq8 hek hm c _ inputs
        (fun i => ⟨e_in i, phase_lweEncrypt _ _ _, not_not.mp he_in i⟩)
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      ne_eq, hok, not_true_eq_false, exists_false, ↓reduceIte, le_rfl]
  have hmem : (gateCircuitErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw inputs c)
      true ≤ ((δ_in + δ_bk + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
    simpa only [PMF.toOuterMeasure_apply_singleton, ENNReal.coe_add] using houter
  ennreal_to_nnreal [Game.succProbability] using hmem

private theorem pi_coord_subgaussian_tail {ι Ω : Type*} [Fintype ι] [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (val : Ω → ℤ) (μ : ι → PMF Ω)
    (σ : ℝ≥0) (hsub : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ i).toMeasure)
    (B : ℕ) (i : ι) :
    ((PMF.pi μ).toOuterMeasure {ω | ((B + 1 : ℕ) : ℝ) ≤ |(val (ω i) : ℝ)|}).toReal ≤
      2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)) := by
  have hmap : (PMF.pi μ).toOuterMeasure {ω | ((B + 1 : ℕ) : ℝ) ≤ |(val (ω i) : ℝ)|} =
      (μ i).toOuterMeasure {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|} := by
    rw [← PMF.pi_map_eval μ i, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap, ← PMF.measureReal_toMeasure_eq_toOuterMeasure]
  simpa only [NNReal.coe_pow] using (hsub i).measure_abs_ge_le (Nat.cast_nonneg (B + 1))

private theorem bkErrLawOfCoeff_tail_subgaussian_le {d ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0) (B_rgsw : ℕ)
    (hsub : ∀ k idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ k idx).toMeasure) :
    (bkErrLawOfCoeff val μ).toOuterMeasure {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤
      ((2 * n * ℓ * d : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) : ℝ≥0) := by
  rw [bkErrLawOfCoeff, PMF.toOuterMeasure_map_apply]
  have hcov : ∀ ω ∈
      (fun (ω : Fin n → RGSWCoeffIdx d ℓ → Ω) =>
        (fun k => rgswErrPoly₀ val (ω k), fun k => rgswErrPoly₁ val (ω k))) ⁻¹'
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw},
      ∃ p ∈ (Finset.univ : Finset (Fin n × RGSWCoeffIdx d ℓ)),
        ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (ω p.1 p.2) : ℝ)| := by
    intro ω hω
    change ¬ ∀ k j i, |val (ω k ⟨false, j, i⟩)| ≤ (B_rgsw : ℤ) ∧
      |val (ω k ⟨true, j, i⟩)| ≤ (B_rgsw : ℤ) at hω
    push Not at hω
    obtain ⟨k, j, i, hbad⟩ := hω
    by_cases h0 : |val (ω k ⟨false, j, i⟩)| ≤ (B_rgsw : ℤ)
    · exact ⟨(k, ⟨true, j, i⟩), Finset.mem_univ _, by
        exact_mod_cast (show ((B_rgsw + 1 : ℕ) : ℤ) ≤ |val (ω k ⟨true, j, i⟩)| by
          have := hbad h0; omega)⟩
    · exact ⟨(k, ⟨false, j, i⟩), Finset.mem_univ _, by
        exact_mod_cast (show ((B_rgsw + 1 : ℕ) : ℤ) ≤ |val (ω k ⟨false, j, i⟩)| by omega)⟩
  have hterm (p : Fin n × RGSWCoeffIdx d ℓ) :
      ((bkCoeffProductLaw μ).toOuterMeasure
        {ω | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (ω p.1 p.2) : ℝ)|}).toReal ≤
        2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)) := by
    have hproj : (bkCoeffProductLaw μ).map (fun ω => ω p.1) = PMF.pi (μ p.1) := by
      rw [bkCoeffProductLaw, PMF.pi_map_eval]
    rw [show (bkCoeffProductLaw μ).toOuterMeasure
        {ω | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (ω p.1 p.2) : ℝ)|} =
        (PMF.pi (μ p.1)).toOuterMeasure {f | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (f p.2) : ℝ)|} by
      rw [← hproj, PMF.toOuterMeasure_map_apply]; rfl]
    exact pi_coord_subgaussian_tail val (μ p.1) σ (hsub p.1) B_rgsw p.2
  have hunion := PMF.toOuterMeasure_toReal_le_card_mul (bkCoeffProductLaw μ)
    (Finset.univ : Finset (Fin n × RGSWCoeffIdx d ℓ))
    (fun p => {ω | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (ω p.1 p.2) : ℝ)|}) hcov (fun p _ => hterm p)
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _), ENNReal.coe_mul, ENNReal.coe_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (hunion.trans_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_rgswCoeffIdx]
  push_cast
  ring

private theorem kskErrLaw_tail_subgaussian_le {d ℓ_ks : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (val : Ω → ℤ)
    (ν : Fin d × Fin ℓ_ks → PMF Ω) (σ : ℝ≥0) (B_lweks : ℕ)
    (hsub : ∀ jr, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (ν jr).toMeasure) :
    ((PMF.pi ν).map fun ω j r => val (ω (j, r))).toOuterMeasure
        {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤
      ((d * ℓ_ks : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) : ℝ≥0) := by
  rw [PMF.toOuterMeasure_map_apply]
  have hcov : ∀ ω ∈ (fun (ω : Fin d × Fin ℓ_ks → Ω) j r => val (ω (j, r))) ⁻¹'
      {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)},
      ∃ jr ∈ (Finset.univ : Finset (Fin d × Fin ℓ_ks)),
        ((B_lweks + 1 : ℕ) : ℝ) ≤ |(val (ω jr) : ℝ)| := by
    intro ω hω
    change ¬ ∀ j r, |val (ω (j, r))| ≤ (B_lweks : ℤ) at hω
    push Not at hω
    obtain ⟨j, r, hgt⟩ := hω
    exact ⟨(j, r), Finset.mem_univ _, by
      exact_mod_cast (show ((B_lweks + 1 : ℕ) : ℤ) ≤ |val (ω (j, r))| by omega)⟩
  have hunion := PMF.toOuterMeasure_toReal_le_card_mul (PMF.pi ν)
    (Finset.univ : Finset (Fin d × Fin ℓ_ks))
    (fun jr => {ω | ((B_lweks + 1 : ℕ) : ℝ) ≤ |(val (ω jr) : ℝ)|}) hcov
    (fun jr _ => pi_coord_subgaussian_tail val ν σ hsub B_lweks jr)
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _), ENNReal.coe_mul, ENNReal.coe_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (hunion.trans_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Depth-independent exponential bound on `gateCircuitErrorGame` under independent sub-Gaussian
`bk` and `ksk` error coefficients, valid for a single shared evaluation key reused across all
gates. -/
theorem succProbability_gateCircuitErrorGame_le_of_subgaussian {d q ℓ ℓ_ks n n_in n_out : ℕ}
    [NeZero d] [NeZero q] {Ω_bk Ω_ks : Type*} [Fintype Ω_bk] [MeasurableSpace Ω_bk]
    [MeasurableSingletonClass Ω_bk] [Finite Ω_ks] [MeasurableSpace Ω_ks]
    [MeasurableSingletonClass Ω_ks] (b_g b_ks B_init B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF (Fin n_in → ℤ))
    (val_bk : Ω_bk → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (ν : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_bk : ∀ k idx, HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ k idx).toMeasure)
    (hsub_ks : ∀ jr, HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (ν jr).toMeasure)
    (hq8 : 8 ∣ q) (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hmargin : 16 * d * max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * q * (1 + n) < d * q)
    (inputs : Fin n_in → Bool) (c : Circuit Boolean.signature n_in n_out) (δ_in : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_init : ℤ)} ≤ δ_in) :
    (gateCircuitErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val_bk μ)
        ((PMF.pi ν).map fun ω j r => val_ks (ω (j, r))) inputs c).succProbability ≤
      δ_in +
        (2 * n * ℓ * d : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))) +
        (d * ℓ_ks : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))) :=
  succProbability_gateCircuitErrorGame_le b_g b_ks B_init B_rgsw B_lweks sInLaw sRLWELaw inErrLaw
    _ _ hq8 hq_bg hq_ks hmargin inputs c δ_in _ _ hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ σ_bk B_rgsw hsub_bk)
    (kskErrLaw_tail_subgaussian_le val_ks ν σ_ks B_lweks hsub_ks)

/-! ### 2. Single-Gate Sub-Gaussian Failure Game -/

/-- Bootstrapped binary gate supported by `gateBootErrorGame`. -/
inductive BootBinGate where
  /-- Homomorphic logical AND. -/
  | and
  /-- Homomorphic logical OR. -/
  | or
  /-- Homomorphic logical XOR (`bootXor`). -/
  | xor
  deriving DecidableEq

/-- Plaintext Boolean semantics of a `BootBinGate`. -/
@[expose] def BootBinGate.eval : BootBinGate → Bool → Bool → Bool
  | .and, b₁, b₂ => b₁ && b₂
  | .or, b₁, b₂ => b₁ || b₂
  | .xor, b₁, b₂ => Bool.xor b₁ b₂

/-- Homomorphic evaluation of a `BootBinGate` using one `pbs` call via `bootInterpretation` or
`bootXor`. -/
@[expose] def BootBinGate.apply {d n q ℓ ℓ_ks : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) (ct₁ ct₂ : LWECiphertext n q) :
    BootBinGate → LWECiphertext n q
  | .and => bootInterpretation b_g b_ks ek .and ![ct₁, ct₂]
  | .or => bootInterpretation b_g b_ks ek .or ![ct₁, ct₂]
  | .xor => bootXor b_g b_ks ek ct₁ ct₂

/-- Uniform input-noise margin guard for `BootBinGate` (with `n` bounding `BitString.weight s`). -/
@[expose] def BootBinGate.marginOK (d q B n : ℕ) : BootBinGate → Prop
  | .and | .or => 16 * d * B + 2 * q * (1 + n) < d * q
  | .xor => 16 * d * B + q * (1 + n) < d * q

private def BootBinGate.affineInput {n q : ℕ} (ct₁ ct₂ : LWECiphertext n q) :
    BootBinGate → LWECiphertext n q
  | .and => shiftLWECt (-((q / 8 : ℕ) : ZMod q)) ⟨ct₁.mask + ct₂.mask, ct₁.body + ct₂.body⟩
  | .or => shiftLWECt ((q / 8 : ℕ) : ZMod q) ⟨ct₁.mask + ct₂.mask, ct₁.body + ct₂.body⟩
  | .xor => shiftLWECt ((2 * (q / 8) : ℕ) : ZMod q)
      ⟨2 • (ct₁.mask + ct₂.mask), 2 • (ct₁.body + ct₂.body)⟩

private theorem signLUT_modSwitch_eq {d n q : ℕ} [NeZero d] [NeZero q] (hq8 : 8 ∣ q)
    {s : Fin n → Bool} {ct : LWECiphertext n q} {k rad E : ℕ} {e : ℤ} {b : Bool}
    (hct : ct.phase (binarySecret q s) = (((k : ℤ) * (q / 8 : ℕ) + e : ℤ) : ZMod q))
    (he : |e| ≤ (E : ℤ))
    (hk : if b then rad ≤ k ∧ k + rad ≤ 4 else 4 + rad ≤ k ∧ k + rad ≤ 8)
    (hmargin : 8 * d * E + 2 * q * (1 + BitString.weight s) < rad * d * q) :
    signLUT d q ((lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s)) =
      (boolPhase q b : ZMod q) := by
  have hd : 0 < d := NeZero.pos d
  have hq : 0 < q := NeZero.pos q
  have : NeZero (2 * d) := ⟨by omega⟩
  obtain ⟨Δ, hΔ⟩ := hq8
  rw [show q / 8 = Δ by omega] at hct
  obtain ⟨μ, hμ_ph, hμ⟩ := phase_lweModSwitch_error_le hq (by omega : 0 < 2 * d) s ct _ hct
  rw [hμ_ph]
  have hwin : |4 * μ - (k : ℤ) * d| < (rad : ℤ) * d := by
    have hΔQ : (0 : ℚ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
    have hqQ : (q : ℚ) = 8 * Δ := by exact_mod_cast hΔ
    have hmQ : 8 * (d : ℚ) * E + 2 * q * (1 + (BitString.weight s : ℚ)) < rad * d * q := by
      exact_mod_cast hmargin
    have hkey : (Δ : ℚ) * (4 * μ - k * d) =
        4 * Δ * ((μ : ℚ) - (2 * d : ℕ) / q * (((k : ℤ) * (Δ : ℕ) + e : ℤ) : ℚ)) + d * e := by
      rw [hqQ]
      push_cast
      field_simp
      ring
    obtain ⟨hμl, hμu⟩ := abs_le.mp hμ
    obtain ⟨hel, heu⟩ := abs_le.mp (show |(e : ℚ)| ≤ E by exact_mod_cast he)
    rw [hqQ] at hmQ
    have h₁ := mul_le_mul_of_nonneg_left hμl hΔQ.le
    have h₂ := mul_le_mul_of_nonneg_left hμu hΔQ.le
    have h₃ := mul_le_mul_of_nonneg_left hel (Nat.cast_nonneg (α := ℚ) d)
    have h₄ := mul_le_mul_of_nonneg_left heu (Nat.cast_nonneg (α := ℚ) d)
    have hQ : |(4 * μ - k * d : ℚ)| < rad * d := abs_lt.mpr
      ⟨lt_of_mul_lt_mul_left (by linarith) hΔQ.le, lt_of_mul_lt_mul_left (by linarith) hΔQ.le⟩
    exact_mod_cast hQ
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hwin
  have hk8 : rad ≤ k ∧ k + rad ≤ 8 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;> omega
  have hval : (((μ : ZMod (2 * d)).val : ℕ) : ℤ) = μ := by
    have : rad * d ≤ k * d := Nat.mul_le_mul_right d hk8.1
    have : k * d + rad * d ≤ 8 * d := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d hk8.2
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  cases b with
  | true =>
    have : k * d + rad * d ≤ 4 * d := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d hk.2
    simp only [signLUT, show (μ : ZMod (2 * d)).val < d by omega, ↓reduceIte, boolPhase,
      Int.cast_natCast]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    have : 4 * d + rad * d ≤ k * d := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d hk.1
    simp only [signLUT, show ¬ (μ : ZMod (2 * d)).val < d by omega, ↓reduceIte, boolPhase,
      Bool.false_eq_true, Int.cast_neg, Int.cast_natCast]

private theorem signLUT_modSwitch_affine {d n q B : ℕ} [NeZero d] [NeZero q] (hq8 : 8 ∣ q)
    {s : Fin n → Bool} {f : Bool → Bool → Bool} {scale rad : ℕ} {off : ℤ} {offset : ZMod q}
    (hoff : offset = (off : ZMod q) * ((q / 8 : ℕ) : ZMod q))
    (hf : ∀ b₁ b₂ : Bool,
      let k := (((scale : ℤ) * ((if b₁ then 1 else -1) + (if b₂ then 1 else -1)) + off) % 8).toNat
      if f b₁ b₂ then rad ≤ k ∧ k + rad ≤ 4 else 4 + rad ≤ k ∧ k + rad ≤ 8)
    (hmargin : 8 * d * (2 * scale * B) + 2 * q * (1 + BitString.weight s) < rad * d * q)
    {ct₁ ct₂ : LWECiphertext n q} {b₁ b₂ : Bool} {e₁ e₂ : ℤ}
    (hp₁ : ct₁.phase (binarySecret q s) = ((boolPhase q b₁ + e₁ : ℤ) : ZMod q))
    (hp₂ : ct₂.phase (binarySecret q s) = ((boolPhase q b₂ + e₂ : ℤ) : ZMod q))
    (he₁ : |e₁| ≤ B) (he₂ : |e₂| ≤ B) :
    signLUT d q ((lweModSwitch (2 * d)
        (shiftLWECt offset ⟨scale • (ct₁.mask + ct₂.mask), scale • (ct₁.body + ct₂.body)⟩)).phase
        (binarySecret (2 * d) s)) = (boolPhase q (f b₁ b₂) : ZMod q) := by
  have hk := hf b₁ b₂
  dsimp only at hk
  set c : ℤ := (scale : ℤ) * ((if b₁ then 1 else -1) + (if b₂ then 1 else -1)) + off with hc
  have h8 : (8 : ZMod q) * ((q / 8 : ℕ) : ZMod q) = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' hq8, ZMod.natCast_self]
  have hb_cast (x : Bool) : (boolPhase q x : ZMod q) =
      ((if x then (1 : ℤ) else -1 : ℤ) : ZMod q) * ((q / 8 : ℕ) : ZMod q) := by
    cases x <;> simp only [boolPhase, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, neg_one_mul, one_mul]
  have hdiff : (scale : ZMod q) * (((if b₁ then (1 : ℤ) else -1 : ℤ) : ZMod q) +
      ((if b₂ then (1 : ℤ) else -1 : ℤ) : ZMod q)) + (off : ZMod q) =
      (((c % 8).toNat : ℕ) : ZMod q) + 8 * ((c / 8 : ℤ) : ZMod q) := by
    have heq := congrArg (Int.cast : ℤ → ZMod q)
      (show c = ((c % 8).toNat : ℤ) + 8 * (c / 8) by omega)
    simpa only [hc, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using heq
  refine signLUT_modSwitch_eq hq8 (k := (c % 8).toNat) (E := 2 * scale * B)
    (e := (scale : ℤ) * (e₁ + e₂)) ?_ ?_ hk hmargin
  · rw [phase_shiftLWECt, LWECiphertext.phase, smul_dotProduct, add_dotProduct, ← smul_sub,
      add_sub_add_comm, show ct₁.body - dotProduct ct₁.mask (binarySecret q s) =
        ((boolPhase q b₁ + e₁ : ℤ) : ZMod q) from hp₁,
      show ct₂.body - dotProduct ct₂.mask (binarySecret q s) =
        ((boolPhase q b₂ + e₂ : ℤ) : ZMod q) from hp₂, nsmul_eq_mul, hoff]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hb_cast]
    linear_combination ((q / 8 : ℕ) : ZMod q) * hdiff + ((c / 8 : ℤ) : ZMod q) * h8
  · rw [abs_mul, Int.abs_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [abs_add_le e₁ e₂, Int.natCast_nonneg scale]

private theorem decodeBool_bootBinGate_of_noise {d q ℓ ℓ_ks n B_in B_br B_ks : ℕ}
    [NeZero d] [NeZero q] {Ω_bk Ω_ks : Type*} (b_g b_ks : ℕ) (hq8 : 8 ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (op : BootBinGate) (hmargin : op.marginOK d q B_in n) (hdec : B_br + B_ks < q / 8)
    (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d) (a₁ a₂ : Fin n → ZMod q)
    (b₁ b₂ : Bool) (e₁ e₂ : ℤ) (he₁ : |e₁| ≤ B_in) (he₂ : |e₂| ≤ B_in)
    (a₀ a₁_bk : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val_bk : Ω_bk → ℤ)
    (ω : Fin n → RGSWCoeffIdx d ℓ → Ω_bk)
    (a_ksk : Fin d → Fin ℓ_ks → Fin n → ZMod q) (val_ks : Ω_ks → ℤ)
    (ξ : Fin d × Fin ℓ_ks → Ω_ks) :
    let ct₁ := lweEncrypt (binarySecret q s_in) a₁ (boolPhase q b₁ + e₁ : ℤ)
    let ct₂ := lweEncrypt (binarySecret q s_in) a₂ (boolPhase q b₂ + e₂ : ℤ)
    let ct_ms := lweModSwitch (2 * d) (op.affineInput ct₁ ct₂)
    let bk := bkOfCoeffSample b_g S s_in a₀ a₁_bk val_bk ω
    |(blindRotateNoiseOfSample b_g S s_in a₀ a₁_bk val_bk ct_ms.mask ct_ms.body
      (testPoly (signLUT d q)) ω).coeffs 0| ≤ B_br →
    |lweKSNoise b_ks (sampleExtract (blindRotate b_g bk ct_ms.mask ct_ms.body
      (testPoly (signLUT d q)))).mask (fun j r => val_ks (ξ (j, r)))| ≤ B_ks →
    decodeBool q s_in (op.apply b_g b_ks ⟨bk, ⟨fun j r => lweEncrypt (binarySecret q s_in)
      (a_ksk j r) (2 ^ (r.val * b_ks) * S.coeffs j + (val_ks (ξ (j, r)) : ZMod q))⟩⟩
      ct₁ ct₂) = op.eval b₁ b₂ := by
  intro ct₁ ct₂ ct_ms bk hbr hks
  have hwt : BitString.weight s_in ≤ n := by
    simpa only [BitString.weight, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i => s_in i = true)
  have hsign : signLUT d q (ct_ms.phase (binarySecret (2 * d) s_in)) =
      (boolPhase q (op.eval b₁ b₂) : ZMod q) := by
    cases op with
    | and =>
      simpa only [ct_ms, BootBinGate.affineInput, BootBinGate.eval, one_smul] using
        signLUT_modSwitch_affine hq8 (f := (· && ·)) (scale := 1) (rad := 1) (off := -1)
          (offset := -((q / 8 : ℕ) : ZMod q)) (by simp) (by decide)
          (by unfold BootBinGate.marginOK at hmargin
              linarith [Nat.mul_le_mul_left (2 * q) (Nat.add_le_add_left hwt 1)])
          (phase_lweEncrypt _ _ _) (phase_lweEncrypt _ _ _) he₁ he₂
    | or =>
      simpa only [ct_ms, BootBinGate.affineInput, BootBinGate.eval, one_smul] using
        signLUT_modSwitch_affine hq8 (f := (· || ·)) (scale := 1) (rad := 1) (off := 1)
          (offset := ((q / 8 : ℕ) : ZMod q)) (by simp) (by decide)
          (by unfold BootBinGate.marginOK at hmargin
              linarith [Nat.mul_le_mul_left (2 * q) (Nat.add_le_add_left hwt 1)])
          (phase_lweEncrypt _ _ _) (phase_lweEncrypt _ _ _) he₁ he₂
    | xor =>
      exact signLUT_modSwitch_affine hq8 (f := Bool.xor) (scale := 2) (rad := 2) (off := 2)
        (offset := ((2 * (q / 8) : ℕ) : ZMod q)) (by simp) (by decide)
        (by unfold BootBinGate.marginOK at hmargin
            linarith [Nat.mul_le_mul_left (2 * q) (Nat.add_le_add_left hwt 1)])
        (phase_lweEncrypt _ _ _) (phase_lweEncrypt _ _ _) he₁ he₂
  have happ : op.apply b_g b_ks ⟨bk, ⟨fun j r => lweEncrypt (binarySecret q s_in) (a_ksk j r)
        (2 ^ (r.val * b_ks) * S.coeffs j + (val_ks (ξ (j, r)) : ZMod q))⟩⟩ ct₁ ct₂ =
      pbs b_g b_ks bk ⟨fun j r => lweEncrypt (binarySecret q s_in) (a_ksk j r)
        (2 ^ (r.val * b_ks) * S.coeffs j + (val_ks (ξ (j, r)) : ZMod q))⟩
        (signLUT d q) (op.affineInput ct₁ ct₂) := by
    cases op <;> rfl
  have hbr_ph := phase_blindRotate_testPoly_coeff0_eq b_g hq_bg S s_in bk
    (fun k => rgswErrPoly₀ val_bk (ω k)) (fun k => rgswErrPoly₁ val_bk (ω k))
    (fun i => isRGSW_rgswEncrypt b_g S _ (a₀ i) (a₁_bk i) _ _) ct_ms.mask ct_ms.body
    (signLUT d q) isNegacyclicLUT_signLUT
  have hks_ph := phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs
    ⟨fun j r => lweEncrypt (binarySecret q s_in) (a_ksk j r)
      (2 ^ (r.val * b_ks) * S.coeffs j + (val_ks (ξ (j, r)) : ZMod q))⟩
    (fun j r => val_ks (ξ (j, r))) (fun _ _ => phase_lweEncrypt _ _ _)
    (sampleExtract (blindRotate b_g bk ct_ms.mask ct_ms.body (testPoly (signLUT d q))))
  set e_br0 := (blindRotateNoiseOfSample b_g S s_in a₀ a₁_bk val_bk ct_ms.mask ct_ms.body
    (testPoly (signLUT d q)) ω).coeffs 0
  set e_ks := lweKSNoise b_ks (sampleExtract (blindRotate b_g bk ct_ms.mask ct_ms.body
    (testPoly (signLUT d q)))).mask (fun j r => val_ks (ξ (j, r)))
  refine decodeBool_of_encryptsBool hdec ⟨e_br0 - e_ks, ?_, ?_⟩
  · rw [happ, pbs_eq, hks_ph, phase_sampleExtract, hbr_ph]
    change signLUT d q (ct_ms.phase (binarySecret (2 * d) s_in)) + _ - _ = _
    rw [hsign, coeffs_mapPoly, Int.coe_castRingHom, Int.cast_add, Int.cast_sub]
    dsimp only [e_br0, blindRotateNoiseOfSample, bk]
    ring
  · exact (abs_sub _ _).trans (by exact_mod_cast add_le_add hbr hks)

/-- Single-gate decryption-failure game: samples `(s_in, S)`, two fresh LWE encryptions of
`(b₁, b₂)` with noises `(inErrLaw₁, inErrLaw₂)`, and an independent evaluation key `ek` via
`tfheEvalKeyLaw`, applies `op`, and outputs `true` iff `decodeBool` disagrees with
`op.eval b₁ b₂`. -/
@[expose] noncomputable def gateBootErrorGame {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw₁ inErrLaw₂ : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (op : BootBinGate) (b₁ b₂ : Bool) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a₁ ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e₁ ← inErrLaw₁
  let a₂ ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e₂ ← inErrLaw₂
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let ct₁ := lweEncrypt (binarySecret q s_in) a₁ ((boolPhase q b₁ + e₁ : ℤ) : ZMod q)
  let ct₂ := lweEncrypt (binarySecret q s_in) a₂ ((boolPhase q b₂ + e₂ : ℤ) : ZMod q)
  pure (decide (decodeBool q s_in (op.apply b_g b_ks ek ct₁ ct₂) ≠ op.eval b₁ b₂))

private theorem toOuterMeasure_not_abs_le_toNNReal {α : Type*} (p : PMF α) (f : α → ℤ)
    (B : ℕ) {c : ℝ}
    (h : (p.toOuterMeasure {x | ((B + 1 : ℕ) : ℝ) ≤ |(f x : ℝ)|}).toReal ≤ c) :
    p.toOuterMeasure {x | ¬ |f x| ≤ (B : ℤ)} ≤ Real.toNNReal c := by
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (p.toOuterMeasure.mono fun x hx => ?_)).trans h)
  have hgt : ¬ |f x| ≤ (B : ℤ) := hx
  exact_mod_cast (show ((B + 1 : ℕ) : ℤ) ≤ |f x| by omega)

/-- Tighter single-gate sub-Gaussian failure bound: because the two fresh inputs are independent of
`(bk, ksk)`, applies `blindRotateNoise_subgaussian_coeff_le` and `lweKSNoise_subgaussian_tail_le`
directly under `B_br + B_ks < q / 8`. -/
theorem succProbability_gateBootErrorGame_le_of_subgaussian {d q ℓ ℓ_ks n : ℕ}
    [NeZero d] [NeZero q] {Ω_bk Ω_ks : Type*} [Fintype Ω_bk] [MeasurableSpace Ω_bk]
    [MeasurableSingletonClass Ω_bk] [Finite Ω_ks] [MeasurableSpace Ω_ks]
    [MeasurableSingletonClass Ω_ks] (b_g b_ks B_in B_br B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw₁ inErrLaw₂ : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (ν : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_bk : ∀ k idx, HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ k idx).toMeasure)
    (hsub_ks : ∀ jr, HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (ν jr).toMeasure)
    (hq8 : 8 ∣ q) (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (op : BootBinGate) (hmargin : op.marginOK d q B_in n) (hdec : B_br + B_ks < q / 8)
    (b₁ b₂ : Bool) (δ_in₁ δ_in₂ : ℝ≥0)
    (hin₁ : inErrLaw₁.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in₁)
    (hin₂ : inErrLaw₂.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in₂) :
    (gateBootErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw₁ inErrLaw₂ (bkErrLawOfCoeff val_bk μ)
        ((PMF.pi ν).map fun ω j r => val_ks (ω (j, r))) op b₁ b₂).succProbability ≤
      δ_in₁ + δ_in₂ +
        Real.toNNReal (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 /
          (2 * blindRotateVarianceBound n d b_g ℓ σ_bk))) +
        Real.toNNReal (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 /
          (2 * (d * ℓ_ks * ((2 ^ b_ks - 1 : ℕ) : ℝ) ^ 2 * (σ_ks : ℝ) ^ 2)))) := by
  let δ_br : ℝ≥0 := Real.toNNReal (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 /
    (2 * blindRotateVarianceBound n d b_g ℓ σ_bk)))
  let δ_ks : ℝ≥0 := Real.toNNReal (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 /
    (2 * (d * ℓ_ks * ((2 ^ b_ks - 1 : ℕ) : ℝ) ^ 2 * (σ_ks : ℝ) ^ 2))))
  have houter : (gateBootErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw₁ inErrLaw₂
      (bkErrLawOfCoeff val_bk μ) ((PMF.pi ν).map fun ω j r => val_ks (ω (j, r)))
      op b₁ b₂).toOuterMeasure {true} ≤ (δ_in₁ : ℝ≥0∞) + δ_in₂ + δ_br + δ_ks := by
    simp only [gateBootErrorGame, tfheEvalKeyLaw, bkLaw, lweKskLaw, bkErrLawOfCoeff, pmf_norm]
    refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw₁ _ _ {true} ((δ_in₂ : ℝ≥0∞) + δ_br + δ_ks)
        fun e₁ _ he₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw₂ _ _ {true} ((δ_br : ℝ≥0∞) + δ_ks)
        fun e₂ _ he₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₀ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁_bk => ?_).trans
        (by rw [add_assoc]; gcongr)).trans
        (by rw [add_assoc, add_assoc, add_assoc]; gcongr)
    set ct₁ := lweEncrypt (binarySecret q s_in) a₁ (boolPhase q b₁ + e₁ : ℤ)
    set ct₂ := lweEncrypt (binarySecret q s_in) a₂ (boolPhase q b₂ + e₂ : ℤ)
    set ct_ms := lweModSwitch (2 * d) (op.affineInput ct₁ ct₂)
    have hbr_tail := toOuterMeasure_not_abs_le_toNNReal (bkCoeffProductLaw μ)
      (fun ω => (blindRotateNoiseOfSample b_g S s_in a₀ a₁_bk val_bk ct_ms.mask ct_ms.body
        (testPoly (signLUT d q)) ω).coeffs 0) B_br
      (blindRotateNoise_subgaussian_coeff_le b_g S s_in a₀ a₁_bk val_bk μ σ_bk hsub_bk
        ct_ms.mask ct_ms.body (testPoly (signLUT d q)) _ (Nat.cast_nonneg _) 0)
    refine (PMF.toOuterMeasure_bind_le_add (bkCoeffProductLaw μ) _ _ {true} (δ_ks : ℝ≥0∞)
      fun ω _ hω => PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk => ?_).trans
      (add_le_add hbr_tail le_rfl)
    set mask_ext := (sampleExtract (blindRotate b_g
      (bkOfCoeffSample b_g S s_in a₀ a₁_bk val_bk ω) ct_ms.mask ct_ms.body
      (testPoly (signLUT d q)))).mask
    have hks_tail := toOuterMeasure_not_abs_le_toNNReal (PMF.pi ν)
      (fun ξ => lweKSNoise b_ks mask_ext (fun j r => val_ks (ξ (j, r)))) B_ks
      (lweKSNoise_subgaussian_tail_le b_ks mask_ext val_ks ν σ_ks hsub_ks _ (Nat.cast_nonneg _))
    refine (PMF.toOuterMeasure_bind_le_add (PMF.pi ν) _ _ {true} 0 fun ξ _ hξ => ?_).trans
      (by simpa only [add_zero] using hks_tail)
    have hok : decodeBool q s_in (op.apply b_g b_ks
        ⟨fun i => rgswEncrypt b_g S (if s_in i = true then 1 else 0) (a₀ i) (a₁_bk i)
            (rgswErrPoly₀ val_bk (ω i)) (rgswErrPoly₁ val_bk (ω i)),
          ⟨fun j r => lweEncrypt (binarySecret q s_in) (a_ksk j r)
            (2 ^ (r.val * b_ks) * S.coeffs j + (val_ks (ξ (j, r)) : ZMod q))⟩⟩
        ct₁ ct₂) = op.eval b₁ b₂ :=
      decodeBool_bootBinGate_of_noise b_g b_ks hq8 hq_bg hq_ks op hmargin hdec s_in S
        a₁ a₂ b₁ b₂ e₁ e₂ (not_not.mp he₁) (not_not.mp he₂) a₀ a₁_bk val_bk ω a_ksk val_ks ξ
        (not_not.mp hω) (not_not.mp hξ)
    change (PMF.pure (decide (_ ≠ _))).toOuterMeasure {true} ≤ 0
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      ne_eq, hok, not_true_eq_false, ↓reduceIte, le_rfl]
  have hmem : (gateBootErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw₁ inErrLaw₂
      (bkErrLawOfCoeff val_bk μ) ((PMF.pi ν).map fun ω j r => val_ks (ω (j, r)))
      op b₁ b₂) true ≤ ((δ_in₁ + δ_in₂ + δ_br + δ_ks : ℝ≥0) : ℝ≥0∞) := by
    simpa only [PMF.toOuterMeasure_apply_singleton, ENNReal.coe_add] using houter
  ennreal_to_nnreal [Game.succProbability] using hmem

/-! ### 3. Checked Negative and Non-Vacuity Witnesses -/

private theorem uniform_bind_subsingleton {α β : Type*} [Fintype α] [Nonempty α] [Subsingleton α]
    (a : α) (f : α → PMF β) : (PMF.uniformOfFintype α).bind f = f a := by
  have : f = fun _ => f a := funext fun x => congrArg f (Subsingleton.elim x a)
  rw [this, PMF.bind_const]

-- Checked negative witness for `gateCircuitErrorGame`: at `d = 2, n = 0, q = 16, n_in = n_out = 1`,
-- point-mass noise `e_in = ![4]` (exceeding `q / 8 = 2`) on `inputs = ![false]` with the identity
-- circuit forces `decodeBool` to output `true ≠ false`, so the game equals `PMF.pure true`.
private example :
    let idCirc : Circuit Boolean.signature 1 1 := ⟨Program.empty, fun _ => Wire.input 0⟩
    gateCircuitErrorGame (d := 2) (q := 16) (ℓ := 1) (ℓ_ks := 1) (n := 0) 4 4
      (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure ![4])
      (PMF.pure (Fin.elim0, Fin.elim0)) (PMF.pure 0) ![false] idCirc = PMF.pure true := by
  simp only [gateCircuitErrorGame, tfheEvalKeyLaw, bkLaw, lweKskLaw, pmf_norm,
    uniform_bind_subsingleton (fun _ : Fin 1 => (Fin.elim0 : Fin 0 → ZMod 16)),
    uniform_bind_subsingleton (Fin.elim0 : Fin 0 → Fin 1 → Negacyclic (ZMod 16) 2),
    uniform_bind_subsingleton (fun (_ : Fin 2) (_ : Fin 1) => (Fin.elim0 : Fin 0 → ZMod 16))]
  congr 1

-- Checked negative witness for `gateBootErrorGame`: at `d = 2, n = 0, q = 16, b_g = b_ks = 4`,
-- `ℓ = ℓ_ks = 1`, `.and` on `(true, true)` with point-mass noise `e₁ = e₂ = 4` flips the gate
-- output to `false ≠ true`, so the game equals `PMF.pure true`.
private example :
    gateBootErrorGame (d := 2) (q := 16) (ℓ := 1) (ℓ_ks := 1) (n := 0) 4 4
      (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 4) (PMF.pure 4)
      (PMF.pure (Fin.elim0, Fin.elim0)) (PMF.pure 0) .and true true = PMF.pure true := by
  simp only [gateBootErrorGame, tfheEvalKeyLaw, bkLaw, lweKskLaw, pmf_norm,
    uniform_bind_subsingleton (Fin.elim0 : Fin 0 → ZMod 16),
    uniform_bind_subsingleton (Fin.elim0 : Fin 0 → Fin 1 → Negacyclic (ZMod 16) 2),
    uniform_bind_subsingleton (fun (_ : Fin 2) (_ : Fin 1) => (Fin.elim0 : Fin 0 → ZMod 16))]
  congr 1
  set bk : Fin 0 → RGSWCiphertext 2 16 1 := fun i =>
    rgswEncrypt 4 0 (if i.elim0 = true then 1 else 0) i.elim0 i.elim0 i.elim0 i.elim0
  set ksk : LWEKeySwitchKey 2 0 16 1 := ⟨fun j r =>
    lweEncrypt (binarySecret 16 Fin.elim0) Fin.elim0
      (2 ^ (r.val * 4) * (0 : Negacyclic (ZMod 16) 2).coeffs j +
        ((0 : Fin 2 → Fin 1 → ℤ) j r : ZMod 16))⟩
  set ct := lweEncrypt (binarySecret 16 Fin.elim0) Fin.elim0
    ((boolPhase 16 true + 4 : ℤ) : ZMod 16)
  set ct_in := shiftLWECt (-((16 / 8 : ℕ) : ZMod 16)) ⟨ct.mask + ct.mask, ct.body + ct.body⟩
  obtain ⟨μ, e_out, -, hμ, hph, he_out⟩ := phase_pbs (ℓ := 1) (ℓ_ks := 1) 4 4 0 0
    (by decide) (by decide) (0 : Negacyclic (ZMod 16) 2) Fin.elim0 bk Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    ksk (0 : Fin 2 → Fin 1 → ℤ) (fun _ _ => phase_lweEncrypt _ _ _) (fun _ _ => by simp)
    (signLUT 2 16) isNegacyclicLUT_signLUT ct_in (10 : ℤ)
    (by simp only [ct_in, ct, LWECiphertext.phase, shiftLWECt, lweEncrypt, boolPhase]; decide)
  have he0 : e_out = 0 := by simpa [pbsNoiseBound] using he_out
  have hμ_set : μ = 2 ∨ μ = 3 := by
    have hwt : BitString.weight (Fin.elim0 : Fin 0 → Bool) = 0 := rfl
    rw [hwt] at hμ
    obtain ⟨h1, h2⟩ := abs_le.mp hμ
    have h1' : (2 : ℤ) ≤ μ := by exact_mod_cast (by norm_num at h1; linarith : (2 : ℚ) ≤ μ)
    have h2' : μ ≤ 3 := by exact_mod_cast (by norm_num at h2; linarith : (μ : ℚ) ≤ 3)
    omega
  have hsign : signLUT 2 16 (μ : ZMod 4) = -2 := by rcases hμ_set with rfl | rfl <;> decide
  simp only [BootBinGate.apply, bootInterpretation, BootBinGate.eval, decodeBool, Bool.and_self,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change decide (decide (((pbs 4 4 bk ksk (signLUT 2 16) ct_in).phase
    (binarySecret 16 Fin.elim0)).val < 16 / 2) ≠ true) = true
  rw [hph, hsign, he0, Int.cast_zero, add_zero]
  decide

-- Non-vacuity witness: a fair `±1` coin is sub-Gaussian with proxy `1 ^ 2` (via Hoeffding's lemma),
-- and the concrete parameters `n = 1, d = 16, q = 2 ^ 32, b_g = b_ks = 1, ℓ = ℓ_ks = 32` satisfy
-- `8 ∣ q`, gadget coverage, both circuit (`B_init = 1, B_rgsw = B_lweks = 10`) and single-gate
-- (`B_in = 1, B_br = B_ks = 1000`) margin guards, with both exponential failure bounds strictly
-- below `1`.
private example :
    let q := 2 ^ 32
    let val : Bool → ℤ := fun x => if x then 1 else -1
    let expBk := 2 * Real.exp (-((10 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    let expBr := 2 * Real.exp (-((1000 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * blindRotateVarianceBound 1 16 1 32 1))
    HasSubgaussianMGF (fun x : Bool => (val x : ℝ)) (1 ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure ∧
      8 ∣ q ∧ q ≤ 2 ^ (32 * 1) ∧
      16 * 16 * max 1 (pbsNoiseBound 1 16 1 32 10 1 32 10) + 2 * q * (1 + 1) < 16 * q ∧
      BootBinGate.and.marginOK 16 q 1 1 ∧ BootBinGate.xor.marginOK 16 q 1 1 ∧
      1000 + 1000 < q / 8 ∧
      ((2 * 1 * 32 * 16 : ℕ) : ℝ) * expBk + ((16 * 32 : ℕ) : ℝ) * expBk < 1 ∧
      expBr + 2 * Real.exp (-((1000 + 1 : ℕ) : ℝ) ^ 2 /
        (2 * (16 * 32 * ((2 ^ 1 - 1 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2))) < 1 := by
  have hsg : HasSubgaussianMGF (fun x : Bool => ((if x then 1 else -1 : ℤ) : ℝ)) (1 ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
      (X := fun x : Bool => ((if x then 1 else -1 : ℤ) : ℝ))
      (μ := (PMF.uniformOfFintype Bool).toMeasure) (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun x => by cases x <;> norm_num) (by
        rw [PMF.integral_eq_sum]
        simp [PMF.uniformOfFintype_apply])
    rwa [show ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 ^ 2 from NNReal.eq (by norm_num)] at h
  have hexp10 : (3 : ℝ) ^ 10 ≤ Real.exp 20 := by
    calc (3 : ℝ) ^ 10 ≤ (Real.exp 2) ^ 10 :=
          pow_le_pow_left₀ (by norm_num)
            (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]) 10
      _ = Real.exp 20 := by rw [← Real.exp_natCast_mul]; norm_num
  have hexpBk : 2 * Real.exp (-((10 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤
      2 * (Real.exp 20)⁻¹ := by
    rw [← Real.exp_neg]
    gcongr
    norm_num
  have hexpBr : 2 * Real.exp (-((1000 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * blindRotateVarianceBound 1 16 1 32 1)) ≤ 2 * (Real.exp 20)⁻¹ := by
    rw [← Real.exp_neg]
    gcongr
    norm_num [blindRotateVarianceBound, rgswExtVarianceBound]
  have hexpKs : 2 * Real.exp (-((1000 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * (16 * 32 * ((2 ^ 1 - 1 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2))) ≤ 2 * (Real.exp 20)⁻¹ := by
    rw [← Real.exp_neg]
    gcongr
    norm_num
  have hinv : (Real.exp 20)⁻¹ ≤ 1 / (3 : ℝ) ^ 10 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hexp10
  exact ⟨hsg, by norm_num, by norm_num, by norm_num [pbsNoiseBound],
    by norm_num [BootBinGate.marginOK], by norm_num [BootBinGate.marginOK], by norm_num,
    by nlinarith, by nlinarith⟩

end Cslib.Crypto.RLWE.TFHE
