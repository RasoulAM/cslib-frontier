/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Sub-Gaussian Bounds and Exact Noise-Shift Failure for Leveled BFV

Extends `Cslib.Crypto.RLWE.BFV.circuitDecodeErrorGame`,
`Cslib.Crypto.RLWE.BFV.toOuterMeasure_circuitDecodeErrorGame_le`, and the guarded
`Cslib.Crypto.RLWE.BFV.succProbability_circuitDecodeErrorGame_le` from
`CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` with independent sub-Gaussian
coefficient bounds and exact `= 1` noise-shift failure (background: [Brakerski2012],
[FanVercauteren2012], [Hoeffding1963], [Vershynin2018]):

1. **Sub-Gaussian specialization** (`succProbability_circuitDecodeErrorGame_le_of_subgaussian`):
   bounds the secret, input-error, relinearization-key-error, and automorphism-key-error tails
   via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`, `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`,
   and `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le`.
2. **Exact `= 1` noise-shift failure** (`succProbability_circuitDecodeErrorGame_noiseShift_eq_one`):
   when `inputs'` disagrees with `inputs` at some output `j₀` satisfying the decryption guard and
   `δ_e : Fin n → Negacyclic ℤ d` shifts each input's phase modulo `q` by
   `delta q t • (plainLift (inputs' idx) - plainLift (inputs idx))`, every supported run with
   bounded secret, key errors, and residual input noise `v_in idx - δ_e idx` decrypts output `j₀`
   to `c.eval (plainInterpretation auts) inputs' j₀ ≠ c.eval (plainInterpretation auts) inputs j₀`,
   giving failure probability `1`.

## Scope

* All theorems apply directly to `Cslib.Crypto.RLWE.BFV.circuitDecodeErrorGame` from
  `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean`; no duplicate game definition or
  peeling helper is introduced. Complements
  `CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledNoise.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledNoise.lean`.
* Sub-Gaussian bounds impose no positivity side condition on `σ_s, σ_in, σ_rlk, σ_aut : ℝ≥0`.
  At `σ = 0`, Lean's division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`,
  giving a valid trivial upper bound matching `HasSubgaussianMGF`.
* Security reductions, RNS variants, bootstrapping, and public-key encryption are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_circuitDecodeErrorGame_le_of_subgaussian`: independent
  sub-Gaussian tail specialization of `BFV.succProbability_circuitDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.BFV.succProbability_circuitDecodeErrorGame_noiseShift_eq_one`: exact `= 1`
  failure probability under a modularly congruent `delta q t`-scaled input-error shift.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Sub-Gaussian Specialization and Exact Noise-Shift Failure -/

/-- Independent sub-Gaussian specialization of `BFV.succProbability_circuitDecodeErrorGame_le`:
when the secret, input-error, relinearization-key-error, and automorphism-key-error laws are
independent sub-Gaussian coefficient laws with variance proxies
`σ_s ^ 2, σ_in ^ 2, σ_rlk ^ 2, σ_aut ^ 2`, failure probability is at most the sum of their
entrywise `ℓ_∞` exponential tails (with no positivity assumption on the proxies). -/
theorem succProbability_circuitDecodeErrorGame_le_of_subgaussian
    {d t m q n o B_in : ℕ} [NeZero t] [NeZero q]
    {Ω_s Ω_in Ω_rlk Ω_aut : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_aut]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_aut] [MeasurableSingletonClass Ω_aut]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_in : Fin n × Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin P.ksLen × Fin d → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (μ_aut : (Fin m × Fin P.ksLen) × Fin d → PMF Ω_aut) (val_aut : Ω_aut → ℤ) (σ_aut : ℝ≥0)
    (hsub_s : o ≠ 0 → t ≠ 1 → ∀ i : Fin d,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : o ≠ 0 → t ≠ 1 → ∀ p : Fin n × Fin d,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in p).toMeasure)
    (hsub_rlk : o ≠ 0 → t ≠ 1 → ∀ p : Fin P.ksLen × Fin d,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk p).toMeasure)
    (hsub_aut : o ≠ 0 → t ≠ 1 → ∀ p : (Fin m × Fin P.ksLen) × Fin d,
      HasSubgaussianMGF (fun x => (val_aut x : ℝ)) (σ_aut ^ 2) (μ_aut p).toMeasure)
    (inputs : Fin n → Negacyclic (ZMod t) d) (c : Circuit (circuitSignature d t m) n o)
    (hdec : o ≠ 0 → d ≠ 0 → t ≠ 1 →
      ∀ j, 2 * (t * c.eval (noiseInterpretation P) (fun _ => B_in) j + (q % t) * (t - 1)) < q) :
    (circuitDecodeErrorGame P auts
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω idx =>
        Negacyclic.ofCoeffs fun i => val_in (ω (idx, i)))
      ((Probability.PMF.pi μ_rlk).map fun ω r =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω (r, i)))
      ((Probability.PMF.pi μ_aut).map fun ω j r =>
        Negacyclic.ofCoeffs fun i => val_aut (ω ((j, r), i)))
      inputs c).succProbability ≤
      if o ≠ 0 ∧ t ≠ 1 then
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((P.secretBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal (((P.ksLen * d : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        Real.toNNReal (((m * P.ksLen * d : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_aut : ℝ) ^ 2))))
      else 0 := by
  have hle := succProbability_circuitDecodeErrorGame_le P auts _ _ _ _ inputs c
    (fun _ => B_in) hdec
    (Real.toNNReal ((d : ℝ) *
      (2 * Real.exp (-((P.secretBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))))
    (Real.toNNReal (((n * d : ℕ) : ℝ) *
      (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))))
    (Real.toNNReal (((P.ksLen * d : ℕ) : ℝ) *
      (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))))
    (Real.toNNReal (((m * P.ksLen * d : ℕ) : ℝ) *
      (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_aut : ℝ) ^ 2)))))
    (fun ho _ ht1 => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s P.secretBd (hsub_s ho ht1))
    (fun ho _ ht1 _ => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in ho ht1))
    (fun ho _ ht1 => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_rlk val_rlk σ_rlk P.kskBd (hsub_rlk ho ht1))
    (fun ho _ ht1 _ => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_aut val_aut σ_aut P.kskBd (hsub_aut ho ht1))
  by_cases ho : o = 0
  · subst ho
    simpa only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] using hle
  by_cases ht1 : t = 1
  · subst ht1
    simpa only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] using hle
  refine hle.trans_eq ?_
  by_cases hd : d = 0
  · subst hd
    simp [ho, ht1]
  · simp only [ho, hd, ht1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm]

/-- Exact `= 1` noise-shift failure for `circuitDecodeErrorGame`: if `inputs'` differs from
`inputs` at output `j₀`, `δ_e idx` shifts each input's phase modulo `q` by
`delta q t • (plainLift (inputs' idx) - plainLift (inputs idx))`, output `j₀` passes the
decryption guard (which derives `[NeZero q]`), and the secret, key errors, and residual input noise
`v_in idx - δ_e idx` lie within their bounds with probability `1`, then `circuitDecodeErrorGame`
fails with probability `1`. -/
theorem succProbability_circuitDecodeErrorGame_noiseShift_eq_one {d t m q n o : ℕ} [NeZero t]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin P.ksLen → Negacyclic ℤ d))
    (autErrLaw : PMF (Fin m → Fin P.ksLen → Negacyclic ℤ d))
    (inputs inputs' : Fin n → Negacyclic (ZMod t) d) (δ_e : Fin n → Negacyclic ℤ d)
    (hshift : ∀ idx : Fin n, castPoly (q := q) (δ_e idx) =
      castPoly (q := q) ((delta q t : ℤ) • (plainLift (inputs' idx) - plainLift (inputs idx))))
    (c : Circuit (circuitSignature d t m) n o) (B : Fin n → ℕ) (j₀ : Fin o)
    (hne : c.eval (plainInterpretation auts) inputs' j₀ ≠
      c.eval (plainInterpretation auts) inputs j₀)
    (hdec : 2 * (t * c.eval (noiseInterpretation P) B j₀ + (q % t) * (t - 1)) < q)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure
      {v | ¬ ∀ idx i, |(v idx - δ_e idx).coeffs i| ≤ (B idx : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ r i, |(e r).coeffs i| ≤ (P.kskBd : ℤ)} ≤ 0)
    (haut : m ≠ 0 → autErrLaw.toOuterMeasure
      {e | ¬ ∀ j r i, |(e j r).coeffs i| ≤ (P.kskBd : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (circuitDecodeErrorGame P auts secretLaw inErrLaw rlkErrLaw autErrLaw inputs c).succProbability
      = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_circuitDecodeErrorGame_le P auts secretLaw inErrLaw rlkErrLaw autErrLaw
    inputs c B δ_e {false} 0 0 0 0 hs (fun _ => hin) hrlk haut
    fun s a_in v_in a_rlk e_rlk a_aut e_aut hkeys hv => ?_).trans_eq (by simp)
  have hdec_eq : decrypt t (castPoly s) (c.eval (ctInterpretation P auts
      (kskEncrypt P.b (castPoly s) (castPoly s ^ 2) a_rlk e_rlk)
      (fun j => kskEncrypt P.b (castPoly s)
        (galoisAutomorph (auts j).val (auts j).property.1 (castPoly s)) (a_aut j) (e_aut j)))
      (fun idx => encrypt t (castPoly s) (a_in idx) (v_in idx) (inputs idx)) j₀) =
      c.eval (plainInterpretation auts) inputs' j₀ :=
    decrypt_circuit_eval P auts hkeys (inputs := inputs')
      (fun idx => ⟨v_in idx - δ_e idx, by
        rw [PhaseRel, phase_encrypt, map_add, map_add, map_sub, hshift idx, map_zsmul, map_zsmul,
          map_zsmul, map_sub, smul_sub]
        abel, hv idx⟩) c j₀ hdec
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  exact ⟨j₀, by rwa [hdec_eq]⟩

/-! ### 2. Closed Multi-Gate and Boundary Witnesses -/

private def lnWitParams : LeveledParams (2 ^ 20) where
  b := 5
  ksLen := 4
  kskBd := 5
  secretBd := 5
  hq_decomp := by decide

private def lnWitAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} :=
  fun _ => ⟨3, by decide, by decide⟩

-- Multi-gate circuit `(τ₃(x₀ * x₁ + x₀))` with two outputs: `x₀ * x₁ + x₀` and `τ₃(x₀ * x₁ + x₀)`.
private def lnWitCircuit : Circuit (circuitSignature 2 3 1) 2 2 :=
  ⟨((Program.empty.gate ⟨CircuitOp.arith .mul, ![Wire.input 0, Wire.input 1]⟩).gate
    ⟨CircuitOp.arith .add, ![Wire.gate 0, Wire.input 0]⟩).gate
    ⟨CircuitOp.automorph 0, ![Wire.gate 1]⟩, ![Wire.gate 1, Wire.gate 2]⟩

private def lnWitInputs : Fin 2 → Negacyclic (ZMod 3) 2 :=
  ![Negacyclic.ofCoeffs ![1, 1], Negacyclic.ofCoeffs ![1, 2]]

private def lnWitInputs' : Fin 2 → Negacyclic (ZMod 3) 2 :=
  ![Negacyclic.ofCoeffs ![1, 1], Negacyclic.ofCoeffs ![2, 2]]

private def lnWitCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem lnWit_mulNoise_le : mulNoise 2 3 (2 ^ 20) 5 4 5 5 5 5 ≤ 3000 := by
  dsimp only [mulNoise, tensorNoiseBound, scaledProdNoiseBound]
  rw [show (2 ^ 20 : ℕ) = 1048576 by norm_num]
  exact (Nat.add_le_add_right (Nat.floor_le_of_le (n := 512) (by norm_num)) _).trans (by norm_num)

private theorem lnWit_dec_guard (j : Fin 2) :
    2 * (3 * lnWitCircuit.eval (noiseInterpretation lnWitParams) (fun _ => 5) j +
      (2 ^ 20 % 3) * (3 - 1)) < 2 ^ 20 := by
  have hm := lnWit_mulNoise_le
  have hmod : 2 ^ 20 % 3 = 1 := by norm_num
  have hq : (2 ^ 20 : ℕ) = 1048576 := by norm_num
  rw [hq] at hm
  let p0 : Program (circuitSignature 2 3 1) 2 1 :=
    Program.empty.gate ⟨CircuitOp.arith .mul, ![Wire.input 0, Wire.input 1]⟩
  let p1 : Program (circuitSignature 2 3 1) 2 2 :=
    p0.gate ⟨CircuitOp.arith .add, ![Wire.gate 0, Wire.input 0]⟩
  have h0 : p0.eval (noiseInterpretation lnWitParams) (fun _ => 5) (0 : Fin 1) =
      mulNoise 2 3 (2 ^ 20) 5 4 5 5 5 5 := by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl]
    dsimp only [p0]
    rw [Program.eval_gate_last]
    rfl
  have h1 : p1.eval (noiseInterpretation lnWitParams) (fun _ => 5) (1 : Fin 2) =
      mulNoise 2 3 (2 ^ 20) 5 4 5 5 5 5 + 5 + 2 ^ 20 % 3 := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl]
    dsimp only [p1]
    rw [Program.eval_gate_last]
    exact congrArg (fun x => x + 5 + 2 ^ 20 % 3) h0
  fin_cases j
  · dsimp only
    have heval : lnWitCircuit.eval (noiseInterpretation lnWitParams) (fun _ => 5)
        ⟨0, by decide⟩ = mulNoise 2 3 (2 ^ 20) 5 4 5 5 5 5 + 5 + 2 ^ 20 % 3 := by
      change lnWitCircuit.program.eval (noiseInterpretation lnWitParams) (fun _ => 5)
        (Fin.castSucc (Fin.last 1)) = _
      dsimp only [lnWitCircuit]
      rw [Program.eval_gate_castSucc]
      exact h1
    rw [heval, hmod, hq]
    omega
  · dsimp only
    have heval : lnWitCircuit.eval (noiseInterpretation lnWitParams) (fun _ => 5)
        ⟨1, by decide⟩ = mulNoise 2 3 (2 ^ 20) 5 4 5 5 5 5 + 5 + 2 ^ 20 % 3 +
          4 * 2 * (2 ^ 5 - 1) * 5 + 2 ^ 20 % 3 := by
      change lnWitCircuit.program.eval (noiseInterpretation lnWitParams) (fun _ => 5)
        (Fin.last 2) = _
      dsimp only [lnWitCircuit]
      rw [Program.eval_gate_last]
      change p1.eval (noiseInterpretation lnWitParams) (fun _ => 5) (1 : Fin 2) +
        4 * 2 * (2 ^ 5 - 1) * 5 + 2 ^ 20 % 3 = _
      rw [h1]
    rw [heval, hmod, hq]
    omega

private theorem lnWit_coin_le_five {ι : Type*} (ω : ι → Bool) (p : ι) :
    |lnWitCoin (ω p)| ≤ (5 : ℤ) := by
  cases ω p <;> decide

-- Witness 1a: Closed strictly `< 1` sub-Gaussian bound (`σ = 1`, `B = 5`) on the multi-gate
-- `d = 2, t = 3, q = 2 ^ 20, n = 2, m = 1, o = 2` circuit exercising `mul`, `add`, and nontrivial
-- Galois automorphism `τ₃` (`τ₃(X) = 2X ≠ X`), with independent fair `±1` coins for secret, input
-- errors, RLK errors, and automorphism-key errors.
private example :
    let fair := PMF.uniformOfFintype Bool
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => fair).map fun ω =>
      Negacyclic.ofCoeffs fun i => lnWitCoin (ω i)
    let inLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => fair).map fun ω idx =>
      Negacyclic.ofCoeffs fun i => lnWitCoin (ω (idx, i))
    let rlkLaw := (Probability.PMF.pi fun _ : Fin 4 × Fin 2 => fair).map fun ω r =>
      Negacyclic.ofCoeffs fun i => lnWitCoin (ω (r, i))
    let autLaw := (Probability.PMF.pi fun _ : (Fin 1 × Fin 4) × Fin 2 => fair).map fun ω j r =>
      Negacyclic.ofCoeffs fun i => lnWitCoin (ω ((j, r), i))
    lnWitCircuit.eval (plainInterpretation lnWitAuts) lnWitInputs 0 ≠
      lnWitCircuit.eval (plainInterpretation lnWitAuts) lnWitInputs 1 ∧
    (circuitDecodeErrorGame lnWitParams lnWitAuts sLaw inLaw rlkLaw autLaw lnWitInputs
      lnWitCircuit).succProbability < 1 := by
  have hsub := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_circuitDecodeErrorGame_le_of_subgaussian (B_in := 5)
    lnWitParams lnWitAuts
    (fun _ => PMF.uniformOfFintype Bool) lnWitCoin 1
    (fun _ => PMF.uniformOfFintype Bool) lnWitCoin 1
    (fun _ => PMF.uniformOfFintype Bool) lnWitCoin 1
    (fun _ => PMF.uniformOfFintype Bool) lnWitCoin 1
    (fun _ _ _ => hsub) (fun _ _ _ => hsub) (fun _ _ _ => hsub) (fun _ _ _ => hsub)
    lnWitInputs lnWitCircuit (fun _ _ _ => lnWit_dec_guard)
  have hexp : Real.exp (-6 ^ 2 / (2 * 1 ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 :=
    Real.exp_le_half_pow 18 (by norm_num)
  refine ⟨by decide, lt_of_le_of_lt hle ?_⟩
  rw [ite_eq_left (by decide)]
  simp only [lnWitParams]
  rw [← NNReal.coe_lt_coe]
  push_cast
  repeat rw [Real.coe_toNNReal _ (by positivity)]
  linarith

-- Witness 1b: Closed exact `= 1` noise-shift failure witness on the same multi-gate circuit
-- with nonzero `delta (2 ^ 20) 3`-scaled error shift on input `1` flipping output `0` from `X`
-- to `1 + 2X`.
private example :
    let fair := PMF.uniformOfFintype Bool
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => fair).map fun ω =>
      Negacyclic.ofCoeffs fun i => lnWitCoin (ω i)
    let δ_e : Fin 2 → Negacyclic ℤ 2 :=
      ![0, (delta (2 ^ 20) 3 : ℤ) • (1 : Negacyclic ℤ 2)]
    let inLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => fair).map fun ω idx =>
      Negacyclic.ofCoeffs (fun i => lnWitCoin (ω (idx, i))) + δ_e idx
    let rlkLaw := (Probability.PMF.pi fun _ : Fin 4 × Fin 2 => fair).map fun ω r =>
      Negacyclic.ofCoeffs fun i => lnWitCoin (ω (r, i))
    let autLaw := (Probability.PMF.pi fun _ : (Fin 1 × Fin 4) × Fin 2 => fair).map fun ω j r =>
      Negacyclic.ofCoeffs fun i => lnWitCoin (ω ((j, r), i))
    δ_e 1 ≠ 0 ∧
    (circuitDecodeErrorGame lnWitParams lnWitAuts sLaw inLaw rlkLaw autLaw lnWitInputs
      lnWitCircuit).succProbability = 1 := by
  let δ_e : Fin 2 → Negacyclic ℤ 2 := ![0, (delta (2 ^ 20) 3 : ℤ) • (1 : Negacyclic ℤ 2)]
  have hshift : ∀ idx : Fin 2, castPoly (q := 2 ^ 20) (δ_e idx) =
      castPoly (q := 2 ^ 20) ((delta (2 ^ 20) 3 : ℤ) •
        (plainLift (lnWitInputs' idx) - plainLift (lnWitInputs idx))) := fun idx => by
    fin_cases idx <;> decide
  refine ⟨by decide, succProbability_circuitDecodeErrorGame_noiseShift_eq_one lnWitParams lnWitAuts
    _ _ _ _ lnWitInputs lnWitInputs' δ_e hshift lnWitCircuit (fun _ => 5) 0 (by decide)
    (lnWit_dec_guard 0) ?_ ?_ ?_ (fun _ => ?_)⟩
  · refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun s hs hbad => ?_).le
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact hbad fun i => lnWit_coin_le_five ω i
  · refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun v hv hbad => ?_).le
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    exact hbad fun idx i => by
      dsimp only [δ_e]
      simpa only [add_sub_cancel_right, Negacyclic.coeffs_ofCoeffs, Nat.cast_ofNat] using
        lnWit_coin_le_five ω (idx, i)
  · refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun e he hbad => ?_).le
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    exact hbad fun r i => lnWit_coin_le_five ω (r, i)
  · refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun e he hbad => ?_).le
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    exact hbad fun j r i => lnWit_coin_le_five ω ((j, r), i)

-- Witness 2: Closed boundary witness exercising (i) `o = 0`, (ii) `d = 0` and `t = 1` with
-- nonzero `δ_s = δ_in = δ_rlk = δ_aut = 1` (`≤ 0`), and (iii) non-degenerate `o = 1, d = 2,
-- t = 3, q = 2 ^ 20, ksLen = 4, b = 5, n = 0, m = 0` with nonzero `δ_in = δ_aut = 1` (`≤ 0`).
private example :
    let P0 : LeveledParams 1 := ⟨0, 0, 0, 0, by decide⟩
    let c0 : Circuit (circuitSignature 2 1 0) 0 0 := ⟨Program.empty, Fin.elim0⟩
    let c1d0 : Circuit (circuitSignature 0 3 0) 0 1 :=
      ⟨Program.empty.gate ⟨CircuitOp.arith (.const 0), Fin.elim0⟩, fun _ => Wire.gate 0⟩
    let c1t1 : Circuit (circuitSignature 2 1 0) 0 1 :=
      ⟨Program.empty.gate ⟨CircuitOp.arith (.const 0), Fin.elim0⟩, fun _ => Wire.gate 0⟩
    let c1 : Circuit (circuitSignature 2 3 0) 0 1 :=
      ⟨Program.empty.gate ⟨CircuitOp.arith (.const 0), Fin.elim0⟩, fun _ => Wire.gate 0⟩
    let z2 : PMF (Negacyclic ℤ 2) := PMF.pure 0
    let z0 : PMF (Negacyclic ℤ 0) := PMF.pure 0
    let e0 : PMF (Fin 0 → Negacyclic ℤ 2) := PMF.pure Fin.elim0
    let e00 : PMF (Fin 0 → Negacyclic ℤ 0) := PMF.pure Fin.elim0
    let m0 : PMF (Fin 0 → Fin 0 → Negacyclic ℤ 2) := PMF.pure Fin.elim0
    let m00 : PMF (Fin 0 → Fin 0 → Negacyclic ℤ 0) := PMF.pure Fin.elim0
    let r4 : PMF (Fin lnWitParams.ksLen → Negacyclic ℤ 2) := PMF.pure fun _ => 0
    let m4 : PMF (Fin 0 → Fin lnWitParams.ksLen → Negacyclic ℤ 2) := PMF.pure Fin.elim0
    (circuitDecodeErrorGame P0 Fin.elim0 z2 e0 e0 m0 Fin.elim0 c0).succProbability = 0 ∧
    (circuitDecodeErrorGame P0 Fin.elim0 z0 e00 e00 m00 Fin.elim0 c1d0).succProbability ≤ 0 ∧
    (circuitDecodeErrorGame P0 Fin.elim0 z2 e0 e0 m0 Fin.elim0 c1t1).succProbability ≤ 0 ∧
    (circuitDecodeErrorGame lnWitParams Fin.elim0 z2 e0 r4 m4 Fin.elim0 c1).succProbability ≤
      0 := by
  intro P0 c0 c1d0 c1t1 c1 z2 z0 e0 e00 m0 m00 r4 m4
  have h0_o0 := succProbability_circuitDecodeErrorGame_le P0 Fin.elim0 z2 e0 e0 m0 Fin.elim0 c0
    Fin.elim0 (fun h => (h rfl).elim) 1 1 1 1
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have h0_d0 := succProbability_circuitDecodeErrorGame_le P0 Fin.elim0 z0
    e00 e00 m00 Fin.elim0 c1d0 Fin.elim0
    (fun _ hd => (hd rfl).elim) 1 1 1 1
    (fun _ hd => (hd rfl).elim) (fun _ hd => (hd rfl).elim)
    (fun _ hd => (hd rfl).elim) (fun _ hd => (hd rfl).elim)
  have h0_t1 := succProbability_circuitDecodeErrorGame_le P0 Fin.elim0 z2
    e0 e0 m0 Fin.elim0 c1t1 Fin.elim0
    (fun _ _ ht => (ht rfl).elim) 1 1 1 1
    (fun _ _ ht => (ht rfl).elim) (fun _ _ ht => (ht rfl).elim)
    (fun _ _ ht => (ht rfl).elim) (fun _ _ ht => (ht rfl).elim)
  have h0_nm := succProbability_circuitDecodeErrorGame_le lnWitParams Fin.elim0 z2
    e0 r4 m4 Fin.elim0 c1 Fin.elim0
    (fun _ _ _ j => by
      fin_cases j
      have heval : c1.eval (noiseInterpretation lnWitParams) Fin.elim0
          ⟨0, Nat.zero_lt_one⟩ = 0 := by
        change c1.program.eval (noiseInterpretation lnWitParams) Fin.elim0 (Fin.last 0) = 0
        dsimp only [c1]
        rw [Program.eval_gate_last]
        rfl
      dsimp only
      rw [heval]
      norm_num [lnWitParams]) 0 1 0 1
    (fun _ _ _ => by simp [z2]) (fun _ _ _ hn => (hn rfl).elim)
    (fun _ _ _ => by
      dsimp only [r4]
      rw [PMF.toOuterMeasure_pure_apply]
      exact (ite_eq_right (not_not.mpr fun _ _ => by simp [lnWitParams])).le)
    (fun _ _ _ hm => (hm rfl).elim)
  exact ⟨le_antisymm (by simpa only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] using h0_o0)
      bot_le,
    by simpa only [show ¬ ((1 : ℕ) ≠ 0 ∧ (0 : ℕ) ≠ 0 ∧ (3 : ℕ) ≠ 1) by decide, ↓reduceIte]
      using h0_d0,
    by simpa only [show ¬ ((1 : ℕ) ≠ 0 ∧ (2 : ℕ) ≠ 0 ∧ (1 : ℕ) ≠ 1) by decide, ↓reduceIte]
      using h0_t1,
    by
      rw [ite_eq_left (by decide)] at h0_nm
      simpa only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero] using h0_nm⟩

end Cslib.Crypto.RLWE.BFV
