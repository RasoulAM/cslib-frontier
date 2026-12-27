/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtractChenHan
public import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtractNoise
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Game for Chen–Han Optimal BFV Digit Extraction

Specializes the generic lifting-polynomial decoding-error game framework in
`CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtractNoise.lean` to the optimal-degree
Chen–Han lowest-digit-retention polynomials `Cslib.ForMathlib.Polynomial.chenHanLiftPoly`
([ChenHan2018]):

1. **Decoding-error game (`bfvDigitExtractChenHanDecodeErrorGame`)**: delegates directly to
   `bfvDigitExtractWithDecodeErrorGame (chenHanLiftPoly p)` for iterative prime-power digit
   extraction `u mod p ^ (e + r) ↦ ⌊u / p ^ r⌋ mod p ^ e`.
2. **Tail union bound and sub-Gaussian specialization
   (`succProbability_bfvDigitExtractChenHanDecodeErrorGame_le`,
   `succProbability_bfvDigitExtractChenHanDecodeErrorGame_le_of_subgaussian`)**: bounds failure
   probability by `(if r = 0 then 0 else δ_s + P.ksLen * δ_rlk) + δ_v` under `p ^ (e + r) ∣ q`
   and `2 * p ^ e * bfvDigitExtractChenHanNoise d q p e r P B_in < q`, and specializes to
   independent sub-Gaussian coefficient laws allowing `σ_s, σ_v, σ_rlk = 0` without positivity
   hypotheses.
3. **Exact `= 1` MSB-shift sharpness
   (`succProbability_bfvDigitExtractChenHanDecodeErrorGame_shift_eq_one`)**: shifting `vLaw` by
   `(delta q (p ^ (e + r)) : ℤ) • plainLift (((p ^ r : ℕ) : ZMod (p ^ (e + r))) • 1)` when
   `1 < p ^ e` and `[NeZero d]` forces decoding failure probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtractChenHan.lean`
  (deterministic correctness and worst-case `ℓ_∞` noise bound `bfvDigitExtractChenHanNoise`) and
  `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtractNoise.lean` (generic `*With` game and
  Beigel–Tarui specialization).
* All three public theorems derive `NeZero q` from `hdec` and guard `hp`, `hs`, and `hrlk` (and
  their sub-Gaussian / support counterparts) on `r ≠ 0 →`, matching the generic `*With` interface.
  Baby-step / giant-step evaluation, packed non-constant CRT slots, circular-security reductions,
  and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractChenHanDecodeErrorGame`: probabilistic decoding-error game
  for Chen–Han optimal prime-power BFV digit extraction (`bfvDigitExtractChenHan`).

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_bfvDigitExtractChenHanDecodeErrorGame_le`: three-tail
  union bound `(if r = 0 then 0 else δ_s + P.ksLen * δ_rlk) + δ_v` for
  `bfvDigitExtractChenHanDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvDigitExtractChenHanDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian coefficient tail specialization allowing `σ_s, σ_v, σ_rlk = 0` without
  positivity hypotheses.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvDigitExtractChenHanDecodeErrorGame_shift_eq_one`:
  exact `= 1` MSB-shift sharpness under the `+ p ^ r` plaintext-digit error shift.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], EUROCRYPT 2018, LNCS 10820, pp. 315–337, Springer, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial Cslib.Probability
open ProbabilityTheory
open scoped NNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for Chen–Han optimal iterative prime-power BFV digit
extraction (`bfvDigitExtractChenHan`), specializing `bfvDigitExtractWithDecodeErrorGame` to
`chenHanLiftPoly p`. -/
@[expose] noncomputable def bfvDigitExtractChenHanDecodeErrorGame {d : ℕ} (q : ℕ) [NeZero q]
    (p e r : ℕ) (P : LeveledParams q)
    (sLaw vLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (u : ℕ) : Game :=
  bfvDigitExtractWithDecodeErrorGame (chenHanLiftPoly p) q p e r P sLaw vLaw rlkErrLaw u

/-! ### 2. Tail Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Sharpness -/

/-- Three-tail union bound for `bfvDigitExtractChenHanDecodeErrorGame`: under `p ^ (e + r) ∣ q`
and `2 * p ^ e * bfvDigitExtractChenHanNoise d q p e r P B_in < q`, decoding fails with
probability at most `(if r = 0 then 0 else δ_s + P.ksLen * δ_rlk) + δ_v`, deriving `NeZero q` from
`hdec` and guarding `hp`, `hs`, and `hrlk` on `r ≠ 0 →`. -/
theorem succProbability_bfvDigitExtractChenHanDecodeErrorGame_le {d q p e r B_in : ℕ}
    (hp : r ≠ 0 → p.Prime) (P : LeveledParams q)
    (sLaw vLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (u : ℕ)
    (hdvd : p ^ (e + r) ∣ q)
    (hdec : 2 * p ^ e * bfvDigitExtractChenHanNoise d q p e r P B_in < q)
    (δ_s δ_v δ_rlk : ℝ≥0)
    (hs : r ≠ 0 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ δ_s)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_in : ℤ)} ≤ δ_v)
    (hrlk : r ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ i, |e_k.coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_rlk) :
    have : NeZero q := ⟨by omega⟩
    (bfvDigitExtractChenHanDecodeErrorGame q p e r P sLaw vLaw rlkErrLaw u).succProbability ≤
      (if r = 0 then 0 else δ_s + (P.ksLen : ℝ≥0) * δ_rlk) + δ_v :=
  succProbability_bfvDigitExtractWithDecodeErrorGame_le
    (degBd := fun k => (k - 1) * (p - 1) + 1) hp
    (fun hr _ _ x => eval_chenHanLiftPoly_modEq (hp hr) x)
    (fun _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    P sLaw vLaw rlkErrLaw u hdvd hdec δ_s δ_v δ_rlk hs hv hrlk

/-- Independent sub-Gaussian tail specialization for `bfvDigitExtractChenHanDecodeErrorGame` with
distinct finite coordinate carriers, allowing `σ_s, σ_v, σ_rlk = 0` without positivity
hypotheses. -/
theorem succProbability_bfvDigitExtractChenHanDecodeErrorGame_le_of_subgaussian
    {d q p e r B_in : ℕ} {Ω_s Ω_v Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (hp : r ≠ 0 → p.Prime) (P : LeveledParams q)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_v : Ω_v → ℤ) (μ_v : Fin d → PMF Ω_v) (σ_v : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin d → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (hsub_s : r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_v : ∀ i, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v i).toMeasure)
    (hsub_rlk : r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (u : ℕ) (hdvd : p ^ (e + r) ∣ q)
    (hdec : 2 * p ^ e * bfvDigitExtractChenHanNoise d q p e r P B_in < q) :
    have : NeZero q := ⟨by omega⟩
    (bfvDigitExtractChenHanDecodeErrorGame q p e r P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun i => val_v (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      u).succProbability ≤
      (if r = 0 then 0 else
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((P.secretBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) :=
  succProbability_bfvDigitExtractWithDecodeErrorGame_le_of_subgaussian
    (degBd := fun k => (k - 1) * (p - 1) + 1) hp
    (fun hr _ _ x => eval_chenHanLiftPoly_modEq (hp hr) x)
    (fun _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    P val_s μ_s σ_s val_v μ_v σ_v val_rlk μ_rlk σ_rlk hsub_s hsub_v hsub_rlk u hdvd hdec

/-- Exact `= 1` MSB-shift overflow sharpness for `bfvDigitExtractChenHanDecodeErrorGame`: shifting
`vLaw` by `(delta q (p ^ (e + r)) : ℤ) • plainLift (((p ^ r : ℕ) : ZMod (p ^ (e + r))) • 1)` when
`1 < p ^ e` and `[NeZero d]` shifts the encrypted integer by `+ p ^ r` with zero wrap-around noise
(since `p ^ (e + r) ∣ q`), forcing decryption to
`((u / p ^ r + 1 : ℕ) : ZMod (p ^ e)) • 1 ≠ ((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1` on every
supported draw. -/
theorem succProbability_bfvDigitExtractChenHanDecodeErrorGame_shift_eq_one {d q p e r B_in : ℕ}
    [NeZero d] (hp : r ≠ 0 → p.Prime) (hpe : 1 < p ^ e) (P : LeveledParams q)
    (sLaw vLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (u : ℕ)
    (hdvd : p ^ (e + r) ∣ q)
    (hdec : 2 * p ^ e * bfvDigitExtractChenHanNoise d q p e r P B_in < q)
    (hs_supp : r ≠ 0 → ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ i, |v.coeffs i| ≤ (B_in : ℤ))
    (hrlk_supp : r ≠ 0 → ∀ e_k ∈ rlkErrLaw.support, ∀ i, |e_k.coeffs i| ≤ (P.kskBd : ℤ)) :
    have : NeZero q := ⟨by omega⟩
    let e_shift : Negacyclic ℤ d := (delta q (p ^ (e + r)) : ℤ) •
      plainLift (((p ^ r : ℕ) : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))
    (bfvDigitExtractChenHanDecodeErrorGame q p e r P sLaw (vLaw.map (· + e_shift)) rlkErrLaw
      u).succProbability = 1 :=
  succProbability_bfvDigitExtractWithDecodeErrorGame_shift_eq_one
    (degBd := fun k => (k - 1) * (p - 1) + 1) hp
    (fun hr _ _ x => eval_chenHanLiftPoly_modEq (hp hr) x)
    (fun _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hpe P sLaw vLaw rlkErrLaw u hdvd hdec hs_supp hv_supp hrlk_supp

/-! ### 3. Independent Concrete Witnesses -/

private lemma abs_coeffs_le_five_of_mem_coinLaw {p : Negacyclic ℤ 2}
    (hp : p ∈ ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => if ω i then (1 : ℤ) else -1).support) (i : Fin 2) :
    |p.coeffs i| ≤ (5 : ℤ) := by
  rw [PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h]

-- W1 (`p = 3, e = 1, r = 1`, `d = 2`, `q = 9 * 2 ^ 48`, `b = 4`, `ksLen = 13`, `B = 5`, `σ = 1`):
-- Chen–Han degree `3` strictly beats Beigel–Tarui degree `6`, `bfvDigitExtractChenHanNoise`
-- strictly beats `bfvDigitExtractNoise`, sub-Gaussian failure probability is strictly `< 1`, and
-- the `+ 3` MSB shift achieves exact failure probability `= 1`.
private example :
    let q := 9 * 2 ^ 48
    let P : LeveledParams q := ⟨4, 13, 5, 5, by norm_num⟩
    let coin : Bool → ℤ := fun b => if b then 1 else -1
    let coinLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => coin (ω i)
    let e_shift : Negacyclic ℤ 2 := (delta q (3 ^ (1 + 1)) : ℤ) •
      plainLift (((3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) • (1 : Negacyclic (ZMod (3 ^ (1 + 1))) 2))
    (chenHanLiftPoly 3 2).natDegree = 3 ∧
      (chenHanLiftPoly 3 2).natDegree < (2 * 2 - 1) * (3 - 1) ∧
      bfvDigitExtractChenHanNoise 2 q 3 1 1 P 5 < bfvDigitExtractNoise 2 q 3 1 1 P 5 ∧
      (bfvDigitExtractChenHanDecodeErrorGame q 3 1 1 P coinLaw coinLaw coinLaw
        5).succProbability < 1 ∧
      (bfvDigitExtractChenHanDecodeErrorGame q 3 1 1 P coinLaw (coinLaw.map (· + e_shift))
        coinLaw 5).succProbability = 1 := by
  intro q P coin coinLaw e_shift
  have hdec : 2 * 3 ^ 1 * bfvDigitExtractChenHanNoise 2 q 3 1 1 P 5 < q := by decide +kernel
  have hlt : bfvDigitExtractChenHanNoise 2 q 3 1 1 P 5 < bfvDigitExtractNoise 2 q 3 1 1 P 5 := by
    decide +kernel
  have hle := succProbability_bfvDigitExtractChenHanDecodeErrorGame_le_of_subgaussian
    (q := q) (p := 3) (e := 1) (r := 1) (B_in := 5) (fun _ => by decide) P
    coin _ 1 coin _ 1 coin _ 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) 5 (by norm_num [q]) hdec
  refine ⟨natDegree_chenHanLiftPoly_eq (by decide) (by decide),
    natDegree_chenHanLiftPoly_lt_beigelTarui (by decide) (by decide), hlt,
    hle.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_bfvDigitExtractChenHanDecodeErrorGame_shift_eq_one
      (q := q) (p := 3) (e := 1) (r := 1) (B_in := 5) (fun _ => by decide) (by decide) P
      coinLaw coinLaw coinLaw 5 (by norm_num [q]) hdec
      (fun _ _ hp => abs_coeffs_le_five_of_mem_coinLaw hp)
      (fun _ hp => abs_coeffs_le_five_of_mem_coinLaw hp)
      (fun _ _ hp => abs_coeffs_le_five_of_mem_coinLaw hp)⟩
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, P, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  have h18 := Real.exp_le_half_pow 18 (x := -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    (by norm_num)
  norm_num at h18 ⊢
  linarith

-- W2 (`r = 0` boundary with composite `p = 4` and unbounded secret/RLK errors, plus `d = 0`
-- exact `= 0` boundary): exercises the `r ≠ 0 →` guards on `hp`, `hs`, and `hrlk`.
private example :
    let P0 : LeveledParams 256 := ⟨4, 2, 0, 0, by decide⟩
    let coin : Bool → ℤ := fun b => if b then 1 else -1
    let coinLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => coin (ω i)
    let bigS := PMF.pure (Negacyclic.ofCoeffs ![100, -100] : Negacyclic ℤ 2)
    let bigE := PMF.pure (Negacyclic.ofCoeffs ![99, -99] : Negacyclic ℤ 2)
    let e_shift : Negacyclic ℤ 2 := (delta 256 (4 ^ (1 + 0)) : ℤ) •
      plainLift (((4 ^ 0 : ℕ) : ZMod (4 ^ (1 + 0))) • (1 : Negacyclic (ZMod (4 ^ (1 + 0))) 2))
    ¬ Nat.Prime 4 ∧
      (bfvDigitExtractChenHanDecodeErrorGame 256 4 1 0 P0 bigS coinLaw bigE 3).succProbability < 1 ∧
      (bfvDigitExtractChenHanDecodeErrorGame 256 4 1 0 P0 bigS (coinLaw.map (· + e_shift)) bigE
        3).succProbability = 1 ∧
      (bfvDigitExtractChenHanDecodeErrorGame (d := 0) 256 4 1 0 P0 (PMF.pure 0) (PMF.pure 0)
        (PMF.pure 0) 3).succProbability = 0 := by
  intro P0 coin coinLaw bigS bigE e_shift
  have hle := succProbability_bfvDigitExtractChenHanDecodeErrorGame_le (q := 256) (p := 4) (e := 1)
    (r := 0) (B_in := 5) (fun h => absurd rfl h) P0 bigS coinLaw bigE 3 (by decide) (by decide)
    0 (Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))) 0
    (fun h => absurd rfl h)
    (toOuterMeasure_polyOfCoeffLaw_le (fun _ : Fin 2 => PMF.uniformOfFintype Bool) coin 1 5
      fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun h => absurd rfl h)
  have hd0 := succProbability_bfvDigitExtractChenHanDecodeErrorGame_le (d := 0) (q := 256) (p := 4)
    (e := 1) (r := 0) (B_in := 0) (fun h => absurd rfl h) P0 (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
    3 (by decide) (by decide) 0 0 0 (fun h => absurd rfl h)
    (by
      rw [show {v : Negacyclic ℤ 0 | ¬ ∀ i, |v.coeffs i| ≤ ((0 : ℕ) : ℤ)} = ∅ by ext; simp]
      simp)
    (fun h => absurd rfl h)
  refine ⟨by decide, hle.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_bfvDigitExtractChenHanDecodeErrorGame_shift_eq_one (q := 256) (p := 4) (e := 1)
      (r := 0) (B_in := 5) (fun h => absurd rfl h) (by decide) P0 bigS coinLaw bigE 3 (by decide)
      (by decide) (fun h => absurd rfl h) (fun _ hp => abs_coeffs_le_five_of_mem_coinLaw hp)
      (fun h => absurd rfl h),
    le_antisymm (by simpa using hd0) bot_le⟩
  simp only [↓reduceIte, zero_add, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  have h18 := Real.exp_le_half_pow 18 (x := -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    (by norm_num)
  norm_num at h18 ⊢
  linarith

end Cslib.Crypto.RLWE.BFV
