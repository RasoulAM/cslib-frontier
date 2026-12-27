/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.BootstrapChenHan
public import CslibFrontier.Crypto.Computational.RLWE.BFV.BootstrapNoise
public import CslibFrontier.Init

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Game for BFV Bootstrapping with Chen–Han Lifting Polynomials

Specializes the generic lifting-polynomial probabilistic decoding-error game framework in
`CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapNoise.lean` to the optimal-degree Chen–Han
lowest-digit-retention polynomials `Cslib.ForMathlib.Polynomial.chenHanLiftPoly` (background:
[ChenHan2018], [FanVercauteren2012], [Gentry2009], [GentryHaleviSmart2012b], [Hoeffding1963],
[Vershynin2018]):

1. **Decoding-error game (`bfvBootstrapChenHanDecodeErrorGame`)**: delegates directly to
   `bfvBootstrapWithDecodeErrorGame (chenHanLiftPoly p)` (definitionally equal to running
   `bfvBootstrapChenHan` with `BFV.decrypt`).
2. **Five-tail union bound and sub-Gaussian specialization**
   (`succProbability_bfvBootstrapChenHanDecodeErrorGame_le`,
   `succProbability_bfvBootstrapChenHanDecodeErrorGame_le_of_subgaussian`): bounds failure
   probability by `δ_s_in + δ_s_out + δ_in + P.ksLen * δ_rlk + d * δ_bk` (collapsing to `0` when
   `d = 0` or `e = 0`) under prime `p`, `p ^ (e + r) ∣ Q`, the modulus-switching margin `hmargin`,
   and `2 * p ^ e * bfvBootstrapChenHanNoise d Q p e r B_bk P < Q`, and specializes to independent
   sub-Gaussian coefficient laws without positivity conditions on `σ_s, σ_in, σ_rlk, σ_bk : ℝ≥0`.
3. **Exact `= 1` MSB-shift failure**
   (`succProbability_bfvBootstrapChenHanDecodeErrorGame_shift_eq_one`): shifting any bounded input
   error law by `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)` when `0 < e` and `[NeZero d]`
   causes `bfvBootstrapChenHan` to recover `m + 1 ≠ m` on every supported draw, forcing failure
   probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapChenHan.lean` (deterministic
  `bfvBootstrapChenHan` and worst-case `ℓ_∞` noise bound `bfvBootstrapChenHanNoise`) and
  `CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapNoise.lean` (generic `*With` game and
  Beigel–Tarui specialization).
* Optimality refers solely to the per-step lifting polynomial `chenHanLiftPoly p`; no
  bootstrapping-level optimality or runtime theorem is proved. Both self-bootstrapping
  (`secretOutLaw = PMF.pure`) and key-switching bootstrapping are supported; conditional on
  `(s_in, s_out)`, the masks and integer errors of `rlk`, `bk`, and `ct_in` are sampled
  independently.
* **Total-division convention:** at `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound matching
  `HasSubgaussianMGF` without positivity side conditions on `σ_s, σ_in, σ_rlk, σ_bk : ℝ≥0`.
* Packed-slot `CoeffToSlot` / `SlotToCoeff` transforms, RNS/NTT execution, variance/central-limit
  noise propagation, and circular-security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvBootstrapChenHanDecodeErrorGame`: probabilistic decoding-error game
  for `bfvBootstrapChenHan`, specializing `bfvBootstrapWithDecodeErrorGame` to `chenHanLiftPoly p`.

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapChenHanDecodeErrorGame_le`: guarded five-tail
  union bound collapsing to `0` when `d = 0` or `e = 0`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapChenHanDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian coefficient tail specialization allowing `σ_s, σ_in, σ_rlk, σ_bk = 0`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapChenHanDecodeErrorGame_shift_eq_one`: exact
  `= 1` MSB-shift failure under `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)`.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], EUROCRYPT 2018, LNCS 10820, pp. 315–337, Springer, 2018.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*][Gentry2009], STOC '09,
  pp. 169–178, ACM, 2009.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, pp. 850–867, Springer, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial Probability
open ProbabilityTheory
open scoped NNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for full-polynomial BFV bootstrapping with Chen–Han lifting
polynomials (`bfvBootstrapChenHan`), specializing `bfvBootstrapWithDecodeErrorGame` to
`chenHanLiftPoly p`. -/
@[expose] noncomputable def bfvBootstrapChenHanDecodeErrorGame {d : ℕ} (q_in Q : ℕ)
    [NeZero q_in] [NeZero Q] (p e r : ℕ) (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d) : Game :=
  bfvBootstrapWithDecodeErrorGame (chenHanLiftPoly p) q_in Q p e r P secretInLaw secretOutLaw
    inErrLaw rlkErrLaw bkErrLaw m

/-! ### 2. Five-Tail Union Bound, Sub-Gaussian Specialization, and MSB-Shift Failure -/

/-- Guarded five-tail union bound for `bfvBootstrapChenHanDecodeErrorGame`: under prime `p`,
`p ^ (e + r) ∣ Q`, the modulus-switching margin `hmargin`, and
`2 * p ^ e * bfvBootstrapChenHanNoise d Q p e r B_bk P < Q` (all guarded on `d ≠ 0 → e ≠ 0 →`),
the decoding-failure probability is at most
`if d ≠ 0 ∧ e ≠ 0 then δ_s_in + δ_s_out + δ_in + P.ksLen * δ_rlk + d * δ_bk else 0`. -/
theorem succProbability_bfvBootstrapChenHanDecodeErrorGame_le
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (hp : d ≠ 0 → e ≠ 0 → p.Prime) (hdvd : d ≠ 0 → e ≠ 0 → p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin : d ≠ 0 → e ≠ 0 →
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : d ≠ 0 → e ≠ 0 → 2 * p ^ e * bfvBootstrapChenHanNoise d Q p e r B_bk P < Q)
    (δ_s_in δ_s_out δ_in δ_rlk δ_bk : ℝ≥0)
    (hs_in : d ≠ 0 → e ≠ 0 →
      secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : d ≠ 0 → e ≠ 0 → ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : d ≠ 0 → e ≠ 0 →
      inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : d ≠ 0 → e ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ P.kskBd} ≤ δ_rlk)
    (hbk : d ≠ 0 → e ≠ 0 →
      bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bfvBootstrapChenHanDecodeErrorGame q_in Q p e r P secretInLaw secretOutLaw
      inErrLaw rlkErrLaw bkErrLaw m).succProbability ≤
      if d ≠ 0 ∧ e ≠ 0 then
        δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk
      else 0 :=
  succProbability_bfvBootstrapWithDecodeErrorGame_le P hp
    (fun hd he _ _ x => eval_chenHanLiftPoly_modEq (hp hd he) x)
    (fun _ _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw m hmargin hQ
    δ_s_in δ_s_out δ_in δ_rlk δ_bk hs_in hs_out hin hrlk hbk

/-- Independent sub-Gaussian tail specialization for `bfvBootstrapChenHanDecodeErrorGame` with
distinct finite coordinate carriers, allowing `σ_s, σ_in, σ_rlk, σ_bk = 0` without positivity
hypotheses and collapsing to `0` when `d = 0` or `e = 0`. -/
theorem succProbability_bfvBootstrapChenHanDecodeErrorGame_le_of_subgaussian
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    {Ω_s Ω_in Ω_rlk Ω_bk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_bk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (hp : d ≠ 0 → e ≠ 0 → p.Prime) (hdvd : d ≠ 0 → e ≠ 0 → p ^ (e + r) ∣ Q)
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d)) (δ_s_out : ℝ≥0)
    (hs_out : d ≠ 0 → e ≠ 0 → ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (μ_in : Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin d → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (μ_bk : Fin d → PMF Ω_bk) (val_bk : Ω_bk → ℤ) (σ_bk : ℝ≥0)
    (hsub_s : e ≠ 0 → ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s k).toMeasure)
    (hsub_in : e ≠ 0 → ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in k).toMeasure)
    (hsub_rlk : e ≠ 0 → ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk k).toMeasure)
    (hsub_bk : e ≠ 0 → ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k).toMeasure)
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin : d ≠ 0 → e ≠ 0 →
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : d ≠ 0 → e ≠ 0 → 2 * p ^ e * bfvBootstrapChenHanNoise d Q p e r B_bk P < Q) :
    (bfvBootstrapChenHanDecodeErrorGame q_in Q p e r P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun k => val_s (ω k))
      secretOutLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun k => val_in (ω k))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun k => val_rlk (ω k))
      ((Probability.PMF.pi μ_bk).map fun ω => Negacyclic.ofCoeffs fun k => val_bk (ω k))
      m).succProbability ≤
      if d ≠ 0 ∧ e ≠ 0 then
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        δ_s_out +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        (d : ℝ≥0) * Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
      else 0 :=
  succProbability_bfvBootstrapWithDecodeErrorGame_le_of_subgaussian P hp
    (fun hd he _ _ x => eval_chenHanLiftPoly_modEq (hp hd he) x)
    (fun _ _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd μ_s val_s σ_s secretOutLaw δ_s_out hs_out
    μ_in val_in σ_in μ_rlk val_rlk σ_rlk μ_bk val_bk σ_bk
    hsub_s hsub_in hsub_rlk hsub_bk m hmargin hQ

/-- Exact `= 1` MSB-shift failure for `bfvBootstrapChenHanDecodeErrorGame`: shifting any bounded
input error law by `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)` when `0 < e` and `[NeZero d]`
forces failure probability exactly `1`. -/
theorem succProbability_bfvBootstrapChenHanDecodeErrorGame_shift_eq_one
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero d] [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (hp : p.Prime) (he : 0 < e) (hdvd : p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * ((B_in + q_in % p ^ e : ℕ) : ℚ) +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapChenHanNoise d Q p e r B_bk P < Q)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ P.kskBd} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)
    (bfvBootstrapChenHanDecodeErrorGame q_in Q p e r P secretInLaw secretOutLaw
      (inErrLaw.map (· + e_shift)) rlkErrLaw bkErrLaw m).succProbability = 1 :=
  succProbability_bfvBootstrapWithDecodeErrorGame_shift_eq_one P hp he
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw m hmargin hQ
    hs_in hs_out hin hrlk hbk

/-! ### 3. Concrete Non-Degenerate and Boundary Witnesses -/

private noncomputable def bfvCHNCoinLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun k => if ω k then 1 else -1

private theorem bfvCHNCoinLaw_tail_zero {B : ℕ} (hB : 1 ≤ B) :
    bfvCHNCoinLaw.toOuterMeasure {p | ¬ ∀ k : Fin 2, |p.coeffs k| ≤ (B : ℤ)} ≤ 0 :=
  (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp => by
    rw [bfvCHNCoinLaw, PMF.support_map] at hp
    obtain ⟨ω, -, rfl⟩ := hp
    exact not_not.mpr fun k => by
      cases h : ω k <;> simp [h] <;> omega).le

-- W1a (`< 1` sub-Gaussian self-bootstrapping at `d = 2, p = 3, e = 1, r = 2`, `q_in = 1000`
-- with `q_in % 3 = 1`, `Q = 27 * 2 ^ 90`, `b = 16, ksLen = 6, kskBd = 4, secretBd = 3`):
-- Chen–Han has strictly smaller noise bound than Beigel–Tarui and fits inside `Q` while
-- Beigel–Tarui exceeds `Q`, and fair `±1` coin secret/errors (`σ = 1`) give probability `< 1`
-- on distinct nonzero `m = ![1, 2]`.
private example :
    let Q := 27 * 2 ^ 90
    let P : LeveledParams Q := ⟨16, 6, 4, 3, by norm_num⟩
    let m : Negacyclic (ZMod (3 ^ 1)) 2 := Negacyclic.ofCoeffs ![1, 2]
    m.coeffs 0 ≠ m.coeffs 1 ∧ m.coeffs 0 ≠ 0 ∧ m.coeffs 1 ≠ 0 ∧
      bfvBootstrapChenHanNoise 2 Q 3 1 2 3 P < bfvBootstrapNoise 2 Q 3 1 2 3 P ∧
      2 * 3 ^ 1 * bfvBootstrapChenHanNoise 2 Q 3 1 2 3 P < Q ∧
      Q ≤ 2 * 3 ^ 1 * bfvBootstrapNoise 2 Q 3 1 2 3 P ∧
      (bfvBootstrapChenHanDecodeErrorGame 1000 Q 3 1 2 P
        bfvCHNCoinLaw PMF.pure bfvCHNCoinLaw bfvCHNCoinLaw bfvCHNCoinLaw m).succProbability <
        1 := by
  intro Q P m
  have hQ_ch : 2 * 3 ^ 1 * bfvBootstrapChenHanNoise 2 Q 3 1 2 3 P < Q := by decide +kernel
  have hQ_bt : Q ≤ 2 * 3 ^ 1 * bfvBootstrapNoise 2 Q 3 1 2 3 P := by decide +kernel
  have hdvd : 3 ^ (1 + 2) ∣ Q := ⟨2 ^ 90, rfl⟩
  have hle := succProbability_bfvBootstrapChenHanDecodeErrorGame_le_of_subgaussian
    (q_in := 1000) (Q := Q) (p := 3) (e := 1) (r := 2) (B_s := 3) (B_in := 3) (B_bk := 3)
    P (fun _ _ => by decide) (fun _ _ => hdvd)
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1 PMF.pure 0
    (fun _ _ s_in hs => by
      have hnot : s_in ∉ {s : Negacyclic ℤ 2 | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} :=
        not_not.mpr fun k => hs k
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot]
      exact le_rfl)
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    m (fun _ _ => by norm_num) (fun _ _ => hQ_ch)
  refine ⟨by decide, by decide, by decide, by omega, hQ_ch, hQ_bt, ?_⟩
  rw [ite_eq_left (by decide)] at hle
  refine hle.trans_lt (NNReal.coe_lt_coe.mp ?_)
  have h8 := Real.exp_le_half_pow 8 (x := -((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) (by norm_num)
  have h12 := Real.exp_le_half_pow 12 (x := -((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    (by norm_num)
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_zero, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  norm_num [P] at h8 h12 ⊢
  linarith

-- W1b (`= 1` MSB-shift failure with independent key-switching `s_out ← bfvCHNCoinLaw`):
-- exact failure probability `1` under input error shift `(delta 1000 3 : ℤ) • 1` at the same
-- parameters with distinct nonzero `m = ![1, 2]`, uniform masks, and random `±1` coins.
private example :
    let Q := 27 * 2 ^ 90
    let P : LeveledParams Q := ⟨16, 6, 4, 3, by norm_num⟩
    let m : Negacyclic (ZMod (3 ^ 1)) 2 := Negacyclic.ofCoeffs ![1, 2]
    let e_shift : Negacyclic ℤ 2 := (delta 1000 (3 ^ 1) : ℤ) • (1 : Negacyclic ℤ 2)
    m.coeffs 0 ≠ m.coeffs 1 ∧
      (bfvBootstrapChenHanDecodeErrorGame 1000 Q 3 1 2 P
        bfvCHNCoinLaw (fun _ => bfvCHNCoinLaw) (bfvCHNCoinLaw.map (· + e_shift))
        bfvCHNCoinLaw bfvCHNCoinLaw m).succProbability = 1 := by
  intro Q P m e_shift
  exact ⟨by decide,
    succProbability_bfvBootstrapChenHanDecodeErrorGame_shift_eq_one
      (q_in := 1000) (Q := Q) (p := 3) (e := 1) (r := 2) (B_s := 1) (B_in := 1) (B_bk := 3)
      P (by decide : Nat.Prime 3) (by decide) ⟨2 ^ 90, rfl⟩
      bfvCHNCoinLaw (fun _ => bfvCHNCoinLaw) bfvCHNCoinLaw bfvCHNCoinLaw bfvCHNCoinLaw m
      (by norm_num) (by decide +kernel)
      (bfvCHNCoinLaw_tail_zero (by decide))
      (fun _ _ => bfvCHNCoinLaw_tail_zero (by decide))
      (bfvCHNCoinLaw_tail_zero (by decide))
      (bfvCHNCoinLaw_tail_zero (by decide))
      (bfvCHNCoinLaw_tail_zero (by decide))⟩

-- W2 (Boundary witnesses): `e = 0` (`ZMod 1` subsingleton) and `d = 0` collapse to `≤ 0` even
-- with composite `p = 4` (`¬ Nat.Prime 4`) and nonzero tail bounds
-- `δ_s_in = δ_s_out = δ_in = δ_rlk = δ_bk = 1`.
private example :
    let P0 : LeveledParams 1 := ⟨0, 0, 0, 0, by decide⟩
    let m_e0 : Negacyclic (ZMod (4 ^ 0)) 2 := 0
    let m_d0 : Negacyclic (ZMod (4 ^ 1)) 0 := 0
    ¬ Nat.Prime 4 ∧
      (bfvBootstrapChenHanDecodeErrorGame 1000 1 4 0 2 P0
        bfvCHNCoinLaw PMF.pure bfvCHNCoinLaw bfvCHNCoinLaw bfvCHNCoinLaw m_e0).succProbability ≤
        0 ∧
      (bfvBootstrapChenHanDecodeErrorGame (d := 0) 1000 1 4 1 2 P0
        (PMF.pure 0) PMF.pure (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) m_d0).succProbability ≤
        0 := by
  intro P0 m_e0 m_d0
  have he0 := succProbability_bfvBootstrapChenHanDecodeErrorGame_le
    (q_in := 1000) (Q := 1) (p := 4) (e := 0) (r := 2) (B_s := 0) (B_in := 0) (B_bk := 0)
    P0 (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) bfvCHNCoinLaw PMF.pure bfvCHNCoinLaw bfvCHNCoinLaw bfvCHNCoinLaw
    m_e0 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) 1 1 1 1 1
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  have hd0 := succProbability_bfvBootstrapChenHanDecodeErrorGame_le
    (d := 0) (q_in := 1000) (Q := 1) (p := 4) (e := 1) (r := 2) (B_s := 0) (B_in := 0) (B_bk := 0)
    P0 (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (PMF.pure 0) PMF.pure (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
    m_d0 (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) 1 1 1 1 1
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
  exact ⟨by decide,
    by simpa only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] using he0,
    by simpa only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] using hd0⟩

end Cslib.Crypto.RLWE.BFV
