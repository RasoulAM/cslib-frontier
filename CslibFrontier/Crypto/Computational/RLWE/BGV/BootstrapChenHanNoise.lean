/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.BootstrapChenHan
public import CslibFrontier.Crypto.Computational.RLWE.BGV.BootstrapNoise
public import CslibFrontier.Init

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Game for BGV Bootstrapping with Chen–Han Lifting Polynomials

Specializes the generic lifting-polynomial probabilistic decoding-error game framework in
`CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNoise.lean` to the optimal-degree Chen–Han
lowest-digit-retention polynomials `Cslib.ForMathlib.Polynomial.chenHanLiftPoly`
([ChenHan2018], [BrakerskiGentryVaikuntanathan2014], [Gentry2009], [GentryHaleviSmart2012b],
[Hoeffding1963], [Vershynin2018]):

1. **Decoding-error game (`bgvBootstrapChenHanDecodeErrorGame`)**: delegates directly to
   `bgvBootstrapWithDecodeErrorGame (chenHanLiftPoly p)` (definitionally equal to running
   `bgvBootstrapChenHan` with `BGV.decrypt`).
2. **Four-tail union bound and sub-Gaussian specialization
   (`succProbability_bgvBootstrapChenHanDecodeErrorGame_le`,
   `succProbability_bgvBootstrapChenHanDecodeErrorGame_le_of_subgaussian`)**: bounds failure
   probability by `δ_s + δ_in + ksLen * δ_rlk + d * δ_bk` under `p.Prime`,
   `q₀ ≡ q_in [MOD p ^ e]`, `Nat.Coprime p Q`, `Q ≤ 2 ^ (ksLen * b)`, the quotient margin
   `hmargin`, and `2 * bgvBootstrapChenHanNoise ... < Q`, and specializes to independent
   sub-Gaussian coefficient laws allowing `σ_s, σ_in, σ_rlk, σ_bk = 0` without positivity
   hypotheses.
3. **Exact `= 1` modular wrap-around sharpness
   (`succProbability_bgvBootstrapChenHanDecodeErrorGame_shift_eq_one`)**: shifting any bounded input
   error law by `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)` when `¬ p ^ e ∣ q_in` and
   `[NeZero d]` forces failure probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapChenHan.lean` (deterministic
  `bgvBootstrapChenHan` and worst-case `ℓ_∞` noise bound `bgvBootstrapChenHanNoise`) and
  `CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNoise.lean` (generic `*With` game and
  Beigel–Tarui specialization).
* Optimality refers solely to the per-step lifting polynomial `chenHanLiftPoly p`; each step still
  uses sequential Horner evaluation, and no bootstrapping-level optimality or runtime theorem is
  proved. Both self-bootstrapping (`secretOutLaw = PMF.pure`) and key-switching bootstrapping are
  supported; conditional on `(s_in, s_out)`, the masks and integer errors of `rlk`, `bk`, and
  `ct_in` are sampled independently.
* At `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound without
  positivity side conditions on `σ_s, σ_in, σ_rlk, σ_bk : ℝ≥0`.
* Packed-slot `CoeffToSlot` / `SlotToCoeff` transforms, RNS/NTT execution, variance/central-limit
  noise propagation, and circular-security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvBootstrapChenHanDecodeErrorGame`: probabilistic decoding-error game
  for `bgvBootstrapChenHan`, specializing `bgvBootstrapWithDecodeErrorGame` to `chenHanLiftPoly p`.

## Main results

* `Cslib.Crypto.RLWE.BGV.succProbability_bgvBootstrapChenHanDecodeErrorGame_le`: four-tail union
  bound `δ_s + δ_in + ksLen * δ_rlk + d * δ_bk` on `bgvBootstrapChenHanDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvBootstrapChenHanDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian coefficient tail specialization allowing `σ_s, σ_in, σ_rlk, σ_bk = 0`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvBootstrapChenHanDecodeErrorGame_shift_eq_one`: exact
  `= 1` modular wrap-around sharpness under input error shift
  `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)`.

## References

Background references only.

* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1--36, 2014 (conference version in ITCS 2012, pp. 309--325; Cryptology ePrint Archive,
  Paper 2011/277)][BrakerskiGentryVaikuntanathan2014].
* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], EUROCRYPT 2018, LNCS 10820, pp. 315–337, Springer, 2018.
* [Craig Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing, STOC '09, pp. 169--178, ACM,
  2009][Gentry2009].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial Probability
open ProbabilityTheory
open scoped NNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for full-polynomial BGV bootstrapping with Chen–Han lifting
polynomials (`bgvBootstrapChenHan`), specializing `bgvBootstrapWithDecodeErrorGame` to
`chenHanLiftPoly p`. -/
@[expose] noncomputable def bgvBootstrapChenHanDecodeErrorGame {d : ℕ} (q_in q₀ Q : ℕ)
    [NeZero q_in] [NeZero Q] (p e r b ksLen : ℕ)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d) : Game :=
  bgvBootstrapWithDecodeErrorGame (chenHanLiftPoly p) q_in q₀ Q p e r b ksLen
    secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw m

/-! ### 2. Four-Tail Union Bound, Sub-Gaussian Specialization, and Wrap-Around Sharpness -/

/-- Four-tail union bound for `bgvBootstrapChenHanDecodeErrorGame`: under prime `p`,
`q₀ ≡ q_in [MOD p ^ e]`, `Nat.Coprime p Q`, `Q ≤ 2 ^ (ksLen * b)`, the scaled quotient margin
`hmargin`, and `2 * bgvBootstrapChenHanNoise ... < Q`, decoding fails with probability at most
`δ_s + δ_in + ksLen * δ_rlk + d * δ_bk` (deriving `0 < q₀` from `hmargin` when `e ≥ 1`, while
`e = 0` is trivial in `ZMod 1`). -/
theorem succProbability_bgvBootstrapChenHanDecodeErrorGame_le
    {d q_in q₀ Q p e r b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hp : p.Prime) (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (d : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvBootstrapChenHanNoise d p e r b ksLen kskBd B_bk q₀ < Q)
    (δ_s δ_in δ_rlk δ_bk : ℝ≥0)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_rlk)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bgvBootstrapChenHanDecodeErrorGame q_in q₀ Q p e r b ksLen secretInLaw secretOutLaw
      inErrLaw rlkErrLaw bkErrLaw m).succProbability ≤
      δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk :=
  succProbability_bgvBootstrapWithDecodeErrorGame_le
    (degBd := fun ℓ => (ℓ - 1) * (p - 1) + 1) hp.two_le
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw m hmargin hQ
    δ_s δ_in δ_rlk δ_bk hs hin hrlk hbk

/-- Independent sub-Gaussian tail specialization for `bgvBootstrapChenHanDecodeErrorGame` with
distinct finite coordinate carriers, allowing `σ_s, σ_in, σ_rlk, σ_bk = 0` without positivity
hypotheses. -/
theorem succProbability_bgvBootstrapChenHanDecodeErrorGame_le_of_subgaussian
    {d q_in q₀ Q p e r b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    {Ω_s Ω_in Ω_rlk Ω_bk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_bk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (hp : p.Prime) (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (μ_in : Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin d → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (μ_bk : Fin d → PMF Ω_bk) (val_bk : Ω_bk → ℤ) (σ_bk : ℝ≥0)
    (hsub_s : ∀ k : Fin d, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s k).toMeasure)
    (hsub_in : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in k).toMeasure)
    (hsub_rlk : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk k).toMeasure)
    (hsub_bk : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k).toMeasure)
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (d : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvBootstrapChenHanNoise d p e r b ksLen kskBd B_bk q₀ < Q) :
    (bgvBootstrapChenHanDecodeErrorGame q_in q₀ Q p e r b ksLen
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun k => val_s (ω k))
      secretOutLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun k => val_in (ω k))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun k => val_rlk (ω k))
      ((Probability.PMF.pi μ_bk).map fun ω => Negacyclic.ofCoeffs fun k => val_bk (ω k))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
      (ksLen : ℝ≥0) * Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
      (d : ℝ≥0) * Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) :=
  succProbability_bgvBootstrapWithDecodeErrorGame_le_of_subgaussian
    (degBd := fun ℓ => (ℓ - 1) * (p - 1) + 1) hp.two_le
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len μ_s val_s σ_s secretOutLaw μ_in val_in σ_in μ_rlk val_rlk σ_rlk
    μ_bk val_bk σ_bk hsub_s hsub_in hsub_rlk hsub_bk m hmargin hQ

/-- Exact `= 1` modular wrap-around sharpness for `bgvBootstrapChenHanDecodeErrorGame`: shifting
any bounded input error law by `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)` when
`¬ p ^ e ∣ q_in` and `[NeZero d]` forces failure probability exactly `1`. -/
theorem succProbability_bgvBootstrapChenHanDecodeErrorGame_shift_eq_one
    {d q_in q₀ Q p e r b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero d] [NeZero q_in] [NeZero Q]
    (hp : p.Prime) (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b)) (hdvd : ¬ p ^ e ∣ q_in)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      2 * (p ^ r : ℤ) *
        ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in + q_in % p ^ e : ℕ) : ℤ) +
          (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (d : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvBootstrapChenHanNoise d p e r b ksLen kskBd B_bk q₀ < Q)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    (bgvBootstrapChenHanDecodeErrorGame q_in q₀ Q p e r b ksLen secretInLaw secretOutLaw
      (inErrLaw.map (· + e_shift)) rlkErrLaw bkErrLaw m).succProbability = 1 :=
  succProbability_bgvBootstrapWithDecodeErrorGame_shift_eq_one
    (degBd := fun ℓ => (ℓ - 1) * (p - 1) + 1) hp.two_le
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw m hmargin hQ
    hs hin hrlk hbk

/-! ### 3. Concrete Non-Degenerate and Boundary Witnesses -/

private noncomputable def witCHNCoinLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun k => if ω k then 1 else -1

private theorem witCHNCoinLaw_tail_zero {B : ℕ} (hB : 1 ≤ B) :
    witCHNCoinLaw.toOuterMeasure {p | ¬ ∀ k : Fin 2, |p.coeffs k| ≤ (B : ℤ)} ≤ 0 :=
  (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp => by
    rw [witCHNCoinLaw, PMF.support_map] at hp
    obtain ⟨ω, -, rfl⟩ := hp
    exact not_not.mpr fun k => by
      cases h : ω k <;> simp [h] <;> omega).le

private theorem pow_le_bgvHornerNoise (d T T_max b ksLen kskBd B : ℕ) :
    ∀ n : ℕ, (d * B) ^ n * (T / 2) ≤ bgvHornerNoise d T T_max b ksLen kskBd B n
  | 0 => by simp [bgvHornerNoise]
  | n + 1 =>
    calc (d * B) ^ (n + 1) * (T / 2)
        = d * B * ((d * B) ^ n * (T / 2)) := by
            rw [pow_succ']
            ring
      _ ≤ d * B * bgvHornerNoise d T T_max b ksLen kskBd B n :=
          Nat.mul_le_mul_left _ (pow_le_bgvHornerNoise d T T_max b ksLen kskBd B n)
      _ ≤ bgvHornerNoise d T T_max b ksLen kskBd B (n + 1) := by
          simp only [bgvHornerNoise]
          omega

private theorem witCHN_hQ_ok :
    2 * bgvBootstrapChenHanNoise 2 2 1 3 32 36 5 3 99 < 2 ^ 1152 - 1 := by
  let B1 := (904 + bgvHornerNoise 2 16 16 32 36 5 904 5) / 2
  let B2 := (B1 + bgvHornerNoise 2 8 16 32 36 5 B1 4) / 2
  let B3 := (B2 + bgvHornerNoise 2 4 16 32 36 5 B2 3) / 2
  have h1 : B1 < 2 ^ 87 := by
    dsimp only [B1]
    norm_num [bgvHornerNoise]
  have hKT {T : ℕ} (hT : T / 2 ≤ 8) : 16 * 36 * 2 * (2 ^ 32 - 1) * 5 + T / 2 ≤ 2 ^ 45 :=
    (Nat.add_le_add (by simp : 16 * 36 * 2 * (2 ^ 32 - 1) * 5 ≤ 16 * 36 * 2 * 2 ^ 32 * 5) hT).trans
      (by norm_num)
  have h2 : B2 < 2 ^ 355 := bgvHornerNoise_div_two_lt_pow (d := 2) (T := 8) (T_max := 16)
    (b := 32) (ksLen := 36) (kskBd := 5) (m := 87) (a := 91) (n := 4) (k := 355) (kT := 2)
    (kd := 1) (kKT := 45) (by decide) (by decide) (hKT (by decide)) (by decide) h1 (by decide)
    (by decide)
  have h3 : B3 < 2 ^ 1070 := bgvHornerNoise_div_two_lt_pow (d := 2) (T := 4) (T_max := 16)
    (b := 32) (ksLen := 36) (kskBd := 5) (m := 355) (a := 358) (n := 3) (k := 1070) (kT := 1)
    (kd := 1) (kKT := 45) (by decide) (by decide) (hKT (by decide)) (by decide) h2 (by decide)
    (by decide)
  have heq : bgvBootstrapChenHanNoise 2 2 1 3 32 36 5 3 99 = 2 * (113 + B3) := by
    dsimp only [bgvBootstrapChenHanNoise, bgvBootstrapNoiseWith, bgvDigitExtractNoiseWith,
      B3, B2, B1]
    norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow]
    rw [show bgvHomLinearPhaseNoise 2 16 16 3 = 904 by norm_num [bgvHomLinearPhaseNoise],
      show bgvHomLinearPhaseNoise 2 2 16 3 = 113 by norm_num [bgvHomLinearPhaseNoise],
      show (99 : ZMod 2).valMinAbs.natAbs = 1 by decide, one_mul]
  have h113 : 113 ≤ 2 ^ 1070 :=
    (by decide : 113 ≤ 2 ^ 7).trans (pow_le_pow_right₀ (by decide) (by decide : 7 ≤ 1070))
  have hfin : 2 * bgvBootstrapChenHanNoise 2 2 1 3 32 36 5 3 99 ≤ 2 ^ 1073 := by
    rw [heq]
    calc 2 * (2 * (113 + B3)) ≤ 2 * (2 * (2 ^ 1070 + 2 ^ 1070)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 (Nat.add_le_add h113 h3.le))
      _ = 2 ^ 1073 := by
          rw [← two_mul, ← mul_assoc, ← mul_assoc, show 2 * 2 * 2 = 2 ^ 3 by decide, ← pow_add]
  have hgap : 2 ^ 1073 < 2 ^ 1152 - 1 := by
    have hle : 2 ^ 1074 ≤ 2 ^ 1152 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdouble : 2 ^ 1073 + 2 ^ 1073 = 2 ^ 1074 := by rw [← two_mul, ← pow_succ']
    have hgt1 : 1 < 2 ^ 1073 :=
      (by decide : 1 < 2 ^ 1).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    omega
  exact Nat.lt_of_le_of_lt hfin hgap

private theorem witCHN_bt_exceeds_Q :
    2 ^ 1152 - 1 < 2 * bgvBootstrapNoise 2 2 1 3 32 36 5 3 99 := by
  let B1 := (904 + bgvHornerNoise 2 16 16 32 36 5 904 8) / 2
  let B2 := (B1 + bgvHornerNoise 2 8 16 32 36 5 B1 6) / 2
  let B3 := (B2 + bgvHornerNoise 2 4 16 32 36 5 B2 4) / 2
  have hstep_lb {T B n m k : ℕ} (hB : 2 ^ m ≤ B) (hn : (m + 1) * n = k) (hT : 2 ≤ T / 2) :
      2 ^ k ≤ (B + bgvHornerNoise 2 T 16 32 36 5 B n) / 2 := by
    have hpow := pow_le_bgvHornerNoise 2 T 16 32 36 5 B n
    have hmul : 2 ^ k ≤ (2 * B) ^ n := by
      calc 2 ^ k = (2 * 2 ^ m) ^ n := by rw [← pow_succ', ← pow_mul, hn]
        _ ≤ (2 * B) ^ n := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hB) n
    have h2 : 2 ^ k * 2 ≤ (2 * B) ^ n * (T / 2) := Nat.mul_le_mul hmul hT
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hB1 : 2 ^ 118 ≤ B1 := by
    dsimp only [B1]
    norm_num [bgvHornerNoise]
  have hB2 : 2 ^ 714 ≤ B2 := hstep_lb hB1 (by decide) (by decide)
  have hB3 : 2 ^ 2860 ≤ B3 := hstep_lb hB2 (by decide) (by decide)
  have heq : bgvBootstrapNoise 2 2 1 3 32 36 5 3 99 = 2 * (113 + B3) := by
    rw [bgvBootstrapNoise_eq_with]
    dsimp only [bgvBootstrapNoiseWith, bgvDigitExtractNoiseWith, B3, B2, B1]
    norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow]
    rw [show bgvHomLinearPhaseNoise 2 16 16 3 = 904 by norm_num [bgvHomLinearPhaseNoise],
      show bgvHomLinearPhaseNoise 2 2 16 3 = 113 by norm_num [bgvHomLinearPhaseNoise],
      show (99 : ZMod 2).valMinAbs.natAbs = 1 by decide, one_mul]
  have hgap : 2 ^ 1152 - 1 < 2 ^ 2860 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) Nat.one_pos)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hle : 2 ^ 2860 ≤ 2 * bgvBootstrapNoise 2 2 1 3 32 36 5 3 99 := by
    rw [heq]
    omega
  exact Nat.lt_of_lt_of_le hgap hle

private theorem witCHN_coprime_Q : Nat.Coprime 2 (2 ^ 1152 - 1) :=
  Nat.coprime_two_left.mpr ⟨2 ^ 1151 - 1, by
    have : 0 < 2 ^ 1151 := pow_pos (by decide) 1151
    rw [show (1152 : ℕ) = 1151 + 1 from rfl, pow_succ']
    omega⟩

private theorem witCHN_hQ_len : 2 ^ 1152 - 1 ≤ 2 ^ (36 * 32) := by
  rw [show 36 * 32 = 1152 from rfl]
  exact Nat.sub_le _ _

private theorem witCHN_neZero_Q : NeZero (2 ^ 1152 - 1) := ⟨Nat.ne_zero_of_lt witCHN_hQ_ok⟩

-- W1 (`< 1` sub-Gaussian self-bootstrapping at `Q = 2 ^ 1152 - 1`, `ksLen = 36, b = 32`):
-- Chen–Han degree `4 < 7` at `ℓ = 4`, Chen–Han fits inside `Q = 2 ^ 1152 - 1` while Beigel–Tarui
-- exceeds `Q` (hence strictly smaller noise bound), and fair `±1` coin secret/errors (`σ = 1`)
-- achieve failure probability strictly `< 1` on non-constant `m = ![0, 1]`.
private example :
    let m : Negacyclic (ZMod (2 ^ 1)) 2 := Negacyclic.ofCoeffs ![0, 1]
    let P (Q : ℕ) [NeZero Q] : Prop :=
      m.coeffs 0 ≠ m.coeffs 1 ∧
        (chenHanLiftPoly 2 4).natDegree = 4 ∧
        (chenHanLiftPoly 2 4).natDegree < (2 * 4 - 1) * (2 - 1) ∧
        bgvBootstrapChenHanNoise 2 2 1 3 32 36 5 3 99 <
          bgvBootstrapNoise 2 2 1 3 32 36 5 3 99 ∧
        Q < 2 * bgvBootstrapNoise 2 2 1 3 32 36 5 3 99 ∧
        (bgvBootstrapChenHanDecodeErrorGame 1001 99 Q 2 1 3 32 36
          witCHNCoinLaw PMF.pure witCHNCoinLaw witCHNCoinLaw witCHNCoinLaw m).succProbability < 1
    @P (2 ^ 1152 - 1) witCHN_neZero_Q := by
  intro m P
  suffices h : ∀ (Q : ℕ) [NeZero Q], 2 * bgvBootstrapChenHanNoise 2 2 1 3 32 36 5 3 99 < Q →
      Q < 2 * bgvBootstrapNoise 2 2 1 3 32 36 5 3 99 →
      Nat.Coprime 2 Q → Q ≤ 2 ^ (36 * 32) → P Q from
    @h (2 ^ 1152 - 1) witCHN_neZero_Q witCHN_hQ_ok witCHN_bt_exceeds_Q witCHN_coprime_Q
      witCHN_hQ_len
  intro Q _ hQ_ok hBT hcop hQ_len
  refine ⟨by decide, natDegree_chenHanLiftPoly_eq Nat.prime_two (by decide),
    natDegree_chenHanLiftPoly_lt_beigelTarui Nat.prime_two (by decide),
    by omega, hBT, ?_⟩
  have hle := succProbability_bgvBootstrapChenHanDecodeErrorGame_le_of_subgaussian
    (q_in := 1001) (q₀ := 99) (Q := Q) (p := 2) (e := 1) (r := 3) (b := 32)
    (ksLen := 36) (B_s := 2) (B_in := 2) (kskBd := 5) (B_bk := 3) Nat.prime_two (by decide)
    hcop hQ_len
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1 PMF.pure
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by decide) hQ_ok
  refine hle.trans_lt (NNReal.coe_lt_coe.mp ?_)
  have h4 := Real.exp_le_half_pow 4 (x := -((2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) (by norm_num)
  have h8 := Real.exp_le_half_pow 8 (x := -((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) (by norm_num)
  have h18 := Real.exp_le_half_pow 18 (x := -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    (by norm_num)
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_one, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  norm_num at h4 h8 h18 ⊢
  linarith

-- W2 (`= 1` wrap-around sharpness with independent key-switching `s_out ← witCHNCoinLaw`):
-- exact failure probability `1` under input error shift `((1001 / 2 : ℕ) : ℤ) • 1` at the same
-- parameters with non-constant `m = ![1, 1]`, uniform masks, and random `±1` coin secrets/errors.
private example :
    let m : Negacyclic (ZMod (2 ^ 1)) 2 := Negacyclic.ofCoeffs ![1, 1]
    let e_shift : Negacyclic ℤ 2 := ((1001 / 2 ^ 1 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    let P (Q : ℕ) [NeZero Q] : Prop :=
      m ≠ 0 ∧
        (bgvBootstrapChenHanDecodeErrorGame 1001 99 Q 2 1 3 32 36
          witCHNCoinLaw (fun _ => witCHNCoinLaw) (witCHNCoinLaw.map (· + e_shift))
          witCHNCoinLaw witCHNCoinLaw m).succProbability = 1
    @P (2 ^ 1152 - 1) witCHN_neZero_Q := by
  intro m e_shift P
  suffices h : ∀ (Q : ℕ) [NeZero Q], 2 * bgvBootstrapChenHanNoise 2 2 1 3 32 36 5 3 99 < Q →
      Nat.Coprime 2 Q → Q ≤ 2 ^ (36 * 32) → P Q from
    @h (2 ^ 1152 - 1) witCHN_neZero_Q witCHN_hQ_ok witCHN_coprime_Q witCHN_hQ_len
  intro Q _ hQ_ok hcop hQ_len
  refine ⟨by decide,
    succProbability_bgvBootstrapChenHanDecodeErrorGame_shift_eq_one
      (q_in := 1001) (q₀ := 99) (Q := Q) (p := 2) (e := 1) (r := 3) (b := 32)
      (ksLen := 36) (B_s := 1) (B_in := 1) (kskBd := 5) (B_bk := 3) Nat.prime_two (by decide)
      hcop hQ_len (by decide) witCHNCoinLaw (fun _ => witCHNCoinLaw) witCHNCoinLaw
      witCHNCoinLaw witCHNCoinLaw m (by decide) hQ_ok
      (witCHNCoinLaw_tail_zero (by decide)) (witCHNCoinLaw_tail_zero (by decide))
      (witCHNCoinLaw_tail_zero (by decide)) (witCHNCoinLaw_tail_zero (by decide))⟩

-- W3 (Boundary witnesses): `e = 0` (`ZMod 1` subsingleton) gives exact failure probability `0`, and
-- `d = 0` gives exact failure probability `0` while also instantiating `_le_of_subgaussian` at
-- `σ_s = σ_in = σ_rlk = σ_bk = 0` with no positivity hypothesis.
private example :
    let m0 : Negacyclic (ZMod (2 ^ 0)) 2 := 0
    let m_d0 : Negacyclic (ZMod (2 ^ 1)) 0 := 0
    (bgvBootstrapChenHanDecodeErrorGame 1001 99 5 2 0 3 3 1
      witCHNCoinLaw PMF.pure witCHNCoinLaw witCHNCoinLaw witCHNCoinLaw m0).succProbability = 0 ∧
      (bgvBootstrapChenHanDecodeErrorGame (d := 0) 9 9 1 2 1 3 0 0
        (PMF.pure 0) PMF.pure (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) m_d0).succProbability = 0 ∧
      (bgvBootstrapChenHanDecodeErrorGame (d := 0) 9 9 1 2 1 3 0 0
        ((Probability.PMF.pi (fun _ : Fin 0 => PMF.uniformOfFintype Bool)).map
          fun ω => Negacyclic.ofCoeffs fun k => if ω k then (1 : ℤ) else -1)
        PMF.pure
        ((Probability.PMF.pi (fun _ : Fin 0 => PMF.uniformOfFintype Bool)).map
          fun ω => Negacyclic.ofCoeffs fun k => if ω k then (1 : ℤ) else -1)
        ((Probability.PMF.pi (fun _ : Fin 0 => PMF.uniformOfFintype Bool)).map
          fun ω => Negacyclic.ofCoeffs fun k => if ω k then (1 : ℤ) else -1)
        ((Probability.PMF.pi (fun _ : Fin 0 => PMF.uniformOfFintype Bool)).map
          fun ω => Negacyclic.ofCoeffs fun k => if ω k then (1 : ℤ) else -1)
        m_d0).succProbability = 0 := by
  intro m0 m_d0
  have he0 := succProbability_bgvBootstrapChenHanDecodeErrorGame_le
    (q_in := 1001) (q₀ := 99) (Q := 5) (p := 2) (e := 0) (r := 3) (b := 3) (ksLen := 1)
    (B_s := 1) (B_in := 1) (kskBd := 1) (B_bk := 1)
    Nat.prime_two (by decide) (by decide) (by decide)
    witCHNCoinLaw PMF.pure witCHNCoinLaw witCHNCoinLaw witCHNCoinLaw m0 (by decide) (by decide)
    0 0 0 0
    (witCHNCoinLaw_tail_zero (by decide)) (witCHNCoinLaw_tail_zero (by decide))
    (witCHNCoinLaw_tail_zero (by decide)) (witCHNCoinLaw_tail_zero (by decide))
  have hpure0 : (PMF.pure (0 : Negacyclic ℤ 0)).toOuterMeasure
      {p | ¬ ∀ k : Fin 0, |p.coeffs k| ≤ ((0 : ℕ) : ℤ)} ≤ 0 := by
    rw [show {p : Negacyclic ℤ 0 | ¬ ∀ k : Fin 0, |p.coeffs k| ≤ ((0 : ℕ) : ℤ)} = ∅ by
      ext
      simp]
    simp
  have hd0 := succProbability_bgvBootstrapChenHanDecodeErrorGame_le
    (d := 0) (q_in := 9) (q₀ := 9) (Q := 1) (p := 2) (e := 1) (r := 3) (b := 0) (ksLen := 0)
    (B_s := 0) (B_in := 0) (kskBd := 0) (B_bk := 0)
    Nat.prime_two (by decide) (by decide) (by decide)
    (PMF.pure 0) PMF.pure (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) m_d0 (by decide) (by decide)
    0 0 0 0 hpure0 hpure0 hpure0 hpure0
  have hsub0 := succProbability_bgvBootstrapChenHanDecodeErrorGame_le_of_subgaussian
    (d := 0) (q_in := 9) (q₀ := 9) (Q := 1) (p := 2) (e := 1) (r := 3) (b := 0) (ksLen := 0)
    (B_s := 0) (B_in := 0) (kskBd := 0) (B_bk := 0)
    Nat.prime_two (by decide) (by decide) (by decide)
    (fun _ : Fin 0 => PMF.uniformOfFintype Bool) (fun x : Bool => if x then 1 else -1) 0 PMF.pure
    (fun _ : Fin 0 => PMF.uniformOfFintype Bool) (fun x : Bool => if x then 1 else -1) 0
    (fun _ : Fin 0 => PMF.uniformOfFintype Bool) (fun x : Bool => if x then 1 else -1) 0
    (fun _ : Fin 0 => PMF.uniformOfFintype Bool) (fun x : Bool => if x then 1 else -1) 0
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
    m_d0 (by decide) (by decide)
  exact ⟨le_antisymm (by simpa using he0) bot_le,
    le_antisymm (by simpa using hd0) bot_le,
    by simpa using hsub0⟩

end Cslib.Crypto.RLWE.BGV
