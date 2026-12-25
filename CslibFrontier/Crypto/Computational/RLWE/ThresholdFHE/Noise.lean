/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Shared Probabilistic Game and Sub-Gaussian Tail Helpers for Threshold FHE

Scheme-agnostic probabilistic game bounds and subset-restricted entrywise `ℓ_∞` sub-Gaussian
union bounds shared across threshold FHE decryption-error games (BFV, BGV, and CKKS). Background:
sub-Gaussian tail bounds [Hoeffding1963, Vershynin2018].

1. **Five-stage game reduction helpers** (`succProbability_shamir2_le_of_clean`,
   `succProbability_shamir2_eq_one_of_fail`): bound the success probability of a 5-stage
   independent-sampling game `pS → pR → pA → pE → pSm` by `δE + δSm` from two tail events on
   `(pE, pSm)`, or prove exact `= 1` when the predicate returns `true` on every supported tuple.
2. **Subset-restricted sub-Gaussian polynomial-vector tails**
   (`polyVec_subset_tail_subgaussian_le`): bounds the probability that any participating party
   `i ∈ S` in an independent product polynomial-vector law exceeds `B` in `ℓ_∞` norm by
   `(S.card * d) * (2 * exp (-(B + 1)² / (2 * σ²)))`, depending only on `S.card` rather than the
   full index type.

## Scope

* All lemmas are independent of any concrete FHE scheme (BFV, BGV, or CKKS) and import no scheme
  definitions.
* In `polyVec_subset_tail_subgaussian_le`, no positivity assumption is placed on `σ : ℝ≥0`; at
  `σ = 0`, Lean's real division yields `-(B + 1)² / 0 = 0`, so `2 * exp 0 = 2`, giving a valid
  trivial upper bound (matching `CslibFrontier.Probability.Product.SubGaussian`).

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamir2_le_of_clean`: generic 2-tail union bound
  for 5-stage games `pS → pR → pA → pE → pSm`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamir2_eq_one_of_fail`: exact `= 1` criterion
  for 5-stage games `pS → pR → pA → pE → pSm` failing on every supported tuple.
* `Cslib.Crypto.RLWE.ThresholdFHE.polyVec_subset_tail_subgaussian_le`: subset-restricted `ℓ_∞`
  sub-Gaussian tail bound over `i ∈ S`.

## References

Background references only.

* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open scoped ENNReal NNReal

/-- Generic 2-tail union bound for 5-stage games `pS → pR → pA → pE → pSm` returning `false`
whenever both `goodE e` and `goodSm e_sm` hold. -/
theorem succProbability_shamir2_le_of_clean {α β γ ε ζ : Type*}
    (pS : PMF α) (pR : PMF β) (pA : PMF γ) (pE : PMF ε) (pSm : PMF ζ)
    (goodE : ε → Prop) (goodSm : ζ → Prop) (fail : α → β → γ → ε → ζ → Bool)
    (hclean : ∀ s r a e e_sm, goodE e → goodSm e_sm → fail s r a e e_sm = false)
    {δE δSm : ℝ≥0}
    (hE : pE.toOuterMeasure {e | ¬ goodE e} ≤ δE)
    (hSm : pSm.toOuterMeasure {e_sm | ¬ goodSm e_sm} ≤ δSm) :
    Game.succProbability (pS.bind fun s => pR.bind fun r => pA.bind fun a =>
      pE.bind fun e => pSm.map fun e_sm => fail s r a e e_sm) ≤ δE + δSm := by
  have houter : (pS.bind fun s => pR.bind fun r => pA.bind fun a =>
      pE.bind fun e => pSm.map fun e_sm => fail s r a e e_sm).toOuterMeasure {true} ≤
      (δE : ℝ≥0∞) + δSm := by
    refine (PMF.toOuterMeasure_bind_le_add pS _ ∅ {true} ((δE : ℝ≥0∞) + δSm)
      fun s _ _ => ?_).trans_eq (by simp)
    refine (PMF.toOuterMeasure_bind_le_add pR _ ∅ {true} ((δE : ℝ≥0∞) + δSm)
      fun r _ _ => ?_).trans_eq (by simp)
    refine (PMF.toOuterMeasure_bind_le_add pA _ ∅ {true} ((δE : ℝ≥0∞) + δSm)
      fun a _ _ => ?_).trans_eq (by simp)
    refine (PMF.toOuterMeasure_bind_le_add pE _ {e | ¬ goodE e} {true} (δSm : ℝ≥0∞)
      fun e _ he => ?_).trans (add_le_add hE le_rfl)
    refine le_trans ?_ hSm
    rw [PMF.toOuterMeasure_map_apply]
    refine MeasureTheory.OuterMeasure.mono _ fun e_sm hesm hgood => ?_
    have htrue : fail s r a e e_sm = true := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hesm
    rw [hclean s r a e e_sm (not_not.mp he) hgood] at htrue
    exact Bool.false_ne_true htrue
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  ennreal_to_nnreal [Game.succProbability] using houter

/-- Exact `= 1` criterion for 5-stage games `pS → pR → pA → pE → pSm` whose outcome is `true`
on every supported tuple. -/
theorem succProbability_shamir2_eq_one_of_fail {α β γ ε ζ : Type*}
    (pS : PMF α) (pR : PMF β) (pA : PMF γ) (pE : PMF ε) (pSm : PMF ζ)
    (fail : α → β → γ → ε → ζ → Bool)
    (hfail : ∀ s ∈ pS.support, ∀ r ∈ pR.support, ∀ a ∈ pA.support,
      ∀ e ∈ pE.support, ∀ e_sm ∈ pSm.support, fail s r a e e_sm = true) :
    Game.succProbability (pS.bind fun s => pR.bind fun r => pA.bind fun a =>
      pE.bind fun e => pSm.map fun e_sm => fail s r a e e_sm) = 1 := by
  have hpure : (pS.bind fun s => pR.bind fun r => pA.bind fun a =>
      pE.bind fun e => pSm.map fun e_sm => fail s r a e e_sm) = PMF.pure true :=
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun r hr =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun a ha =>
          Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he =>
            Probability.PMF.map_eq_pure_iff.mpr fun e_sm hsm =>
              hfail s hs r hr a ha e he e_sm hsm
  rw [hpure]
  simp [Game.succProbability]

/-- Subset-restricted entrywise `ℓ_∞` tail bound for a finite indexed family `ι → Negacyclic ℤ d`
of polynomials with independent sub-Gaussian coefficients on `S`: bounds the probability that any
party `i ∈ S` has a coefficient exceeding `B` in absolute value by
`(S.card * d) * (2 * exp (-(B + 1)² / (2 * σ²)))`. -/
theorem polyVec_subset_tail_subgaussian_le {ι : Type*} [Fintype ι] {d B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (S : Finset ι)
    (μ : ι × Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ i ∈ S, ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ (i, j)).toMeasure) :
    ((PMF.pi μ).map fun ω i => Negacyclic.ofCoeffs fun j => val (ω (i, j))).toOuterMeasure
        {e_sm | ¬ ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B : ℤ)} ≤
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  classical
  let δ : ℝ := 2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))
  let bad (idx : ι × Fin d) : Set Ω :=
    if idx.1 ∈ S then {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|} else ∅
  let φ : (ι × Fin d → Ω) → (ι → Negacyclic ℤ d) :=
    fun ω i => Negacyclic.ofCoeffs fun j => val (ω (i, j))
  have hsub_ev : φ ⁻¹' {e_sm | ¬ ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B : ℤ)} ⊆
      {ω | ∃ idx, ω idx ∈ bad idx} := fun ω hω => by
    simp only [φ, Set.mem_preimage, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨i, hi, j, hij⟩ := hω
    refine ⟨(i, j), ?_⟩
    simp only [bad, hi, ↓reduceIte, Set.mem_ofPred_eq]
    exact_mod_cast show (B : ℤ) + 1 ≤ |val (ω (i, j))| by omega
  have hmono : ((PMF.pi μ).map φ).toOuterMeasure
        {e_sm | ¬ ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B : ℤ)} ≤
      (PMF.pi μ).toOuterMeasure {ω | ∃ idx, ω idx ∈ bad idx} := by
    rw [PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ hsub_ev
  have hsum := toOuterMeasure_pi_exists_le μ bad
  ennreal_to_real at hmono hsum
  have hterm : ∑ idx : ι × Fin d, ((μ idx).toOuterMeasure (bad idx)).toReal ≤
      ((S.card * d : ℕ) : ℝ) * δ := by
    calc ∑ idx : ι × Fin d, ((μ idx).toOuterMeasure (bad idx)).toReal
        = ∑ idx ∈ S ×ˢ (Finset.univ : Finset (Fin d)),
            ((μ idx).toOuterMeasure {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|}).toReal := by
          have hfilt : (Finset.univ : Finset (ι × Fin d)).filter (fun idx => idx.1 ∈ S) =
              S ×ˢ (Finset.univ : Finset (Fin d)) := by
            ext ⟨i, j⟩
            simp
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun idx _ => ?_
          by_cases hi : idx.1 ∈ S <;> simp [bad, hi]
      _ ≤ ∑ _idx ∈ S ×ˢ (Finset.univ : Finset (Fin d)), δ :=
          Finset.sum_le_sum fun ⟨i, j⟩ hidx => by
            have hi : i ∈ S := (Finset.mem_product.mp hidx).1
            simpa only [δ, NNReal.coe_pow] using
              toOuterMeasure_abs_ge_toReal_le (μ (i, j)) (fun x => (val x : ℝ)) (σ ^ 2)
                (Nat.cast_nonneg (B + 1)) (hsub i hi j)
      _ = ((S.card * d : ℕ) : ℝ) * δ := by
          simp [Finset.card_product, nsmul_eq_mul]
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((hmono.trans hsum).trans hterm)

end Cslib.Crypto.RLWE.ThresholdFHE
