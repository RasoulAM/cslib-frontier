/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Bootstrap
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Refresh Error Games and Multi-Query Simulation for Multi-Key Bootstrapping

Companion to `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean` providing
probabilistic decoding- and slot-error games with sub-Gaussian tails and exact `= 1` shift
failures, together with `K`-query proper-coalition statistical simulation of combined mod-`q`
refresh views for `n`-party multi-key collective refresh (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [Hoeffding1963], [Vershynin2018]).

1. **Multi-key BFV collective refresh error game** (`mkBfvRefreshDecodeErrorGame`,
   `succProbability_mkBfvRefreshDecodeErrorGame_le`,
   `succProbability_mkBfvRefreshDecodeErrorGame_le_of_subgaussian`,
   `succProbability_mkBfvRefreshDecodeErrorGame_shift_eq_one`): short-circuits `d = 0 ∨ n = 0 ∨
   t ≤ 1` to `PMF.pure false` without `[NeZero t]` (deriving it when `¬ t ≤ 1`), proves a 3-tail
   union bound `δ_e + δ₀ + δ₁` and sub-Gaussian corollary (allowing `σ_* = 0` without positivity
   hypotheses) over random input noise, mod-`q` smudging, mod-`Q` noise, uniform plaintext masks,
   and `PMF.iid` decryption smudging noise, and proves exact `= 1` failure under the all-ones
   overflow shift when `1 < t`, `t ∣ q`.
2. **Multi-key BGV collective refresh error game** (`mkBgvRefreshDecodeErrorGame`,
   `succProbability_mkBgvRefreshDecodeErrorGame_le`,
   `succProbability_mkBgvRefreshDecodeErrorGame_le_of_subgaussian`,
   `succProbability_mkBgvRefreshDecodeErrorGame_shift_eq_one`): short-circuits `d = 0 ∨ n = 0 ∨
   t ≤ 1` to `PMF.pure false`, proves the 3-tail, sub-Gaussian, and exact `= 1` shift-failure
   bounds directly without `[NeZero t]` (deriving it from `¬ t ≤ 1` or `hq`), using the
   all-`⌊q / t⌋` mod-`q` wrap-around shift when `¬ t ∣ q`.
3. **Multi-key CKKS collective refresh slot-error game** (`mkCkksRefreshErrorGame`,
   `succProbability_mkCkksRefreshErrorGame_le`,
   `succProbability_mkCkksRefreshErrorGame_le_of_subgaussian`,
   `succProbability_mkCkksRefreshErrorGame_shift_eq_one`): derives `d ≠ 0` from
   `j : Fin (d / 2)`, short-circuits `n = 0` to `PMF.pure false`, bounds the centered-lift
   slot error at `η = 1`, and proves exact `= 1` exceedance under constant shift `(K : ℤ) • 1`.
4. **`K`-query multi-refresh combined mod-`q` simulation** (`MultiMKRefreshModQView`,
   `multiMKRefreshModQRealView`, `multiMKRefreshModQSimView`,
   `multiMKRefreshModQView_closeTo_of_ne_univ`, `multiMKBfvRefreshModQRealView`,
   `multiMKBfvRefreshModQSimView`, `multiMKBfvRefreshModQView_closeTo_of_ne_univ`): composes
   `mkRefreshModQView_closeTo_of_ne_univ` and `mkBfvRefreshModQView_closeTo_of_ne_univ` over
   `K` independent refresh executions via `CloseTo.piFin_sum`.

## Scope

* As in `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean`, simulation covers the
  **combined** mod-`q` value `mkCombine ct h₀` paired with corrupt parties' coins `(u_i, e₀_i)`
  across `K` independent refresh executions against a static passive coalition `C`
  (`C ≠ Finset.univ` when `K ≠ 0`; not individual honest shares or accompanying mod-`Q` shares).
* The error games fix `(s, s', a, a')` and integrate over independent input noise, mod-`q`
  smudging, mod-`Q` noise, uniform refresh masks, and (for BFV/BGV) `PMF.iid` decryption smudging
  noise in `[-B_sm, B_sm]^d`.
* In all sub-Gaussian corollaries, allowing `σ_* = 0` without positivity hypotheses relies on
  Lean's division-by-zero convention (`-(B + 1)² / 0 = 0`, giving `2 * exp 0 = 2`).
* All `Game` and `PMF`-valued views are `noncomputable`. Computational RLWE security of mod-`Q`
  shares, individual honest share privacy, adaptive queries, active corruptions, and circular
  security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshDecodeErrorGame`: failure-event `Game` for 1-round
  multi-key BFV collective refresh decoding error.
* `Cslib.Crypto.RLWE.MultiKey.mkBgvRefreshDecodeErrorGame`: failure-event `Game` for 1-round
  multi-key BGV collective refresh decoding error (`η = t`).
* `Cslib.Crypto.RLWE.MultiKey.mkCkksRefreshErrorGame`: failure-event `Game` for 1-round multi-key
  CKKS collective refresh slot error (`η = 1`).
* `Cslib.Crypto.RLWE.MultiKey.MultiMKRefreshModQView`,
  `Cslib.Crypto.RLWE.MultiKey.multiMKRefreshModQRealView`,
  `Cslib.Crypto.RLWE.MultiKey.multiMKRefreshModQSimView`,
  `Cslib.Crypto.RLWE.MultiKey.multiMKBfvRefreshModQRealView`,
  `Cslib.Crypto.RLWE.MultiKey.multiMKBfvRefreshModQSimView`: `K`-query combined mod-`q` view type
  and real/simulated distributions for `η`-scaled and BFV multi-key refresh.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBfvRefreshDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBfvRefreshDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBfvRefreshDecodeErrorGame_shift_eq_one`: 3-tail,
  sub-Gaussian, and exact `= 1` overflow bounds for `mkBfvRefreshDecodeErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBgvRefreshDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBgvRefreshDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBgvRefreshDecodeErrorGame_shift_eq_one`: 3-tail,
  sub-Gaussian, and exact `= 1` wrap-around bounds for `mkBgvRefreshDecodeErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCkksRefreshErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCkksRefreshErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCkksRefreshErrorGame_shift_eq_one`: 3-tail,
  sub-Gaussian, and exact `= 1` slot-shift bounds for `mkCkksRefreshErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.multiMKRefreshModQView_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.multiMKBfvRefreshModQView_closeTo_of_ne_univ`: `K`-query combined
  mod-`q` `CloseTo` simulation bounds for any proper coalition `C ≠ Finset.univ`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption
  without Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT, vol. 6, no. 3,
  pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics,
  vol. 47, Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS
open Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open Cslib.Crypto.RLWE.ThresholdFHE (polyUniformPMF refreshShare1 refreshNoiseBound
  bfvRefreshShare1 bfvRefreshNoiseBound)
open scoped BigOperators ENNReal NNReal

private theorem succProbability_mkRefresh_le {α β γ U S : Type*}
    (pA : PMF α) (pB : PMF β) (pC : PMF γ) (pU : PMF U) (pS : PMF S)
    (goodA : α → Prop) (goodB : β → Prop) (goodC : γ → Prop)
    (fail : α → β → γ → U → S → Bool)
    (hclean : ∀ a b c u sm, goodA a → goodB b → goodC c → u ∈ pU.support → sm ∈ pS.support →
      fail a b c u sm = false)
    {δA δB δC : ℝ≥0}
    (hA : pA.toOuterMeasure {a | ¬ goodA a} ≤ δA)
    (hB : pB.toOuterMeasure {b | ¬ goodB b} ≤ δB)
    (hC : pC.toOuterMeasure {c | ¬ goodC c} ≤ δC) :
    Game.succProbability (pA.bind fun a => pB.bind fun b => pC.bind fun c =>
      pU.bind fun u => pS.map fun sm => fail a b c u sm) ≤ δA + δB + δC := by
  have heq : (pA.bind fun a => pB.bind fun b => pC.bind fun c =>
      pU.bind fun u => pS.map fun sm => fail a b c u sm) =
      (pA.bind fun a => pB.bind fun b => pC.bind fun c =>
        (pU.bind fun u => pS.map fun sm => (u, sm)).map fun p => fail a b c p.1 p.2) := by
    simp only [_root_.PMF.map_bind, _root_.PMF.map_comp, Function.comp_def]
  rw [heq]
  refine succProbability_threeTail_le_of_clean _ _ _ _ _ _ _ _
    (fun a b c p ha hb hc hp => ?_) hA hB hC
  rw [_root_.PMF.mem_support_bind_iff] at hp
  obtain ⟨u, hu, hp⟩ := hp
  rw [_root_.PMF.mem_support_map_iff] at hp
  obtain ⟨sm, hsm, rfl⟩ := hp
  exact hclean a b c u sm ha hb hc hu hsm

private theorem succProbability_mkRefresh_eq_one {α β γ U S : Type*}
    (pA : PMF α) (pB : PMF β) (pC : PMF γ) (pU : PMF U) (pS : PMF S)
    (fail : α → β → γ → U → S → Bool)
    (hfail : ∀ a ∈ pA.support, ∀ b ∈ pB.support, ∀ c ∈ pC.support,
      ∀ u ∈ pU.support, ∀ sm ∈ pS.support, fail a b c u sm = true) :
    Game.succProbability (pA.bind fun a => pB.bind fun b => pC.bind fun c =>
      pU.bind fun u => pS.map fun sm => fail a b c u sm) = 1 :=
  Game.succProbability_eq_one_iff.mpr <|
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun a ha =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun b hb =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun c hc =>
          Probability.PMF.bind_eq_pure_of_forall_mem_support fun u hu =>
            Probability.PMF.map_eq_pure_iff.mpr fun sm hsm =>
              hfail a ha b hb c hc u hu sm hsm

/-! ### 1. Multi-Key BFV Collective Refresh Decoding-Error Game -/

/-- Failure-event `Game` for 1-round multi-key BFV collective refresh decoding error:
short-circuits `d = 0 ∨ n = 0 ∨ t ≤ 1` to `PMF.pure false`, and otherwise integrates
`decide (bfvDecrypt t ct_out ... ≠ m)` over input error `errLaw`, mod-`q` smudging `e₀Law`,
mod-`Q` noise `e₁Law`, uniform plaintext masks in `Negacyclic (ZMod t) d`, and `PMF.iid`
decryption smudging noise in `[-B_sm, B_sm]^d`. -/
@[expose] noncomputable def mkBfvRefreshDecodeErrorGame {n d t q Q : ℕ}
    (B_sm : ℕ) (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  if hdeg : d = 0 ∨ n = 0 ∨ t ≤ 1 then
    _root_.PMF.pure false
  else
    have : NeZero t := ⟨by omega⟩
    errLaw.bind fun e => e₀Law.bind fun e₀ => e₁Law.bind fun e₁ =>
      (piFintype fun _ : Fin n => uniformOfFintype (Negacyclic (ZMod t) d)).bind fun u =>
        (Probability.PMF.iid (polyUniformPMF d B_sm) n).map fun e_sm =>
          let ct : MKCiphertext n d q :=
            ⟨a, castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e) + ∑ i : Fin n, a i * s i⟩
          let ct' := mkBfvRefreshCombine t ct a'
            (fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i))
            (fun i => bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i))
          decide (bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s' i) (e_sm i)) ≠ m)

/-- Three-tail union bound for `mkBfvRefreshDecodeErrorGame`, guarding all noise and threshold
premises sharply on `¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →`. -/
theorem succProbability_mkBfvRefreshDecodeErrorGame_le {n d t q Q B_sm B_e B₀ B₁ : ℕ}
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q)
    (hQ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      2 * (t * (bfvRefreshNoiseBound t Q n B₁ + n * B_sm) + (Q % t) * (t - 1)) < Q)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      e₀Law.toOuterMeasure {e₀ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      e₁Law.toOuterMeasure
        {e₁ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (mkBfvRefreshDecodeErrorGame B_sm s s' a a' errLaw e₀Law e₁Law m).succProbability ≤
      if d = 0 ∨ n = 0 ∨ t ≤ 1 then 0 else δ_e + δ₀ + δ₁ := by
  by_cases hdeg : d = 0 ∨ n = 0 ∨ t ≤ 1
  · simp [mkBfvRefreshDecodeErrorGame, hdeg, Game.succProbability]
  · have : NeZero t := ⟨by omega⟩
    simp only [mkBfvRefreshDecodeErrorGame, hdeg, ↓reduceDIte]
    refine succProbability_mkRefresh_le _ _ _ _ _ _ _ _ _
      (fun e e₀ e₁ u e_sm he he₀ he₁ _ hsm => ?_) (htail_e hdeg) (htail₀ hdeg) (htail₁ hdeg)
    let ct : MKCiphertext n d q :=
      ⟨a, castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e) + ∑ i : Fin n, a i * s i⟩
    have hdec := mkBfvRefresh_decrypt_eq s s' a' ct m e u e₀ e₁ e_sm
      (add_sub_cancel_right _ _) he he₀ he₁ (mem_support_iid_polyUniform hsm)
      (fun _ => hq hdeg) (fun _ => hQ hdeg)
    simp only [ct, hdec, ne_eq, not_true_eq_false, decide_false]

/-- Sub-Gaussian exponential tail corollary for `mkBfvRefreshDecodeErrorGame` (allowing
`σ_* = 0` without positivity hypotheses). -/
theorem succProbability_mkBfvRefreshDecodeErrorGame_le_of_subgaussian
    {n d t q Q B_sm B_e B₀ B₁ : ℕ} {Ω_e Ω₀ Ω₁ : Type*}
    [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      ∀ k, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e k).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      ∀ idx, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ idx).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      ∀ idx, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ idx).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q)
    (hQ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      2 * (t * (bfvRefreshNoiseBound t Q n B₁ + n * B_sm) + (Q % t) * (t - 1)) < Q) :
    (mkBfvRefreshDecodeErrorGame B_sm s s' a a'
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun k => val_e (ω k))
      ((Probability.PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun k => val₀ (ω (i, k)))
      ((Probability.PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun k => val₁ (ω (i, k)))
      m).succProbability ≤
      if d = 0 ∨ n = 0 ∨ t ≤ 1 then 0 else
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_mkBfvRefreshDecodeErrorGame_le s s' a a' _ _ _ m hq hQ
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e h))
    (fun h => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ₀ val₀ σ₀ B₀ (hsub₀ h))
    (fun h => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ (hsub₁ h))

/-- Exact `= 1` decoding failure for `mkBfvRefreshDecodeErrorGame` under the all-ones plaintext
overflow shift `e_shift = (BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)` when
`n ≠ 0`, `1 < t`, and `t ∣ q`. -/
theorem succProbability_mkBfvRefreshDecodeErrorGame_shift_eq_one {n d t q Q B_sm B₀ B₁ : ℕ}
    [NeZero d] (hn : n ≠ 0) (ht : 1 < t) (htq : t ∣ q)
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t * (n * B₀)) < q)
    (hQ : 2 * (t * (bfvRefreshNoiseBound t Q n B₁ + n * B_sm) + (Q % t) * (t - 1)) < Q) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)
    (mkBfvRefreshDecodeErrorGame B_sm s s' a a' (_root_.PMF.pure e_shift) e₀Law e₁Law
      m).succProbability = 1 := by
  intro e_shift
  have : NeZero t := ⟨by omega⟩
  have hdeg : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) := by
    have := NeZero.pos d
    omega
  simp only [mkBfvRefreshDecodeErrorGame, hdeg, ↓reduceDIte]
  refine succProbability_mkRefresh_eq_one _ _ _ _ _ _ fun e he e₀ he₀ e₁ he₁ u _ e_sm hsm => ?_
  rw [_root_.PMF.mem_support_pure_iff] at he
  subst he
  let oneT : Negacyclic (ZMod t) d := Negacyclic.ofCoeffs fun _ => (1 : ZMod t)
  have hplain_one : BFV.plainLift oneT = Negacyclic.ofCoeffs fun _ => (1 : ℤ) := by
    have : Fact (1 < t) := ⟨ht⟩
    ext k
    rw [BFV.coeffs_plainLift, Negacyclic.coeffs_ofCoeffs, ZMod.val_one]
    rfl
  obtain ⟨hshift, _⟩ := BFV.phase_encrypt_add_shift (q := q) (B := 0)
    (0 : Negacyclic (ZMod q) d) 0 0 (fun _ => by simp) m oneT
  simp only [zero_add, Nat.mod_eq_zero_of_dvd htq, Nat.cast_zero, zero_smul, sub_zero,
    BFV.phase_encrypt] at hshift
  let ct : MKCiphertext n d q :=
    ⟨a, castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e_shift) + ∑ i : Fin n, a i * s i⟩
  have hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m + oneT) + 0) := by
    rw [add_zero, show ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e_shift) from
      add_sub_cancel_right _ _,
      show e_shift = (BFV.delta q t : ℤ) • BFV.plainLift oneT from by rw [hplain_one]]
    exact hshift
  have hdec := mkBfvRefresh_decrypt_eq (B_e := 0) s s' a' ct (m + oneT) 0 u e₀ e₁ e_sm hph
    (fun _ => by simp) (h₀ e₀ he₀) (h₁ e₁ he₁) (mem_support_iid_polyUniform hsm)
    (fun _ => by
      simpa only [zero_add, Nat.mod_eq_zero_of_dvd htq, mul_zero, add_zero, zero_mul] using hq)
    (fun _ => hQ)
  have hne : m + oneT ≠ m := fun h => by
    have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) h
    simp only [Negacyclic.coeffs_add, Pi.add_apply, oneT, add_eq_left,
      ZMod.one_eq_zero_iff] at h0
    exact ht.ne' h0
  have hdec' := by simpa only [ct] using hdec
  simpa only [hdec', ne_eq, decide_eq_true_eq] using hne

/-! ### 2. Multi-Key BGV Collective Refresh Decoding-Error Game -/

/-- Failure-event `Game` for 1-round multi-key BGV collective refresh decoding error (`η = t`):
short-circuits `d = 0 ∨ n = 0 ∨ t ≤ 1` to `PMF.pure false`, and otherwise integrates
`decide (bgvDecrypt t ct_out ... ≠ m)` over input error `errLaw`, mod-`q` smudging `e₀Law`,
mod-`Q` noise `e₁Law`, uniform integer masks in `[-B_u, B_u]^d`, and `PMF.iid` decryption
smudging noise in `[-B_sm, B_sm]^d`. -/
@[expose] noncomputable def mkBgvRefreshDecodeErrorGame {n d t q Q : ℕ}
    (B_u B_sm : ℕ) (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  if d = 0 ∨ n = 0 ∨ t ≤ 1 then
    _root_.PMF.pure false
  else
    errLaw.bind fun e => e₀Law.bind fun e₀ => e₁Law.bind fun e₁ =>
      (piFintype fun _ : Fin n => polyUniformPMF d B_u).bind fun u =>
        (Probability.PMF.iid (polyUniformPMF d B_sm) n).map fun e_sm =>
          let ct : MKCiphertext n d q :=
            ⟨a, castPoly (centerLiftPoly m + (t : ℤ) • e) + ∑ i : Fin n, a i * s i⟩
          let ct' := mkRefreshCombine ct a'
            (fun i => mkRefreshShare0 t ct i (s i) (u i) (e₀ i))
            (fun i => refreshShare1 t (a' i) (s' i) (u i) (e₁ i))
          decide (bgvDecrypt t ct' (fun i => mkPartial t ct' i (s' i) (e_sm i)) ≠ m)

/-- Three-tail union bound for `mkBgvRefreshDecodeErrorGame` (no `[NeZero t]` required), guarding
all noise and threshold premises sharply on `¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →`. -/
theorem succProbability_mkBgvRefreshDecodeErrorGame_le {n d t q Q B_u B_sm B_e B₀ B₁ : ℕ}
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) → 2 * ((t / 2 + t * B_e) + n * B_u + n * t * B₀) < q)
    (hQ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      2 * (refreshNoiseBound t n (t / 2 + t * B_e) B₀ B₁ + t * n * B_sm) < Q)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      e₀Law.toOuterMeasure {e₀ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      e₁Law.toOuterMeasure
        {e₁ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (mkBgvRefreshDecodeErrorGame B_u B_sm s s' a a' errLaw e₀Law e₁Law m).succProbability ≤
      if d = 0 ∨ n = 0 ∨ t ≤ 1 then 0 else δ_e + δ₀ + δ₁ := by
  by_cases hdeg : d = 0 ∨ n = 0 ∨ t ≤ 1
  · simp [mkBgvRefreshDecodeErrorGame, hdeg, Game.succProbability]
  · have : NeZero t := ⟨by omega⟩
    simp only [mkBgvRefreshDecodeErrorGame, hdeg, ↓reduceIte]
    refine succProbability_mkRefresh_le _ _ _ _ _ _ _ _ _
      (fun e e₀ e₁ u e_sm he he₀ he₁ hu hsm => ?_) (htail_e hdeg) (htail₀ hdeg) (htail₁ hdeg)
    have hu' : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ) := fun i =>
      (ThresholdFHE.mem_support_polyUniformPMF d B_u _).mp
        ((mem_support_piFintype_iff _ _).mp hu i)
    let ct : MKCiphertext n d q :=
      ⟨a, castPoly (centerLiftPoly m + (t : ℤ) • e) + ∑ i : Fin n, a i * s i⟩
    have hdec := mkRefresh_bgvDecrypt_eq s s' a' ct (centerLiftPoly m + (t : ℤ) • e) m u e₀ e₁
      e_sm (add_sub_cancel_right _ _)
      (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
      (BGV.abs_encrypt_phase_le m he) hu' he₀ he₁ (mem_support_iid_polyUniform hsm)
      (fun _ => hq hdeg) (fun _ => hQ hdeg)
    simp only [ct, hdec, ne_eq, not_true_eq_false, decide_false]

/-- Sub-Gaussian exponential tail corollary for `mkBgvRefreshDecodeErrorGame` (no `[NeZero t]`
required; allowing `σ_* = 0` without positivity hypotheses). -/
theorem succProbability_mkBgvRefreshDecodeErrorGame_le_of_subgaussian
    {n d t q Q B_u B_sm B_e B₀ B₁ : ℕ} {Ω_e Ω₀ Ω₁ : Type*}
    [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      ∀ k, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e k).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      ∀ idx, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ idx).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      ∀ idx, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ idx).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) → 2 * ((t / 2 + t * B_e) + n * B_u + n * t * B₀) < q)
    (hQ : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) →
      2 * (refreshNoiseBound t n (t / 2 + t * B_e) B₀ B₁ + t * n * B_sm) < Q) :
    (mkBgvRefreshDecodeErrorGame B_u B_sm s s' a a'
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun k => val_e (ω k))
      ((Probability.PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun k => val₀ (ω (i, k)))
      ((Probability.PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun k => val₁ (ω (i, k)))
      m).succProbability ≤
      if d = 0 ∨ n = 0 ∨ t ≤ 1 then 0 else
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_mkBgvRefreshDecodeErrorGame_le s s' a a' _ _ _ m hq hQ
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e h))
    (fun h => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ₀ val₀ σ₀ B₀ (hsub₀ h))
    (fun h => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ (hsub₁ h))

/-- Exact `= 1` decoding failure for `mkBgvRefreshDecodeErrorGame` under mod-`q` wrap-around shift
`e_shift = Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)` when `n ≠ 0` and `¬ t ∣ q`. -/
theorem succProbability_mkBgvRefreshDecodeErrorGame_shift_eq_one {n d t q Q B_u B_sm B₀ B₁ : ℕ}
    [NeZero d] (hn : n ≠ 0) (hdvd : ¬ t ∣ q)
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * ((t / 2 + q % t) + n * B_u + n * t * B₀) < q)
    (hQ : 2 * (refreshNoiseBound t n (t / 2 + q % t) B₀ B₁ + t * n * B_sm) < Q) :
    let e_shift : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)
    (mkBgvRefreshDecodeErrorGame B_u B_sm s s' a a' (_root_.PMF.pure e_shift) e₀Law e₁Law
      m).succProbability = 1 := by
  intro e_shift
  have : NeZero t := ⟨fun ht0 => by
    subst ht0
    simp only [Nat.zero_div, Nat.mod_zero, zero_add, mul_zero] at hq
    omega⟩
  have ht1 : ¬ t ≤ 1 := fun h => by
    have := NeZero.pos t
    exact hdvd (by
      interval_cases t
      exact one_dvd q)
  have hdeg : ¬ (d = 0 ∨ n = 0 ∨ t ≤ 1) := by
    have := NeZero.pos d
    omega
  simp only [mkBgvRefreshDecodeErrorGame, hdeg, ↓reduceIte]
  refine succProbability_mkRefresh_eq_one _ _ _ _ _ _ fun e he e₀ he₀ e₁ he₁ u hu e_sm hsm => ?_
  rw [_root_.PMF.mem_support_pure_iff] at he
  subst he
  let oneZ : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => (1 : ℤ)
  have hshift : e_shift = ((q / t : ℕ) : ℤ) • oneZ := Negacyclic.ext (funext fun _ => by
    simp only [e_shift, oneZ, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, mul_one])
  obtain ⟨hphase, hmod_v, hv⟩ := BGV.phase_encrypt_add_shift (B_e := 0) (0 : Negacyclic (ZMod q) d)
    0 0 oneZ (fun _ => by simp) (fun _ => by simp [oneZ]) m
  rw [zero_add, ← hshift, BGV.phase_encrypt] at hphase
  rw [mul_zero, add_zero] at hv
  have hu' : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ) := fun i =>
    (ThresholdFHE.mem_support_polyUniformPMF d B_u _).mp ((mem_support_piFintype_iff _ _).mp hu i)
  let ct : MKCiphertext n d q :=
    ⟨a, castPoly (centerLiftPoly m + (t : ℤ) • e_shift) + ∑ i : Fin n, a i * s i⟩
  have hdec := mkRefresh_bgvDecrypt_eq s s' a' ct _ (m - (q : ZMod t) • castPoly oneZ) u e₀ e₁ e_sm
    ((add_sub_cancel_right _ _).trans hphase)
    hmod_v hv hu' (h₀ e₀ he₀) (h₁ e₁ he₁) (mem_support_iid_polyUniform hsm)
    (fun _ => hq) (fun _ => hQ)
  have hne : m - (q : ZMod t) • castPoly oneZ ≠ m :=
    BGV.sub_natSmul_ne_self_of_not_dvd m (castPoly oneZ) ⟨0, NeZero.pos d⟩
      (by simp only [oneZ, coeffs_mapPoly, Int.coe_castRingHom, Int.cast_one]) hdvd
  have hdec' := by simpa only [ct] using hdec
  simpa only [hdec', ne_eq, decide_eq_true_eq] using hne

/-! ### 3. Multi-Key CKKS Collective Refresh Slot-Error Game -/

open Classical in
/-- Failure-event `Game` for 1-round multi-key CKKS collective refresh slot error (`η = 1`):
derives `d ≠ 0` from `j : Fin (d / 2)`, short-circuits `n = 0` to `PMF.pure false`, and otherwise
integrates `decide (ε_target < ‖embedInt hd (centerLiftPoly (ct'.phase s')) j - w‖)` over input
noise `errLaw`, mod-`q` smudging `e₀Law`, mod-`Q` noise `e₁Law`, and uniform integer masks in
`[-B_u, B_u]^d`. -/
@[expose] noncomputable def mkCkksRefreshErrorGame {n d q Q : ℕ}
    (B_u : ℕ) (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d) (errLaw : PMF (Negacyclic ℤ d))
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (j : Fin (d / 2)) (w : ℂ) (ε_target : ℝ) : Game :=
  if n = 0 then
    _root_.PMF.pure false
  else
    have hd : d ≠ 0 := by
      have := j.isLt
      omega
    errLaw.bind fun e => e₀Law.bind fun e₀ => e₁Law.bind fun e₁ =>
      (piFintype fun _ : Fin n => polyUniformPMF d B_u).map fun u =>
        let ct : MKCiphertext n d q := ⟨a, castPoly (v₀ + e) + ∑ i : Fin n, a i * s i⟩
        let ct' := mkRefreshCombine ct a'
          (fun i => mkRefreshShare0 1 ct i (s i) (u i) (e₀ i))
          (fun i => refreshShare1 1 (a' i) (s' i) (u i) (e₁ i))
        decide (ε_target < ‖embedInt hd (centerLiftPoly (ct'.phase s')) j - w‖)

private theorem ne_zero_of_fin_half {d : ℕ} (j : Fin (d / 2)) : d ≠ 0 :=
  Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) (Nat.div_le_self d 2))

private theorem mkCkksRefresh_slot_of_bounds {n d q Q B_u B_v₀ B_e B₀ B₁ : ℕ}
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (v₀ e : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (j : Fin (d / 2)) (target : ℂ) (B_err : ℝ)
    (hv₀ : ∀ k : Fin d, |v₀.coeffs k| ≤ (B_v₀ : ℤ))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hu : u ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_u).support)
    (he₀ : ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (he₁ : ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (hslot : ‖embedInt (ne_zero_of_fin_half j) (v₀ + e) j - target‖ ≤ B_err)
    (hq : 2 * ((B_v₀ + B_e) + n * B_u + n * B₀) < q)
    (hQ : 2 * refreshNoiseBound 1 n (B_v₀ + B_e) B₀ B₁ < Q) :
    let ct : MKCiphertext n d q := ⟨a, castPoly (v₀ + e) + ∑ i : Fin n, a i * s i⟩
    let ct' := mkRefreshCombine ct a'
      (fun i => mkRefreshShare0 1 ct i (s i) (u i) (e₀ i))
      (fun i => refreshShare1 1 (a' i) (s' i) (u i) (e₁ i))
    ‖embedInt (ne_zero_of_fin_half j) (centerLiftPoly (ct'.phase s')) j - target‖ ≤
      B_err + (d : ℝ) * ((n : ℝ) * ((B₁ : ℝ) + (B₀ : ℝ))) := by
  have hd : d ≠ 0 := ne_zero_of_fin_half j
  have hv : ∀ k : Fin d, |(v₀ + e).coeffs k| ≤ ((B_v₀ + B_e : ℕ) : ℤ) := fun k => by
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hv₀ k) (he k))
  have hu' : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ) := fun i =>
    (ThresholdFHE.mem_support_polyUniformPMF d B_u _).mp ((mem_support_piFintype_iff _ _).mp hu i)
  let ct : MKCiphertext n d q := ⟨a, castPoly (v₀ + e) + ∑ i : Fin n, a i * s i⟩
  obtain ⟨v', hph', hbd', hslot'⟩ := mkRefresh_ckks_slot_error_le hd s s' a' ct (v₀ + e) u e₀ e₁
    j target B_err (add_sub_cancel_right _ _) hv hu' he₀ he₁ hslot hq
  have hcl : centerLiftPoly (castPoly (q := Q) v') = v' :=
    centerLiftPoly_castPoly_eq fun k => by
      have hQ' : (2 : ℤ) * (refreshNoiseBound 1 n (B_v₀ + B_e) B₀ B₁ : ℤ) < Q := by
        exact_mod_cast hQ
      linarith [hbd' k]
  simpa only [ct, hph', hcl] using hslot'

/-- Three-tail union bound for `mkCkksRefreshErrorGame` (no `hd : d ≠ 0` required; all noise and
threshold premises guarded sharply on `n ≠ 0 →`). -/
theorem succProbability_mkCkksRefreshErrorGame_le {n d q Q B_u B_v₀ B_e B₀ B₁ : ℕ}
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d) (errLaw : PMF (Negacyclic ℤ d))
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (j : Fin (d / 2)) (w : ℂ) (B_err ε_target : ℝ)
    (hv₀ : n ≠ 0 → ∀ k : Fin d, |v₀.coeffs k| ≤ (B_v₀ : ℤ))
    (herr : n ≠ 0 →
      ‖embedInt (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) (Nat.div_le_self d 2)))
        v₀ j - w‖ ≤ B_err)
    (hq : n ≠ 0 → 2 * ((B_v₀ + B_e) + n * B_u + n * B₀) < q)
    (hQ : n ≠ 0 → 2 * refreshNoiseBound 1 n (B_v₀ + B_e) B₀ B₁ < Q)
    (hε : n ≠ 0 →
      B_err + (d : ℝ) * (B_e : ℝ) + (d : ℝ) * ((n : ℝ) * ((B₁ : ℝ) + (B₀ : ℝ))) ≤ ε_target)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : n ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : n ≠ 0 →
      e₀Law.toOuterMeasure {e₀ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : n ≠ 0 →
      e₁Law.toOuterMeasure
        {e₁ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (mkCkksRefreshErrorGame B_u s s' a a' v₀ errLaw e₀Law e₁Law j w ε_target).succProbability ≤
      if n = 0 then 0 else δ_e + δ₀ + δ₁ := by
  by_cases hn : n = 0
  · simp [mkCkksRefreshErrorGame, hn, Game.succProbability]
  · have hd : d ≠ 0 := by
      have := j.isLt
      omega
    simp only [mkCkksRefreshErrorGame, hn, ↓reduceIte]
    refine succProbability_threeTail_le_of_clean _ _ _ _ _ _ _ _ (fun e e₀ e₁ u he he₀ he₁ hu => ?_)
      (htail_e hn) (htail₀ hn) (htail₁ hn)
    have hslot_in : ‖embedInt hd (v₀ + e) j - w‖ ≤ B_err + (d : ℝ) * (B_e : ℝ) := by
      have he_bd := norm_embedInt_le hd e
        (fun k => by simpa only [Int.cast_abs] using Int.cast_le (R := ℝ).mpr (he k)) j
      rw [show embedInt hd (v₀ + e) j - w = (embedInt hd v₀ j - w) + embedInt hd e j by
        simp only [map_add, Pi.add_apply]
        ring]
      exact (norm_add_le _ _).trans (add_le_add (herr hn) he_bd)
    have hslot := (mkCkksRefresh_slot_of_bounds s s' a a' v₀ e u e₀ e₁ j w
      (B_err + (d : ℝ) * (B_e : ℝ)) (hv₀ hn) he hu he₀ he₁ hslot_in (hq hn) (hQ hn)).trans (hε hn)
    exact decide_eq_false (not_lt.mpr hslot)

/-- Sub-Gaussian exponential tail corollary for `mkCkksRefreshErrorGame` (no `hd : d ≠ 0`
required; allowing `σ_* = 0` without positivity hypotheses). -/
theorem succProbability_mkCkksRefreshErrorGame_le_of_subgaussian
    {n d q Q B_u B_v₀ B_e B₀ B₁ : ℕ} {Ω_e Ω₀ Ω₁ : Type*}
    [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : n ≠ 0 →
      ∀ k, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e k).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : n ≠ 0 →
      ∀ idx, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ idx).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : n ≠ 0 →
      ∀ idx, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ idx).toMeasure)
    (j : Fin (d / 2)) (w : ℂ) (B_err ε_target : ℝ)
    (hv₀ : n ≠ 0 → ∀ k : Fin d, |v₀.coeffs k| ≤ (B_v₀ : ℤ))
    (herr : n ≠ 0 →
      ‖embedInt (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) (Nat.div_le_self d 2)))
        v₀ j - w‖ ≤ B_err)
    (hq : n ≠ 0 → 2 * ((B_v₀ + B_e) + n * B_u + n * B₀) < q)
    (hQ : n ≠ 0 → 2 * refreshNoiseBound 1 n (B_v₀ + B_e) B₀ B₁ < Q)
    (hε : n ≠ 0 →
      B_err + (d : ℝ) * (B_e : ℝ) + (d : ℝ) * ((n : ℝ) * ((B₁ : ℝ) + (B₀ : ℝ))) ≤ ε_target) :
    (mkCkksRefreshErrorGame B_u s s' a a' v₀
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun k => val_e (ω k))
      ((Probability.PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun k => val₀ (ω (i, k)))
      ((Probability.PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun k => val₁ (ω (i, k)))
      j w ε_target).succProbability ≤
      if n = 0 then 0 else
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_mkCkksRefreshErrorGame_le s s' a a' v₀ _ _ _ j w B_err ε_target
    hv₀ herr hq hQ hε
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e h))
    (fun h => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ₀ val₀ σ₀ B₀ (hsub₀ h))
    (fun h => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ (hsub₁ h))

/-- Exact `= 1` slot-error exceedance for `mkCkksRefreshErrorGame` under the constant shift
`e_shift = (K : ℤ) • (1 : Negacyclic ℤ d)` when `n ≠ 0` and
`ε_target + B_err + d * (n * (B₁ + B₀)) < K`. -/
theorem succProbability_mkCkksRefreshErrorGame_shift_eq_one {n d q Q B_u B_v₀ K B₀ B₁ : ℕ}
    (hn : n ≠ 0)
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a : Fin n → Negacyclic (ZMod q) d) (a' : Fin n → Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (j : Fin (d / 2)) (w : ℂ) (B_err ε_target : ℝ)
    (hv₀ : ∀ k : Fin d, |v₀.coeffs k| ≤ (B_v₀ : ℤ))
    (herr :
      ‖embedInt (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) (Nat.div_le_self d 2)))
        v₀ j - w‖ ≤ B_err)
    (hq : 2 * ((B_v₀ + K) + n * B_u + n * B₀) < q)
    (hQ : 2 * refreshNoiseBound 1 n (B_v₀ + K) B₀ B₁ < Q)
    (hK : ε_target + B_err + (d : ℝ) * ((n : ℝ) * ((B₁ : ℝ) + (B₀ : ℝ))) < (K : ℝ)) :
    let e_shift : Negacyclic ℤ d := (K : ℤ) • (1 : Negacyclic ℤ d)
    (mkCkksRefreshErrorGame B_u s s' a a' v₀ (_root_.PMF.pure e_shift) e₀Law e₁Law j w
      ε_target).succProbability = 1 := by
  intro e_shift
  have hd : d ≠ 0 := by
    have := j.isLt
    omega
  simp only [mkCkksRefreshErrorGame, hn, ↓reduceIte]
  refine succProbability_threeBind_eq_one_of_fail _ _ _ _ _ fun e he e₀ he₀ e₁ he₁ u hu => ?_
  rw [_root_.PMF.mem_support_pure_iff] at he
  subst he
  have hshift_bd : ∀ k : Fin d, |e_shift.coeffs k| ≤ (K : ℤ) := fun k => by
    simp only [e_shift, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one]
    split_ifs <;> simp
  have hembed_shift : embedInt hd e_shift j = (K : ℂ) := by
    simp only [e_shift, zsmul_eq_mul, mul_one, Int.cast_natCast, map_natCast, Pi.natCast_apply]
  have hslot_in : ‖embedInt hd (v₀ + e_shift) j - (w + (K : ℂ))‖ ≤ B_err := by
    simpa only [map_add, Pi.add_apply, hembed_shift, add_sub_add_right_eq_sub] using herr
  have hdec := mkCkksRefresh_slot_of_bounds s s' a a' v₀ e_shift u e₀ e₁ j (w + (K : ℂ)) B_err
    hv₀ hshift_bd hu (h₀ e₀ he₀) (h₁ e₁ he₁) hslot_in hq hQ
  have hdev : ε_target + (B_err + (d : ℝ) * ((n : ℝ) * ((B₁ : ℝ) + (B₀ : ℝ)))) <
      ‖(w + (K : ℂ)) - w‖ := by
    simpa only [add_sub_cancel_left, Complex.norm_natCast] using by linarith
  exact decide_eq_true (norm_sub_triangle_of_lt hdec hdev)

/-! ### 4. `K`-Query Combined Mod-`q` Multi-Refresh Simulation -/

/-- Transcript space for `K` independent combined mod-`q` multi-key refresh views against static
corrupt coalition `C`. -/
abbrev MultiMKRefreshModQView (n d q K : ℕ) (U : Type*) (C : Finset (Fin n)) : Type _ :=
  Fin K → MKRefreshModQView n d q U C

/-- Real `K`-query combined mod-`q` view for `η`-scaled multi-key refresh with independent masks
and errors across queries `cts : Fin K → MKCiphertext n d q`. -/
@[expose] noncomputable def multiMKRefreshModQRealView {n d q K : ℕ} (η B_u B₀ : ℕ)
    (cts : Fin K → MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) : PMF (MultiMKRefreshModQView n d q K (Negacyclic ℤ d) C) :=
  Probability.PMF.piFin fun k => mkRefreshModQRealView η B_u B₀ (cts k) s C

/-- Simulated `K`-query combined mod-`q` view for `η`-scaled multi-key refresh against coalition
`C`, syntactically independent of `cts`, `s`, and ciphertext noise. -/
@[expose] noncomputable def multiMKRefreshModQSimView {n d q K : ℕ} (η B_u B₀ : ℕ)
    (C : Finset (Fin n)) : PMF (MultiMKRefreshModQView n d q K (Negacyclic ℤ d) C) :=
  Probability.PMF.piFin fun _ => mkRefreshModQSimView (q := q) η B_u B₀ C

/-- `K`-query proper-coalition simulation bound for `η`-scaled combined mod-`q` multi-key refresh
views (exact `0` at `K = 0`). -/
theorem multiMKRefreshModQView_closeTo_of_ne_univ {n d q K : ℕ} (η B_u B₀ : ℕ)
    (cts : Fin K → MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (vs : Fin K → Negacyclic ℤ d) (B_v : Fin K → ℕ)
    (C : Finset (Fin n)) (hC : K ≠ 0 → C ≠ Finset.univ)
    (hph : ∀ k, (cts k).phase s = castPoly (vs k))
    (hv : ∀ k p, |(vs k).coeffs p| ≤ B_v k) :
    CloseTo (multiMKRefreshModQRealView η B_u B₀ cts s C)
      (multiMKRefreshModQSimView (q := q) η B_u B₀ C)
      ((∑ k : Fin K, (((d * B_v k : ℕ) : ℝ≥0) / ((2 * B_u + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  rw [multiMKRefreshModQRealView, multiMKRefreshModQSimView]
  push_cast
  exact CloseTo.piFin_sum fun k => by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      mkRefreshModQView_closeTo_of_ne_univ η B_u B₀ (cts k) s (vs k) C
        (hC (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))) (hph k) (hv k)

/-- Real `K`-query combined mod-`q` view for exact-modulus multi-key BFV refresh with independent
uniform plaintext masks and smudging errors across queries `cts : Fin K → MKCiphertext n d q`. -/
@[expose] noncomputable def multiMKBfvRefreshModQRealView {n d q K : ℕ} (t B₀ : ℕ) [NeZero t]
    (cts : Fin K → MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) : PMF (MultiMKRefreshModQView n d q K (Negacyclic (ZMod t) d) C) :=
  Probability.PMF.piFin fun k => mkBfvRefreshModQRealView t B₀ (cts k) s C

/-- Simulated `K`-query combined mod-`q` view for exact-modulus multi-key BFV refresh against
coalition `C`, syntactically independent of `cts`, `s`, messages, and errors. -/
@[expose] noncomputable def multiMKBfvRefreshModQSimView {n d q K : ℕ} (t B₀ : ℕ) [NeZero t]
    (C : Finset (Fin n)) : PMF (MultiMKRefreshModQView n d q K (Negacyclic (ZMod t) d) C) :=
  Probability.PMF.piFin fun _ => mkBfvRefreshModQSimView (q := q) t B₀ C

/-- `K`-query proper-coalition simulation bound for exact-modulus BFV combined mod-`q` multi-key
refresh views (exact `0` at `K = 0`). -/
theorem multiMKBfvRefreshModQView_closeTo_of_ne_univ {n d q K t : ℕ} [NeZero t] (B₀ : ℕ)
    (cts : Fin K → MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (ms : Fin K → Negacyclic (ZMod t) d) (es : Fin K → Negacyclic ℤ d) (B_e : Fin K → ℕ)
    (C : Finset (Fin n)) (hC : K ≠ 0 → C ≠ Finset.univ)
    (hph : ∀ k, (cts k).phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (ms k) + es k))
    (he : ∀ k p, |(es k).coeffs p| ≤ B_e k) :
    CloseTo (multiMKBfvRefreshModQRealView t B₀ cts s C)
      (multiMKBfvRefreshModQSimView (q := q) t B₀ C)
      ((∑ k : Fin K, (((d * (B_e k + q % t) : ℕ) : ℝ≥0) / ((2 * B₀ + 1 : ℕ) : ℝ≥0) : ℝ≥0) :
        ℝ≥0)) := by
  rw [multiMKBfvRefreshModQRealView, multiMKBfvRefreshModQSimView]
  push_cast
  exact CloseTo.piFin_sum fun k => by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      mkBfvRefreshModQView_closeTo_of_ne_univ B₀ (cts k) s (ms k) (es k) C
        (hC (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))) (hph k) (he k)

/-! ### 5. Concrete Non-Degenerate, Boundary, and Negative Witnesses -/

private def witMKB_coinVal (b : Bool) : ℤ := if b then 1 else -1

private theorem witMKB_sg_lt_one {d : ℕ} (hd : d ≤ 4) :
    Real.toNNReal ((d : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((2 * d : ℕ) : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((2 * d : ℕ) : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have hneg : Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 8 :=
    Real.exp_le_half_pow 8 (by norm_num)
  have hdR : (d : ℝ) ≤ 4 := by exact_mod_cast hd
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_add, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Nat.cast_mul, Nat.cast_ofNat]
  norm_num at hneg ⊢
  nlinarith

-- W1a: Non-degenerate `n = 2` sub-Gaussian `< 1` witnesses for BFV (`d = 2, t = 3, q = 97,
-- Q = 65535, B_sm = 1`), BGV (`d = 2, t = 3, B_u = 4, B_sm = 1, q = 257, Q = 65537`), and CKKS
-- (`d = 4, j = 1, B_u = 4, q = 257, Q = 65537, ε_target = 60`).
private example :
    let sBfv : Fin 2 → Negacyclic (ZMod 97) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let sBfv' : Fin 2 → Negacyclic (ZMod 65535) 2 :=
      ![Negacyclic.ofCoeffs ![4, -1], Negacyclic.ofCoeffs ![2, 5]]
    let aBfv : Fin 2 → Negacyclic (ZMod 97) 2 :=
      ![Negacyclic.ofCoeffs ![7, 11], Negacyclic.ofCoeffs ![5, 13]]
    let aBfv' : Fin 2 → Negacyclic (ZMod 65535) 2 :=
      ![Negacyclic.ofCoeffs ![13, 17], Negacyclic.ofCoeffs ![19, 23]]
    let m2 : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e2 := (Probability.PMF.pi fun _ : Fin 2 => uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun k => witMKB_coinVal (ω k)
    let f2 := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => uniformOfFintype Bool).map
      fun ω i => Negacyclic.ofCoeffs fun k => witMKB_coinVal (ω (i, k))
    let sBgv : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let sBgv' : Fin 2 → Negacyclic (ZMod 65537) 2 :=
      ![Negacyclic.ofCoeffs ![5, -2], Negacyclic.ofCoeffs ![-1, 4]]
    let aBgv : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![7, 11], Negacyclic.ofCoeffs ![5, 13]]
    let aBgv' : Fin 2 → Negacyclic (ZMod 65537) 2 :=
      ![Negacyclic.ofCoeffs ![13, 17], Negacyclic.ofCoeffs ![19, 23]]
    (mkBfvRefreshDecodeErrorGame 1 sBfv sBfv' aBfv aBfv' e2 f2 f2 m2).succProbability < 1 ∧
      (mkBgvRefreshDecodeErrorGame 4 1 sBgv sBgv' aBgv aBgv' e2 f2 f2 m2).succProbability < 1 := by
  intro sBfv sBfv' aBfv aBfv' m2 e2 f2 sBgv sBgv' aBgv aBgv'
  refine ⟨?_, ?_⟩
  · have h := succProbability_mkBfvRefreshDecodeErrorGame_le_of_subgaussian
      (B_sm := 1) (B_e := 3) (B₀ := 3) (B₁ := 3) sBfv sBfv' aBfv aBfv'
      (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
      (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
      (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
      (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
      (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
      (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
      m2 (fun _ => by decide) (fun _ => by decide)
    simp only [show ¬ (2 = 0 ∨ 2 = 0 ∨ 3 ≤ 1) by decide, ↓reduceIte] at h
    exact h.trans_lt (witMKB_sg_lt_one (by decide))
  · have h := succProbability_mkBgvRefreshDecodeErrorGame_le_of_subgaussian
      (B_u := 4) (B_sm := 1) (B_e := 3) (B₀ := 3) (B₁ := 3) sBgv sBgv' aBgv aBgv'
      (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
      (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
      (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
      (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
      (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
      (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
      m2 (fun _ => by decide) (fun _ => by decide)
    simp only [show ¬ (2 = 0 ∨ 2 = 0 ∨ 3 ≤ 1) by decide, ↓reduceIte] at h
    exact h.trans_lt (witMKB_sg_lt_one (by decide))

-- W1b: Non-degenerate `n = 2`, `d = 4` (nontrivial slot `j = 1`) CKKS sub-Gaussian `< 1` and
-- exact `= 1` shift failure (`K = 30, ε_target = 10`) witnesses.
private example :
    let s : Fin 2 → Negacyclic (ZMod 257) 4 :=
      ![Negacyclic.ofCoeffs ![1, 2, -1, 3], Negacyclic.ofCoeffs ![3, -1, 2, 1]]
    let s' : Fin 2 → Negacyclic (ZMod 65537) 4 :=
      ![Negacyclic.ofCoeffs ![5, -2, 1, 4], Negacyclic.ofCoeffs ![-1, 4, 3, -2]]
    let a : Fin 2 → Negacyclic (ZMod 257) 4 :=
      ![Negacyclic.ofCoeffs ![7, 11, 5, 13], Negacyclic.ofCoeffs ![3, 17, 7, 11]]
    let a' : Fin 2 → Negacyclic (ZMod 65537) 4 :=
      ![Negacyclic.ofCoeffs ![13, 17, 19, 23], Negacyclic.ofCoeffs ![29, 31, 37, 41]]
    let v₀ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -1, 1, -2]
    let e4 := (Probability.PMF.pi fun _ : Fin 4 => uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun k => witMKB_coinVal (ω k)
    let f4 := (Probability.PMF.pi fun _ : Fin 2 × Fin 4 => uniformOfFintype Bool).map
      fun ω i => Negacyclic.ofCoeffs fun k => witMKB_coinVal (ω (i, k))
    let u4 := piFintype fun _ : Fin 2 => polyUniformPMF 4 1
    let w := embedInt (by decide : (4 : ℕ) ≠ 0) v₀ 1
    (mkCkksRefreshErrorGame 4 s s' a a' v₀ e4 f4 f4 1 w 60).succProbability < 1 ∧
      (mkCkksRefreshErrorGame 4 s s' a a' v₀
        (_root_.PMF.pure ((30 : ℤ) • (1 : Negacyclic ℤ 4))) u4 u4 1 w 10).succProbability = 1 := by
  intro s s' a a' v₀ e4 f4 u4 w
  have hv₀ : ∀ k : Fin 4, |v₀.coeffs k| ≤ (2 : ℤ) := fun k => by fin_cases k <;> decide
  have hsup : ∀ e ∈ u4.support, ∀ i : Fin 2, ∀ k : Fin 4, |(e i).coeffs k| ≤ (1 : ℤ) :=
    fun e he i => (ThresholdFHE.mem_support_polyUniformPMF 4 1 _).mp
      ((mem_support_piFintype_iff _ _).mp he i)
  refine ⟨?_, succProbability_mkCkksRefreshErrorGame_shift_eq_one (B_u := 4) (B_v₀ := 2) (K := 30)
    (by decide) s s' a a' v₀ u4 u4 hsup hsup 1 w 0 10 hv₀
    (by
      dsimp only [w]
      rw [sub_self, norm_zero])
    (by decide) (by decide) (by norm_num)⟩
  have h := succProbability_mkCkksRefreshErrorGame_le_of_subgaussian
    (B_u := 4) (B_v₀ := 2) (B_e := 3) (B₀ := 3) (B₁ := 3) s s' a a' v₀
    (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
    (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
    (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ => uniformOfFintype Bool) witMKB_coinVal 1
    (fun _ _ => hasSubgaussianMGF_fairBoolCoin)
    1 w 0 60 (fun _ => hv₀) (fun _ => by
      dsimp only [w]
      rw [sub_self, norm_zero])
    (fun _ => by decide) (fun _ => by decide) (fun _ => by norm_num)
  simp only [show ¬ (2 : ℕ) = 0 by decide, ↓reduceIte] at h
  exact h.trans_lt (witMKB_sg_lt_one (by decide))

-- W1c: Exact `= 1` shift-failure witnesses for BFV (`t = 3, q = 99`, `3 ∣ 99`) and BGV
-- (`t = 3, q = 257`, `3 ∤ 257`) with non-degenerate uniform smudging/refresh noise (`B₀ = B₁ = 1`).
private example :
    let m2 : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let u2 := piFintype fun _ : Fin 2 => polyUniformPMF 2 1
    let sBfv : Fin 2 → Negacyclic (ZMod 99) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let sBfv' : Fin 2 → Negacyclic (ZMod 65535) 2 :=
      ![Negacyclic.ofCoeffs ![4, -1], Negacyclic.ofCoeffs ![2, 5]]
    let aBfv : Fin 2 → Negacyclic (ZMod 99) 2 :=
      ![Negacyclic.ofCoeffs ![7, 11], Negacyclic.ofCoeffs ![5, 13]]
    let aBfv' : Fin 2 → Negacyclic (ZMod 65535) 2 :=
      ![Negacyclic.ofCoeffs ![13, 17], Negacyclic.ofCoeffs ![19, 23]]
    let sBgv : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let sBgv' : Fin 2 → Negacyclic (ZMod 65537) 2 :=
      ![Negacyclic.ofCoeffs ![5, -2], Negacyclic.ofCoeffs ![-1, 4]]
    let aBgv : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![7, 11], Negacyclic.ofCoeffs ![5, 13]]
    let aBgv' : Fin 2 → Negacyclic (ZMod 65537) 2 :=
      ![Negacyclic.ofCoeffs ![13, 17], Negacyclic.ofCoeffs ![19, 23]]
    (mkBfvRefreshDecodeErrorGame 1 sBfv sBfv' aBfv aBfv'
      (_root_.PMF.pure ((BFV.delta 99 3 : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)))
      u2 u2 m2).succProbability = 1 ∧
      (mkBgvRefreshDecodeErrorGame 4 1 sBgv sBgv' aBgv aBgv'
        (_root_.PMF.pure (Negacyclic.ofCoeffs fun _ => ((257 / 3 : ℕ) : ℤ)))
        u2 u2 m2).succProbability = 1 := by
  intro m2 u2 sBfv sBfv' aBfv aBfv' sBgv sBgv' aBgv aBgv'
  have hsup : ∀ e ∈ u2.support, ∀ i : Fin 2, ∀ k : Fin 2, |(e i).coeffs k| ≤ (1 : ℤ) :=
    fun e he i => (ThresholdFHE.mem_support_polyUniformPMF 2 1 _).mp
      ((mem_support_piFintype_iff _ _).mp he i)
  exact ⟨succProbability_mkBfvRefreshDecodeErrorGame_shift_eq_one (by decide) (by decide)
      (by decide) sBfv sBfv' aBfv aBfv' u2 u2 hsup hsup m2 (by decide) (by decide),
    succProbability_mkBgvRefreshDecodeErrorGame_shift_eq_one (by decide) (by decide)
      sBgv sBgv' aBgv aBgv' u2 u2 hsup hsup m2 (by decide) (by decide)⟩

-- W2: Boundary witnesses covering `n = 0`, `d = 0`, `t = 1` (BFV/BGV), `n = 0` (CKKS), and `K = 0`
-- (both `multiMKRefreshModQView` and `multiMKBfvRefreshModQView`, exact `0` `CloseTo` distance).
private example {q Q B_u B_sm : ℕ}
    (s : Fin 0 → Negacyclic (ZMod q) 2) (s' : Fin 0 → Negacyclic (ZMod Q) 2)
    (a : Fin 0 → Negacyclic (ZMod q) 2) (a' : Fin 0 → Negacyclic (ZMod Q) 2)
    (v₀ : Negacyclic ℤ 2) (errLaw : PMF (Negacyclic ℤ 2))
    (e₀Law e₁Law : PMF (Fin 0 → Negacyclic ℤ 2))
    (m : Negacyclic (ZMod 1) 2) (m0 : Negacyclic (ZMod 3) 0)
    (s0 : Fin 2 → Negacyclic (ZMod q) 0) (s0' : Fin 2 → Negacyclic (ZMod Q) 0)
    (a0 : Fin 2 → Negacyclic (ZMod q) 0) (a0' : Fin 2 → Negacyclic (ZMod Q) 0)
    (err0 : PMF (Negacyclic ℤ 0)) (e₀0 e₁0 : PMF (Fin 2 → Negacyclic ℤ 0))
    (cts0 : Fin 0 → MKCiphertext 2 2 97) (sSim : Fin 2 → Negacyclic (ZMod 97) 2) :
    (mkBfvRefreshDecodeErrorGame B_sm s s' a a' errLaw e₀Law e₁Law
      (0 : Negacyclic (ZMod 3) 2)).succProbability = 0 ∧
    (mkBfvRefreshDecodeErrorGame B_sm s0 s0' a0 a0' err0 e₀0 e₁0 m0).succProbability = 0 ∧
    (mkBgvRefreshDecodeErrorGame B_u B_sm s0 s0' a0 a0' err0 e₀0 e₁0 m0).succProbability = 0 ∧
    (mkBgvRefreshDecodeErrorGame B_u B_sm s0' s0' a0' a0' err0 e₀0 e₁0
      (0 : Negacyclic (ZMod 1) 0)).succProbability = 0 ∧
    (mkCkksRefreshErrorGame B_u s s' a a' v₀ errLaw e₀Law e₁Law ⟨0, by decide⟩ 0 0).succProbability
      = 0 ∧
    (mkBfvRefreshDecodeErrorGame B_sm s s' a a' errLaw e₀Law e₁Law m).succProbability = 0 ∧
    CloseTo (multiMKRefreshModQRealView 3 5 1 cts0 sSim Finset.univ)
      (multiMKRefreshModQSimView (q := 97) 3 5 1 Finset.univ) 0 ∧
    CloseTo (multiMKBfvRefreshModQRealView 3 5 cts0 sSim Finset.univ)
      (multiMKBfvRefreshModQSimView (q := 97) 3 5 Finset.univ) 0 := by
  refine ⟨by simp [mkBfvRefreshDecodeErrorGame, Game.succProbability],
    by simp [mkBfvRefreshDecodeErrorGame, Game.succProbability],
    by simp [mkBgvRefreshDecodeErrorGame, Game.succProbability],
    by simp [mkBgvRefreshDecodeErrorGame, Game.succProbability],
    by simp [mkCkksRefreshErrorGame, Game.succProbability],
    by simp [mkBfvRefreshDecodeErrorGame, Game.succProbability], ?_, ?_⟩
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.coe_zero] using
      multiMKRefreshModQView_closeTo_of_ne_univ 3 5 1 cts0 sSim Fin.elim0 Fin.elim0 Finset.univ
        (fun h => absurd rfl h) (fun k => k.elim0) (fun k => k.elim0)
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.coe_zero] using
      multiMKBfvRefreshModQView_closeTo_of_ne_univ 5 cts0 sSim Fin.elim0 Fin.elim0 Fin.elim0
        Finset.univ (fun h => absurd rfl h) (fun k => k.elim0) (fun k => k.elim0)

-- W3a: Non-degenerate `K = 2` proper-coalition (`C = {0} ≠ Finset.univ`) simulation witness for
-- both `multiMKRefreshModQView` and `multiMKBfvRefreshModQView` with distinct ciphertexts and
-- strictly `< 1` `CloseTo` bounds.
private example :
    let a : Fin 2 → Negacyclic (ZMod 97) 2 :=
      ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 3]]
    let s : Fin 2 → Negacyclic (ZMod 97) 2 :=
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]
    let vs : Fin 2 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![2, 0]]
    let ms : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 2]]
    let ctsG : Fin 2 → MKCiphertext 2 2 97 := fun k =>
      ⟨a, castPoly (vs k) + ∑ i : Fin 2, a i * s i⟩
    let ctsB : Fin 2 → MKCiphertext 2 2 97 := fun k =>
      ⟨a, castPoly ((BFV.delta 97 3 : ℤ) • BFV.plainLift (ms k) + vs k) + ∑ i : Fin 2, a i * s i⟩
    let B : Fin 2 → ℕ := ![1, 2]
    let εG : ℝ≥0 := ∑ k : Fin 2, (((2 * B k : ℕ) : ℝ≥0) / ((2 * 10 + 1 : ℕ) : ℝ≥0) : ℝ≥0)
    let εB : ℝ≥0 :=
      ∑ k : Fin 2, (((2 * (B k + 97 % 3) : ℕ) : ℝ≥0) / ((2 * 10 + 1 : ℕ) : ℝ≥0) : ℝ≥0)
    ctsG 0 ≠ ctsG 1 ∧ ctsB 0 ≠ ctsB 1 ∧ εG < 1 ∧ εB < 1 ∧
      CloseTo (multiMKRefreshModQRealView 3 10 1 ctsG s {0})
        (multiMKRefreshModQSimView (q := 97) 3 10 1 {0}) εG ∧
      CloseTo (multiMKBfvRefreshModQRealView 3 10 ctsB s {0})
        (multiMKBfvRefreshModQSimView (q := 97) 3 10 {0}) εB := by
  intro a s vs ms ctsG ctsB B εG εB
  have hB : ∀ k p, |(vs k).coeffs p| ≤ B k := fun k p => by fin_cases k <;> fin_cases p <;> decide
  have hneG : ctsG 0 ≠ ctsG 1 := fun h => by
    have h0 := congrArg (fun c => (c.phase s).coeffs 0) h
    simp only [ctsG, MKCiphertext.phase, add_sub_cancel_right] at h0
    exact (by decide : (castPoly (q := 97) (vs 0)).coeffs 0 ≠ (castPoly (q := 97) (vs 1)).coeffs 0)
      h0
  have hneB : ctsB 0 ≠ ctsB 1 := fun h => by
    have h0 := congrArg (fun c => (c.phase s).coeffs 0) h
    simp only [ctsB, MKCiphertext.phase, add_sub_cancel_right] at h0
    exact (by decide :
      (castPoly (q := 97) ((BFV.delta 97 3 : ℤ) • BFV.plainLift (ms 0) + vs 0)).coeffs 0 ≠
      (castPoly (q := 97) ((BFV.delta 97 3 : ℤ) • BFV.plainLift (ms 1) + vs 1)).coeffs 0) h0
  refine ⟨hneG, hneB, ?_, ?_,
    multiMKRefreshModQView_closeTo_of_ne_univ 3 10 1 ctsG s vs B {0} (by decide)
      (fun k => add_sub_cancel_right _ _) hB,
    multiMKBfvRefreshModQView_closeTo_of_ne_univ 10 ctsB s ms vs B {0} (by decide)
      (fun k => add_sub_cancel_right _ _) hB⟩
  · simp only [εG, Fin.sum_univ_two, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [εB, Fin.sum_univ_two, B, Matrix.cons_val_zero, Matrix.cons_val_one,
      show 97 % 3 = 1 by decide]
    norm_num

-- W3b: Closed negative full-corruption witness for `K = 2` multi-refresh simulation at
-- `C = Finset.univ` (`n = 2, d = 1, q = 97, η = 1, B_u = 2, B₀ = 1`): proves BOTH that the
-- admitted `CloseTo` RHS `2 / 5` is strictly `< 1` AND that `Game.advantage = 1` when all parties
-- are corrupted (unmasking query `0` where `ct 0` has phase `1 ≠ 0`).
private example :
    let cts : Fin 2 → MKCiphertext 2 1 97 := ![⟨![1, 2], 4⟩, ⟨![2, 1], 4⟩]
    let s : Fin 2 → Negacyclic (ZMod 97) 1 := ![1, 1]
    let vs : Fin 2 → Negacyclic ℤ 1 := ![1, 1]
    let B_v : Fin 2 → ℕ := ![1, 1]
    let test : MultiMKRefreshModQView 2 1 97 2 (Negacyclic ℤ 1) Finset.univ → Bool := fun p =>
      decide ((p 0).2 - castPoly (∑ i : Fin 2, ((p 0).1 ⟨i, Finset.mem_univ i⟩).1) +
        castPoly (∑ i : Fin 2, ((p 0).1 ⟨i, Finset.mem_univ i⟩).2) = 0)
    let ε : ℝ≥0 := ∑ k : Fin 2, (((1 * B_v k : ℕ) : ℝ≥0) / ((2 * 2 + 1 : ℕ) : ℝ≥0) : ℝ≥0)
    cts 0 ≠ cts 1 ∧ (∀ k, (cts k).phase s = castPoly (vs k)) ∧
      (∀ k p, |(vs k).coeffs p| ≤ B_v k) ∧ ε < 1 ∧
      Game.advantage
        ((multiMKRefreshModQRealView 1 2 1 cts s Finset.univ).map test)
        ((multiMKRefreshModQSimView (q := 97) 1 2 1 Finset.univ).map test) = 1 := by
  intro cts s vs B_v test ε
  have hreal_pt (f : Fin 2 → MKRefreshModQView 2 1 97 (Negacyclic ℤ 1) Finset.univ)
      (hf : f ∈ (multiMKRefreshModQRealView 1 2 1 cts s Finset.univ).support) :
      test f = false := by
    have h0 := (mem_support_piFin_iff _ f).mp hf 0
    rw [mkRefreshModQRealView, _root_.PMF.mem_support_bind_iff] at h0
    obtain ⟨u, _, h0⟩ := h0
    rw [_root_.PMF.mem_support_map_iff] at h0
    obtain ⟨e₀, _, heq⟩ := h0
    simp only [test]
    rw [← heq]
    have hne : (cts 0).phase s ≠ 0 := by decide
    simp only [mkCombine, mkRefreshShare0, mkPartial, ThresholdFHE.partialScaled,
      Nat.cast_one, one_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      map_sum, decide_eq_false_iff_not]
    exact fun h => hne (by
      have h' : (cts 0).body - ∑ i : Fin 2, (cts 0).masks i * s i = 0 := by
        rw [← h]
        abel
      simpa only [MKCiphertext.phase] using h')
  have hsim_pt (f : Fin 2 → MKRefreshModQView 2 1 97 (Negacyclic ℤ 1) Finset.univ)
      (hf : f ∈ (multiMKRefreshModQSimView (q := 97) 1 2 1 Finset.univ).support) :
      test f = true := by
    have h0 := (mem_support_piFin_iff _ f).mp hf 0
    rw [mkRefreshModQSimView, _root_.PMF.mem_support_bind_iff] at h0
    obtain ⟨u, _, h0⟩ := h0
    rw [_root_.PMF.mem_support_map_iff] at h0
    obtain ⟨e₀, _, heq⟩ := h0
    simp only [test]
    rw [← heq]
    simp only [Nat.cast_one, one_smul, map_sub, decide_eq_true_eq]
    abel
  have hε : ε < 1 := by
    simp only [ε, B_v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hph : ∀ k, (cts k).phase s = castPoly (vs k) := fun k => by fin_cases k <;> decide
  have hv : ∀ k p, |(vs k).coeffs p| ≤ B_v k := fun k p => by fin_cases k <;> fin_cases p <;> decide
  refine ⟨fun h => (by decide : (1 : ZMod 97) ≠ 2) (congrArg (fun c => (c.masks 0).coeffs 0) h),
    hph, hv, hε, ?_⟩
  rw [Probability.PMF.map_eq_pure_iff.mpr hreal_pt, Probability.PMF.map_eq_pure_iff.mpr hsim_pt]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.MultiKey
