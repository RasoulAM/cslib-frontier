/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirBootstrap
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Probabilistic Refresh Error Games and Multi-Query Simulation for Shamir Bootstrapping

Companion to `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirBootstrap` providing
probabilistic decryption/slot-error games, sub-Gaussian exponential tail bounds, exact `= 1`
overflow-shift sharpness theorems, and `Q`-query static-passive mod-`q` refresh simulation for
fault-tolerant `(k + 1)`-of-`n` Shamir one-round collective bootstrapping (`q → Q`, prime `q > n`,
`k < n`) (background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [Hoeffding1963], [Shamir1979], [Shoup2000Threshold],
[Vershynin2018]):

1. **Shamir BFV refresh decoding-error game** (`shamirBfvRefreshDecodeErrorGame`,
   `succProbability_shamirBfvRefreshDecodeErrorGame_le`,
   `succProbability_shamirBfvRefreshDecodeErrorGame_le_of_subgaussian`,
   `succProbability_shamirBfvRefreshDecodeErrorGame_shift_eq_one`): 3-tail union bound
   `δ_e + δ₀ + δ₁` via `shamirBfvRefresh_decrypt_eq`, sub-Gaussian tail charging only `S.card * d`
   for party noise `e₀`/`e₁`, and exact `= 1` failure under
   `(BFV.delta q t : ℤ) • BFV.plainLift δm` (`δm ≠ 0`, valid for arbitrary prime `q` without
   requiring `t ∣ q`).
2. **Shamir BGV refresh decoding-error game** (`shamirBgvRefreshDecodeErrorGame`,
   `succProbability_shamirBgvRefreshDecodeErrorGame_le`,
   `succProbability_shamirBgvRefreshDecodeErrorGame_le_of_subgaussian`,
   `succProbability_shamirBgvRefreshDecodeErrorGame_shift_eq_one`): 3-tail union bound via
   `shamirRefresh_bgvDecrypt_eq`, sub-Gaussian tail charging only `S.card * d`, and exact `= 1`
   mod-`q` wrap-around failure under `Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)` when
   `¬ t ∣ q`.
3. **Shamir CKKS refresh slot-error game** (`shamirCkksRefreshErrorGame`,
   `succProbability_shamirCkksRefreshErrorGame_le`,
   `succProbability_shamirCkksRefreshErrorGame_le_of_subgaussian`,
   `succProbability_shamirCkksRefreshErrorGame_shift_eq_one`): 3-tail union bound via
   `shamirRefresh_ckks_slot_error_le` at scale `(n!) ^ 2 * Δ` (cancelling `(n!) ^ 2`),
   sub-Gaussian tail charging only `S.card * d`, and exact `= 1` slot-shift failure under
   `(K : ℤ) • 1`.
4. **`Q`-query Shamir mod-`q` refresh simulation** (`MultiShamirRefreshModQView`,
   `multiShamirRefreshModQRealView`, `multiShamirRefreshModQSimView`,
   `multiShamirRefreshModQView_closeTo`): shares one uniform degree-`k` Shamir sharing `r` of `s`
   across `Q` refresh queries `cts : Fin Q → Ciphertext d q` with per-query participating sets
   `S : Fin Q → Finset (Fin n)` and fresh uniform masks/smudging errors, reusing
   `ThresholdFHE.multiShamir_closeTo` directly via the common superset
   `S_all := Finset.univ.biUnion S` (exact `= 0` at `Q = 0`).

## Scope

* All refresh error games fix keys, shares, and public masks `(s, r, s', s'_share, a, a')` and
  integrate over independent input-noise, mod-`q` smudging, mod-`Q` noise, and uniform mask laws.
  Party noise sub-Gaussian bounds charge only `S.card * d` (via
  `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`), never `n * d`.
* In sub-Gaussian corollaries, if any variance proxy `σ = 0`, Lean's real division yields
  `-(B + 1)² / 0 = 0`, so `2 * exp 0 = 2`, giving a valid trivial upper bound.
* `multiShamirRefreshModQView_closeTo` covers only the mod-`q` share component (excluding the
  accompanying mod-`Q` shares `shamirRefreshShare1`) for a static passive corrupt coalition
  `C ⊆ L` with `L.card = k` (callers with `C.card ≤ k` obtain `L` via
  `Finset.exists_superset_card_eq`). Its bound uses `(Finset.univ.biUnion S \ C).card` per query
  because `ThresholdFHE.multiShamir_closeTo` shares one common index superset across `Fin Q`
  (coinciding with `(S₀ \ C).card` when `S` is constant).
* Computational RLWE privacy of mod-`Q` shares, joint `(h₀, h₁)` simulation, adaptive queries,
  active/malicious corruptions, and distributed key generation are out of scope. All `Game` and
  `PMF`-valued views are `noncomputable`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshDecodeErrorGame`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvRefreshDecodeErrorGame`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirCkksRefreshErrorGame`: failure-event `Game`s for Shamir
  one-round BFV, BGV, and CKKS collective refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.MultiShamirRefreshModQView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiShamirRefreshModQRealView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiShamirRefreshModQSimView`: `Q`-query mod-`q` share view,
  real distribution, and simulator (independent of `s` and `v`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBfvRefreshDecodeErrorGame_le`,
  `succProbability_shamirBfvRefreshDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBfvRefreshDecodeErrorGame_shift_eq_one`:
  BFV refresh 3-tail bound, sub-Gaussian tail, and exact `= 1` plaintext-shift failure.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBgvRefreshDecodeErrorGame_le`,
  `succProbability_shamirBgvRefreshDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBgvRefreshDecodeErrorGame_shift_eq_one`:
  BGV refresh 3-tail bound, sub-Gaussian tail, and exact `= 1` mod-`q` wrap-around failure.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirCkksRefreshErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirCkksRefreshErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirCkksRefreshErrorGame_shift_eq_one`:
  CKKS refresh 3-tail bound, sub-Gaussian tail, and exact `= 1` constant-shift failure.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiShamirRefreshModQView_closeTo`: `Q`-query `CloseTo` bound
  reusing `ThresholdFHE.multiShamir_closeTo` (exact `= 0` at `Q = 0`).

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237, pp. 483–501.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption
  without Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), 2014, pp. 1–36.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  JASA 58(301), 1963, pp. 13–30.
* [A. Shamir, *How to Share a Secret*][Shamir1979], CACM 22(11), 1979, pp. 612–613.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open scoped BigOperators NNReal

/-! ### 1. Shamir BFV Collective Refresh Decoding-Error Game -/

/-- Failure-event `Game` for `(k + 1)`-of-`n` Shamir one-round BFV refresh over `S`: returns
`true` iff scaling `BFV.decrypt` by `((n!) ^ 2)⁻¹` fails to recover `m` over independent input
noise `errLaw`, mod-`q` smudging `e₀Law`, mod-`Q` noise `e₁Law`, and uniform plaintext masks. -/
@[expose] noncomputable def shamirBfvRefreshDecodeErrorGame {d t q Q k n : ℕ}
    [Fact q.Prime] [NeZero t] (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n))
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  errLaw.bind fun e =>
    e₀Law.bind fun e₀ =>
      e₁Law.bind fun e₁ =>
        (piFintype fun _ : Fin n => PMF.uniformOfFintype (Negacyclic (ZMod t) d)).map fun u =>
          let ct := BFV.encrypt t s a e m
          let sh := shamirShare hkn hnq r s
          decide ((((ZMod.unitOfCoprime (Nat.factorial n ^ 2)
              (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
            BFV.decrypt t s' (shamirBfvRefreshCombine t S ct a'
              (fun i => shamirBfvRefreshShare0 n t ct (sh i) (u i) (e₀ i))
              (fun i => shamirBfvRefreshShare1 n t a' (s'_share i) (u i) (e₁ i))) ≠ m)

/-- Three-tail union bound `δ_e + δ₀ + δ₁` for `shamirBfvRefreshDecodeErrorGame`, with party
noise bounds required only on `i ∈ S` and wrap conditions guarded by `d ≠ 0 →`. -/
theorem succProbability_shamirBfvRefreshDecodeErrorGame_le {d t q Q k n B_e B₀ B₁ : ℕ}
    [Fact q.Prime] [NeZero t] (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B₀) +
      (q % t) * ((Nat.factorial n ^ 2 + S.card * Nat.factorial n ^ 2) * (t - 1))) < q)
    (hQ : d ≠ 0 → 2 * (t * shamirBfvRefreshNoiseBound t Q n S.card B₁ +
      (Q % t) * (Nat.factorial n ^ 2 * (t - 1))) < Q)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : errLaw.toOuterMeasure {e | ¬ ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : e₀Law.toOuterMeasure
      {e₀ | ¬ ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : e₁Law.toOuterMeasure
      {e₁ | ¬ ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (shamirBfvRefreshDecodeErrorGame hkn hnq hcop r s S s' s'_share a a' errLaw e₀Law e₁Law
      m).succProbability ≤ δ_e + δ₀ + δ₁ := by
  unfold shamirBfvRefreshDecodeErrorGame
  refine succProbability_threeTail_le_of_clean _ _ _ _ _ _ _ _
    (fun e e₀ e₁ u he he₀ he₁ _ => ?_) htail_e htail₀ htail₁
  have hdec := shamirBfvRefresh_decrypt_eq hkn hnq hcop r s S hS s' s'_share hs'
    (BFV.encrypt t s a e m) a' m e u e₀ e₁ (BFV.phase_encrypt t s a e m) he he₀ he₁ hq hQ
  simp [hdec]

/-- Sub-Gaussian exponential tail corollary for `shamirBfvRefreshDecodeErrorGame`, charging only
`S.card * d` for party noise `e₀`/`e₁` and imposing no positivity guard on `σ_*`. -/
theorem succProbability_shamirBfvRefreshDecodeErrorGame_le_of_subgaussian
    {d t q Q k n B_e B₀ B₁ : ℕ} [Fact q.Prime] [NeZero t]
    {Ω_e Ω₀ Ω₁ : Type*} [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ l, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : ∀ i ∈ S, ∀ l, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ (i, l)).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ i ∈ S, ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ (i, l)).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B₀) +
      (q % t) * ((Nat.factorial n ^ 2 + S.card * Nat.factorial n ^ 2) * (t - 1))) < q)
    (hQ : d ≠ 0 → 2 * (t * shamirBfvRefreshNoiseBound t Q n S.card B₁ +
      (Q % t) * (Nat.factorial n ^ 2 * (t - 1))) < Q) :
    (shamirBfvRefreshDecodeErrorGame hkn hnq hcop r s S s' s'_share a a'
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      ((PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun l => val₀ (ω (i, l)))
      ((PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun l => val₁ (ω (i, l)))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_shamirBfvRefreshDecodeErrorGame_le hkn hnq hcop r s S hS s' s'_share hs' a a'
    _ _ _ m hq hQ
    (toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ₀ val₀ σ₀ B₀ hsub₀)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ₁ val₁ σ₁ B₁ hsub₁)

/-- Exact `= 1` overflow failure for `shamirBfvRefreshDecodeErrorGame`: shifting any
`B_e`-supported `errLaw` by `(BFV.delta q t : ℤ) • BFV.plainLift δm` (`δm ≠ 0`) forces recovery
of `m + δm ≠ m` on every supported draw, without requiring `t ∣ q`. -/
theorem succProbability_shamirBfvRefreshDecodeErrorGame_shift_eq_one {d t q Q k n B_e B₀ B₁ : ℕ}
    [Fact q.Prime] [NeZero t] (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (m δm : Negacyclic (ZMod t) d) (hδm : δm ≠ 0)
    (hq : d ≠ 0 → 2 * (t * (Nat.factorial n ^ 2 * (B_e + q % t) +
      S.card * Nat.factorial n ^ 2 * B₀) +
      (q % t) * ((Nat.factorial n ^ 2 + S.card * Nat.factorial n ^ 2) * (t - 1))) < q)
    (hQ : d ≠ 0 → 2 * (t * shamirBfvRefreshNoiseBound t Q n S.card B₁ +
      (Q % t) * (Nat.factorial n ^ 2 * (t - 1))) < Q) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (shamirBfvRefreshDecodeErrorGame hkn hnq hcop r s S s' s'_share a a'
      (errLaw.map (· + e_shift)) e₀Law e₁Law m).succProbability = 1 := by
  intro e_shift
  unfold shamirBfvRefreshDecodeErrorGame
  refine succProbability_threeBind_eq_one_of_fail _ _ _ _ _ fun e' he' e₀ he₀ e₁ he₁ u _ => ?_
  obtain ⟨e, he_supp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he'
  let e_eff : Negacyclic ℤ d := e - ((q % t : ℕ) : ℤ) • BFV.addWrap m δm
  have hphase : BFV.PhaseRel t s (BFV.encrypt t s a (e + e_shift) m)
      (BFV.plainLift (m + δm)) e_eff := by
    rw [BFV.PhaseRel, BFV.phase_encrypt,
      show (BFV.delta q t : ℤ) • BFV.plainLift m + (e + e_shift) =
        (BFV.delta q t : ℤ) • (BFV.plainLift m + BFV.plainLift δm) + e by
        dsimp only [e_shift]
        rw [smul_add]
        abel,
      BFV.plainLift_add_eq m δm, smul_add, map_add, map_add, BFV.castPoly_delta_mul_t]
    simp only [e_eff, map_add, map_sub]
    abel
  have he_eff l : |e_eff.coeffs l| ≤ ((B_e + q % t : ℕ) : ℤ) := by
    have htri := abs_sub (e.coeffs l) (((q % t : ℕ) : ℤ) * (BFV.addWrap m δm).coeffs l)
    rw [abs_mul, Int.abs_natCast] at htri
    have hbd := mul_le_mul_of_nonneg_left (BFV.abs_addWrap_le_one m δm l)
      (Int.natCast_nonneg (q % t))
    simp only [e_eff, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add]
    linarith [he e he_supp l]
  have hdec := shamirBfvRefresh_decrypt_eq hkn hnq hcop r s S hS s' s'_share hs'
    (BFV.encrypt t s a (e + e_shift) m) a' (m + δm) e_eff u e₀ e₁ hphase he_eff
    (h₀ e₀ he₀) (h₁ e₁ he₁) hq hQ
  simp [hdec, show m + δm ≠ m from fun h => hδm (add_eq_left.mp h)]

/-! ### 2. Shamir BGV Collective Refresh Decoding-Error Game -/

/-- Failure-event `Game` for `(k + 1)`-of-`n` Shamir one-round BGV refresh (`η = t`) over `S`:
returns `true` iff scaling `BGV.decrypt` by `((n!) ^ 2)⁻¹` fails to recover `m` over independent
input noise `errLaw`, mod-`q` smudging `e₀Law`, mod-`Q` noise `e₁Law`, and uniform integer masks
in `[-B_u, B_u]^d`. -/
@[expose] noncomputable def shamirBgvRefreshDecodeErrorGame {d t q Q k n : ℕ}
    [Fact q.Prime] (B_u : ℕ) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n))
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  errLaw.bind fun e =>
    e₀Law.bind fun e₀ =>
      e₁Law.bind fun e₁ =>
        (piFintype fun _ : Fin n => polyUniformPMF d B_u).map fun u =>
          let ct := BGV.encrypt t s a e m
          let sh := shamirShare hkn hnq r s
          decide ((((ZMod.unitOfCoprime (Nat.factorial n ^ 2)
              (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
            BGV.decrypt t s' (shamirRefreshCombine S ct a'
              (fun i => shamirRefreshShare0 n t ct (sh i) (u i) (e₀ i))
              (fun i => shamirRefreshShare1 n t a' (s'_share i) (u i) (e₁ i))) ≠ m)

/-- Three-tail union bound `δ_e + δ₀ + δ₁` for `shamirBgvRefreshDecodeErrorGame` with
`B_v := t / 2 + t * B_e`, charging only `i ∈ S` and guarding wrap bounds on `d ≠ 0 →`. -/
theorem succProbability_shamirBgvRefreshDecodeErrorGame_le {d t q Q k n B_u B_e B₀ B₁ : ℕ}
    [Fact q.Prime] [NeZero t] (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
      S.card * Nat.factorial n ^ 2 * (B_u + t * B₀)) < q)
    (hQ : d ≠ 0 → 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
      t * shamirRefreshNoiseBound n S.card B₀ B₁) < Q)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : errLaw.toOuterMeasure {e | ¬ ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : e₀Law.toOuterMeasure
      {e₀ | ¬ ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : e₁Law.toOuterMeasure
      {e₁ | ¬ ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (shamirBgvRefreshDecodeErrorGame B_u hkn hnq hcop r s S s' s'_share a a' errLaw e₀Law e₁Law
      m).succProbability ≤ δ_e + δ₀ + δ₁ := by
  unfold shamirBgvRefreshDecodeErrorGame
  refine succProbability_threeTail_le_of_clean _ _ _ _ _ _ _ _
    (fun e e₀ e₁ u he he₀ he₁ hu => ?_) htail_e htail₀ htail₁
  have hu' : ∀ i ∈ S, ∀ l : Fin d, |(u i).coeffs l| ≤ (B_u : ℤ) := fun i _ =>
    (mem_support_polyUniformPMF d B_u _).mp ((mem_support_piFintype_iff _ _).mp hu i)
  have hdec := shamirRefresh_bgvDecrypt_eq hkn hnq hcop r s S hS s' s'_share hs'
    (BGV.encrypt t s a e m) a' (centerLiftPoly m + (t : ℤ) • e) m u e₀ e₁
    (BGV.phase_encrypt t s a e m)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (BGV.abs_encrypt_phase_le m he) hu' he₀ he₁ hq hQ
  simp [hdec]

/-- Sub-Gaussian exponential tail corollary for `shamirBgvRefreshDecodeErrorGame`, charging only
`S.card * d` for party noise `e₀`/`e₁` and imposing no positivity guard on `σ_*`. -/
theorem succProbability_shamirBgvRefreshDecodeErrorGame_le_of_subgaussian
    {d t q Q k n B_u B_e B₀ B₁ : ℕ} [Fact q.Prime] [NeZero t]
    {Ω_e Ω₀ Ω₁ : Type*} [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ l, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : ∀ i ∈ S, ∀ l, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ (i, l)).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ i ∈ S, ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ (i, l)).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
      S.card * Nat.factorial n ^ 2 * (B_u + t * B₀)) < q)
    (hQ : d ≠ 0 → 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
      t * shamirRefreshNoiseBound n S.card B₀ B₁) < Q) :
    (shamirBgvRefreshDecodeErrorGame B_u hkn hnq hcop r s S s' s'_share a a'
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      ((PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun l => val₀ (ω (i, l)))
      ((PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun l => val₁ (ω (i, l)))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_shamirBgvRefreshDecodeErrorGame_le hkn hnq hcop r s S hS s' s'_share hs' a a'
    _ _ _ m hq hQ
    (toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ₀ val₀ σ₀ B₀ hsub₀)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ₁ val₁ σ₁ B₁ hsub₁)

/-- Exact `= 1` mod-`q` wrap-around failure for `shamirBgvRefreshDecodeErrorGame`: shifting any
`B_e`-supported `errLaw` by `Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)` when `¬ t ∣ q` and
`[NeZero d]` shifts the recovered plaintext by `-(q : ZMod t) ≠ 0` on every supported draw. -/
theorem succProbability_shamirBgvRefreshDecodeErrorGame_shift_eq_one
    {d t q Q k n B_u B_e B₀ B₁ : ℕ} [Fact q.Prime] [NeZero d] (hdvd : ¬ t ∣ q)
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e + q % t) +
      S.card * Nat.factorial n ^ 2 * (B_u + t * B₀)) < q)
    (hQ : 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e + q % t) +
      t * shamirRefreshNoiseBound n S.card B₀ B₁) < Q) :
    let e_shift : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)
    (shamirBgvRefreshDecodeErrorGame B_u hkn hnq hcop r s S s' s'_share a a'
      (errLaw.map (· + e_shift)) e₀Law e₁Law m).succProbability = 1 := by
  have : NeZero t := ⟨fun ht => by
    subst ht
    have hfac : 0 < Nat.factorial n ^ 2 := pow_pos (Nat.factorial_pos n) 2
    have hqpos : 0 < q := (Fact.out : q.Prime).pos
    have h1 : q ≤ Nat.factorial n ^ 2 * q := Nat.le_mul_of_pos_left q hfac
    simp only [Nat.zero_div, zero_mul, add_zero, zero_add, Nat.mod_zero] at hq
    omega⟩
  intro e_shift
  unfold shamirBgvRefreshDecodeErrorGame
  refine succProbability_threeBind_eq_one_of_fail _ _ _ _ _ fun e' he' e₀ he₀ e₁ he₁ u hu => ?_
  obtain ⟨e, he_supp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he'
  let oneZ : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => (1 : ℤ)
  obtain ⟨hphase, hmod, hv⟩ :=
    BGV.phase_encrypt_add_shift s a e oneZ (he e he_supp) (fun _ => by simp [oneZ]) m
  have hsh : ((q / t : ℕ) : ℤ) • oneZ = e_shift := Negacyclic.ext (funext fun l => by
    simp only [oneZ, e_shift, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, mul_one])
  have hdec := shamirRefresh_bgvDecrypt_eq hkn hnq hcop r s S hS s' s'_share hs'
    (BGV.encrypt t s a (e + e_shift) m) a' _ (m - (q : ZMod t) • castPoly oneZ) u e₀ e₁
    (hsh ▸ hphase) hmod hv (fun i _ => (mem_support_polyUniformPMF d B_u _).mp
      ((mem_support_piFintype_iff _ _).mp hu i)) (h₀ e₀ he₀) (h₁ e₁ he₁) (fun _ => hq) (fun _ => hQ)
  have hne := BGV.sub_natSmul_ne_self_of_not_dvd m (castPoly oneZ) ⟨0, NeZero.pos d⟩
    (by simp [oneZ]) hdvd
  simp [hdec, hne]

/-! ### 3. Shamir CKKS Collective Refresh Slot-Error Game -/

open Classical in
/-- Failure-event `Game` for `(k + 1)`-of-`n` Shamir one-round CKKS refresh (`η = 1`) over `S`:
returns `true` iff the centered-lift canonical-embedding error at slot `j` decoded at scale
`(n!) ^ 2 * Δ` exceeds `ε_target`. -/
@[expose] noncomputable def shamirCkksRefreshErrorGame {d q Q k n : ℕ}
    [Fact q.Prime] (hd : d ≠ 0) (B_u : ℕ) (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n))
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d) (errLaw : PMF (Negacyclic ℤ d))
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (Δ : ℝ) (j : Fin (d / 2)) (w : ℂ) (ε_target : ℝ) : Game :=
  errLaw.bind fun e =>
    e₀Law.bind fun e₀ =>
      e₁Law.bind fun e₁ =>
        (piFintype fun _ : Fin n => polyUniformPMF d B_u).map fun u =>
          let ct : Ciphertext d q := ⟨a, a * s + castPoly (v₀ + e)⟩
          let sh := shamirShare hkn hnq r s
          let ct_out := shamirRefreshCombine S ct a'
            (fun i => shamirRefreshShare0 n 1 ct (sh i) (u i) (e₀ i))
            (fun i => shamirRefreshShare1 n 1 a' (s'_share i) (u i) (e₁ i))
          decide (ε_target <
            ‖CKKS.embedInt hd (centerLiftPoly (ct_out.phase s')) j /
              (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ : ℂ) - w‖)

private theorem exists_centerLift_shamirCkksRefresh {d q Q k n B_u B_v₀ B_e B₀ B₁ : ℕ}
    [Fact q.Prime] (hd : d ≠ 0) (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ e : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (Δ B_err : ℝ) (hΔ : 0 < Δ) (j : Fin (d / 2)) (w : ℂ)
    (hv₀ : ∀ l : Fin d, |v₀.coeffs l| ≤ (B_v₀ : ℤ))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hu : u ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_u).support)
    (he₀ : ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (he₁ : ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (hq : 2 * (Nat.factorial n ^ 2 * (B_v₀ + B_e) +
      S.card * Nat.factorial n ^ 2 * (B_u + B₀)) < q)
    (hQ : 2 * (Nat.factorial n ^ 2 * (B_v₀ + B_e) +
      shamirRefreshNoiseBound n S.card B₀ B₁) < Q)
    (herr : ‖CKKS.embedInt hd (v₀ + e) j - (Δ : ℂ) * w‖ ≤ B_err) :
    let ct : Ciphertext d q := ⟨a, a * s + castPoly (v₀ + e)⟩
    let sh := shamirShare hkn hnq r s
    let ct_out := shamirRefreshCombine S ct a'
      (fun i => shamirRefreshShare0 n 1 ct (sh i) (u i) (e₀ i))
      (fun i => shamirRefreshShare1 n 1 a' (s'_share i) (u i) (e₁ i))
    ∃ v' : Negacyclic ℤ d,
      centerLiftPoly (ct_out.phase s') = v' ∧
      ‖CKKS.embedInt hd v' j / (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ : ℂ) - w‖ ≤
        (B_err + (d : ℝ) * (S.card * (B₁ + B₀) : ℕ)) / Δ := by
  intro ct sh ct_out
  have hv l : |(v₀ + e).coeffs l| ≤ ((B_v₀ + B_e : ℕ) : ℤ) := by
    simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
      (abs_add_le _ _).trans (add_le_add (hv₀ l) (he l))
  have hu' : ∀ i ∈ S, ∀ l : Fin d, |(u i).coeffs l| ≤ (B_u : ℤ) := fun i _ =>
    (mem_support_polyUniformPMF d B_u _).mp ((mem_support_piFintype_iff _ _).mp hu i)
  obtain ⟨v', hph, hslot, hv'⟩ := shamirRefresh_ckks_slot_error_le hd hkn hnq r s S hS s'
    s'_share hs' ct a' (v₀ + e) u e₀ e₁ Δ B_err hΔ w (add_sub_cancel_left (a * s) _)
    hv hu' he₀ he₁ hq j herr
  refine ⟨v', ?_, hslot⟩
  rw [hph]
  refine centerLiftPoly_castPoly_eq fun l => ?_
  have hQ' : (2 : ℤ) * ((Nat.factorial n ^ 2 * (B_v₀ + B_e) +
      shamirRefreshNoiseBound n S.card B₀ B₁ : ℕ) : ℤ) < Q := by exact_mod_cast hQ
  linarith [hv' l]

/-- Three-tail union bound `δ_e + δ₀ + δ₁` for `shamirCkksRefreshErrorGame` at scale
`(n!) ^ 2 * Δ`, charging only `i ∈ S`. -/
theorem succProbability_shamirCkksRefreshErrorGame_le {d q Q k n B_u B_v₀ B_e B₀ B₁ : ℕ}
    [Fact q.Prime] (hd : d ≠ 0) (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d) (errLaw : PMF (Negacyclic ℤ d))
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (Δ B_err ε_target : ℝ) (hΔ : 0 < Δ) (j : Fin (d / 2)) (w : ℂ)
    (hv₀ : ∀ l : Fin d, |v₀.coeffs l| ≤ (B_v₀ : ℤ))
    (herr : ‖CKKS.embedInt hd v₀ j - (Δ : ℂ) * w‖ ≤ B_err)
    (hq : 2 * (Nat.factorial n ^ 2 * (B_v₀ + B_e) +
      S.card * Nat.factorial n ^ 2 * (B_u + B₀)) < q)
    (hQ : 2 * (Nat.factorial n ^ 2 * (B_v₀ + B_e) +
      shamirRefreshNoiseBound n S.card B₀ B₁) < Q)
    (hε : (B_err + (d : ℝ) * (B_e : ℝ) + (d : ℝ) * (S.card * (B₁ + B₀) : ℕ)) / Δ ≤ ε_target)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : errLaw.toOuterMeasure {e | ¬ ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : e₀Law.toOuterMeasure
      {e₀ | ¬ ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : e₁Law.toOuterMeasure
      {e₁ | ¬ ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (shamirCkksRefreshErrorGame hd B_u hkn hnq r s S s' s'_share a a' v₀ errLaw e₀Law e₁Law Δ j w
      ε_target).succProbability ≤ δ_e + δ₀ + δ₁ := by
  unfold shamirCkksRefreshErrorGame
  refine succProbability_threeTail_le_of_clean _ _ _ _ _ _ _ _
    (fun e e₀ e₁ u he he₀ he₁ hu => ?_) htail_e htail₀ htail₁
  have hve : ‖CKKS.embedInt hd (v₀ + e) j - (Δ : ℂ) * w‖ ≤ B_err + (d : ℝ) * (B_e : ℝ) := by
    have h1 : ‖CKKS.embedInt hd e j‖ ≤ (d : ℝ) * (B_e : ℝ) :=
      CKKS.norm_embedInt_le hd e (fun l => by exact_mod_cast he l) j
    rw [show CKKS.embedInt hd (v₀ + e) j - (Δ : ℂ) * w =
        (CKKS.embedInt hd v₀ j - (Δ : ℂ) * w) + CKKS.embedInt hd e j by
      simp only [map_add, Pi.add_apply]
      ring]
    exact (norm_add_le _ _).trans (add_le_add herr h1)
  obtain ⟨v', hcl, hslot⟩ := exists_centerLift_shamirCkksRefresh hd hkn hnq r s S hS s' s'_share
    hs' a a' v₀ e u e₀ e₁ Δ (B_err + (d : ℝ) * (B_e : ℝ)) hΔ j w hv₀ he hu he₀ he₁ hq hQ hve
  dsimp only
  rw [hcl]
  exact decide_eq_false (not_lt.mpr (hslot.trans hε))

/-- Sub-Gaussian exponential tail corollary for `shamirCkksRefreshErrorGame`, charging only
`S.card * d` for party noise `e₀`/`e₁` and imposing no positivity guard on `σ_*`. -/
theorem succProbability_shamirCkksRefreshErrorGame_le_of_subgaussian
    {d q Q k n B_u B_v₀ B_e B₀ B₁ : ℕ} [Fact q.Prime] (hd : d ≠ 0)
    {Ω_e Ω₀ Ω₁ : Type*} [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ l, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : ∀ i ∈ S, ∀ l, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ (i, l)).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ i ∈ S, ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ (i, l)).toMeasure)
    (Δ B_err ε_target : ℝ) (hΔ : 0 < Δ) (j : Fin (d / 2)) (w : ℂ)
    (hv₀ : ∀ l : Fin d, |v₀.coeffs l| ≤ (B_v₀ : ℤ))
    (herr : ‖CKKS.embedInt hd v₀ j - (Δ : ℂ) * w‖ ≤ B_err)
    (hq : 2 * (Nat.factorial n ^ 2 * (B_v₀ + B_e) +
      S.card * Nat.factorial n ^ 2 * (B_u + B₀)) < q)
    (hQ : 2 * (Nat.factorial n ^ 2 * (B_v₀ + B_e) +
      shamirRefreshNoiseBound n S.card B₀ B₁) < Q)
    (hε : (B_err + (d : ℝ) * (B_e : ℝ) + (d : ℝ) * (S.card * (B₁ + B₀) : ℕ)) / Δ ≤ ε_target) :
    (shamirCkksRefreshErrorGame hd B_u hkn hnq r s S s' s'_share a a' v₀
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      ((PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun l => val₀ (ω (i, l)))
      ((PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun l => val₁ (ω (i, l)))
      Δ j w ε_target).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_shamirCkksRefreshErrorGame_le hd hkn hnq r s S hS s' s'_share hs' a a' v₀
    _ _ _ Δ B_err ε_target hΔ j w hv₀ herr hq hQ hε
    (toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ₀ val₀ σ₀ B₀ hsub₀)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ₁ val₁ σ₁ B₁ hsub₁)

/-- Exact `= 1` slot-shift failure for `shamirCkksRefreshErrorGame`: shifting any `B_e`-supported
`errLaw` by `(K : ℤ) • (1 : Negacyclic ℤ d)` forces exceedance of `ε_target` at scale
`(n!) ^ 2 * Δ` on every supported draw whenever
`ε_target + (B_err + d * B_e + d * (S.card * (B₁ + B₀))) / Δ < K / Δ`. -/
theorem succProbability_shamirCkksRefreshErrorGame_shift_eq_one
    {d q Q k n B_u B_v₀ B_e K B₀ B₁ : ℕ} [Fact q.Prime] (hd : d ≠ 0) (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d) (errLaw : PMF (Negacyclic ℤ d))
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (Δ B_err ε_target : ℝ) (hΔ : 0 < Δ) (j : Fin (d / 2)) (w : ℂ)
    (hv₀ : ∀ l : Fin d, |v₀.coeffs l| ≤ (B_v₀ : ℤ))
    (herr : ‖CKKS.embedInt hd v₀ j - (Δ : ℂ) * w‖ ≤ B_err)
    (hq : 2 * (Nat.factorial n ^ 2 * (B_v₀ + (B_e + K)) +
      S.card * Nat.factorial n ^ 2 * (B_u + B₀)) < q)
    (hQ : 2 * (Nat.factorial n ^ 2 * (B_v₀ + (B_e + K)) +
      shamirRefreshNoiseBound n S.card B₀ B₁) < Q)
    (hK : ε_target + (B_err + (d : ℝ) * (B_e : ℝ) + (d : ℝ) * (S.card * (B₁ + B₀) : ℕ)) / Δ <
      (K : ℝ) / Δ) :
    let e_shift : Negacyclic ℤ d := (K : ℤ) • (1 : Negacyclic ℤ d)
    (shamirCkksRefreshErrorGame hd B_u hkn hnq r s S s' s'_share a a' v₀
      (errLaw.map (· + e_shift)) e₀Law e₁Law Δ j w ε_target).succProbability = 1 := by
  intro e_shift
  unfold shamirCkksRefreshErrorGame
  refine succProbability_threeBind_eq_one_of_fail _ _ _ _ _ fun e' he' e₀ he₀ e₁ he₁ u hu => ?_
  obtain ⟨e, he_supp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he'
  have hsh_bd l : |(e + e_shift).coeffs l| ≤ ((B_e + K : ℕ) : ℤ) := by
    have hsK : |e_shift.coeffs l| ≤ (K : ℤ) := by
      simp only [e_shift, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one]
      split_ifs <;> simp
    simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
      (abs_add_le _ _).trans (add_le_add (he e he_supp l) hsK)
  have herr_sh : ‖CKKS.embedInt hd (v₀ + (e + e_shift)) j - (Δ : ℂ) * (w + (K : ℂ) / (Δ : ℂ))‖ ≤
      B_err + (d : ℝ) * (B_e : ℝ) := by
    have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    have h1 := CKKS.norm_embedInt_le (B := (B_e : ℝ)) hd e
      (fun l => by exact_mod_cast he e he_supp l) j
    have heq : CKKS.embedInt hd (v₀ + (e + e_shift)) j - (Δ : ℂ) * (w + (K : ℂ) / (Δ : ℂ)) =
        (CKKS.embedInt hd v₀ j - (Δ : ℂ) * w) + CKKS.embedInt hd e j := by
      simp only [e_shift, zsmul_eq_mul, mul_one, Int.cast_natCast, map_add, map_natCast,
        Pi.add_apply, Pi.natCast_apply]
      field_simp
      ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add herr h1)
  obtain ⟨v', hcl, hslot⟩ := exists_centerLift_shamirCkksRefresh hd hkn hnq r s S hS s' s'_share
    hs' a a' v₀ (e + e_shift) u e₀ e₁ Δ (B_err + (d : ℝ) * (B_e : ℝ)) hΔ j (w + (K : ℂ) / (Δ : ℂ))
    hv₀ hsh_bd hu (h₀ e₀ he₀) (h₁ e₁ he₁) hq hQ herr_sh
  dsimp only
  rw [hcl]
  have hnormK : (K : ℝ) / Δ ≤
      ‖CKKS.embedInt hd v' j / (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ : ℂ) - w‖ +
      ‖CKKS.embedInt hd v' j / (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ : ℂ) -
        (w + (K : ℂ) / (Δ : ℂ))‖ := by
    have hsub := norm_sub_le (CKKS.embedInt hd v' j / (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ : ℂ) - w)
      (CKKS.embedInt hd v' j / (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ : ℂ) - (w + (K : ℂ) / (Δ : ℂ)))
    rw [sub_sub_sub_cancel_left, add_sub_cancel_left, norm_div, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hΔ.le] at hsub
    exact hsub
  exact decide_eq_true (by linarith)

/-! ### 4. `Q`-Query Shamir Mod-`q` Refresh Simulation -/

/-- Multi-query mod-`q` share adversary view for `Q` Shamir one-round refresh executions sharing
one secret sharing `r`: corrupt secret shares on `C` once, paired per query `qIdx : Fin Q` with
corrupt coins `(u_C, e_C)` on `C` and all mod-`q` shares on `S qIdx` (excluding mod-`Q` shares). -/
abbrev MultiShamirRefreshModQView (d q n Q : ℕ) (S : Fin Q → Finset (Fin n))
    (C : Finset (Fin n)) : Type :=
  (C → Negacyclic (ZMod q) d) ×
    ((qIdx : Fin Q) →
      (C → Negacyclic ℤ d × Negacyclic ℤ d) × (S qIdx → Negacyclic (ZMod q) d))

/-- Real `Q`-query mod-`q` share distribution for `η`-scaled Shamir one-round refresh: samples
one uniform degree-`k` Shamir sharing `r` of `s` across all `Q` queries, and fresh independent
masks in `[-B_u, B_u]^d` and smudging errors in `[-B₀, B₀]^d` per query. -/
@[expose] noncomputable def multiShamirRefreshModQRealView {d q k n Q : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (η B_u B₀ : ℕ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (S : Fin Q → Finset (Fin n)) (C : Finset (Fin n)) :
    PMF (MultiShamirRefreshModQView d q n Q S C) :=
  (PMF.uniformOfFintype (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
    let shares := shamirShare hkn hnq r s
    (PMF.piFin fun qIdx : Fin Q =>
      (piFintype fun _ : ↥(S qIdx \ C) => polyUniformPMF d B_u).bind fun u_H =>
        (piFintype fun _ : C => polyUniformPMF d B_u).bind fun u_C =>
          (piFintype fun _ : C => polyUniformPMF d B₀).bind fun e_C =>
            (piFintype fun _ : ↥(S qIdx \ C) => polyUniformPMF d B₀).map fun e_H =>
              (fun i : C => (u_C i, e_C i),
               fun i : S qIdx =>
                 if hi : i.val ∈ C then
                   shamirRefreshShare0 n η (cts qIdx) (shares i.val)
                     (u_C ⟨i.val, hi⟩) (e_C ⟨i.val, hi⟩)
                 else
                   let j : ↥(S qIdx \ C) := ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
                   shamirRefreshShare0 n η (cts qIdx) (shares i.val) (u_H j) (e_H j))).map
      (fun i : C => shares i.val, ·)

/-- Simulated `Q`-query mod-`q` share distribution via `multiShamirSim` on the common superset
`S_all := Finset.univ.biUnion S` and padding set `L ⊇ C` (`L.card = k`) with zero targets:
independent of `s` and ciphertext phases `vs`. -/
@[expose] noncomputable def multiShamirRefreshModQSimView {d q k n Q : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (η B_u B₀ : ℕ) (cts : Fin Q → Ciphertext d q)
    (S : Fin Q → Finset (Fin n)) (C L : Finset (Fin n)) (hCL : C ⊆ L) :
    PMF (MultiShamirRefreshModQView d q n Q S C) :=
  let S_all := Finset.univ.biUnion S
  (multiShamirSim hkn hnq (-1) B_u cts (fun _ => 0) S_all C L hCL).bind fun tr =>
    (PMF.piFin fun qIdx : Fin Q =>
      (piFintype fun _ : C => polyUniformPMF d B_u).bind fun u_C =>
        (piFintype fun _ : C => polyUniformPMF d B₀).bind fun e_C =>
          (piFintype fun _ : ↥(S qIdx \ C) => polyUniformPMF d B₀).map fun e_H =>
            (fun i : C => (u_C i, e_C i),
             fun i : S qIdx =>
               if hi : i.val ∈ C then
                 shamirRefreshShare0 n η (cts qIdx) (tr.1 ⟨i.val, hi⟩)
                   (u_C ⟨i.val, hi⟩) (e_C ⟨i.val, hi⟩)
               else
                 let j : ↥(S_all \ C) := ⟨i.val, Finset.mem_sdiff.mpr
                   ⟨Finset.mem_biUnion.mpr ⟨qIdx, Finset.mem_univ _, i.property⟩, hi⟩⟩
                 tr.2 qIdx j +
                   castPoly ((η : ℤ) • e_H ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩))).map
      (tr.1, ·)

private theorem piFin_dep_bind :
    ∀ {k : ℕ} {α β : Fin k → Type*} (p : ∀ i, PMF (α i)) (K : ∀ i, α i → PMF (β i)),
      (PMF.piFin p).bind (fun x => PMF.piFin fun j => K j (x j)) =
        PMF.piFin fun j => (p j).bind (K j)
  | 0, _, _, _, _ => by simp [PMF.piFin]
  | _ + 1, _, _, p, K => by
    dsimp only [PMF.piFin]
    rw [_root_.PMF.bind_bind, _root_.PMF.bind_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [_root_.PMF.bind_map]
    dsimp only [Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    rw [← piFin_dep_bind (fun j => p j.succ) (fun j => K j.succ)]
    pmf_swap

private theorem piFintype_map_restrict {α β : Type*} {U T : Finset α}
    (hUT : U ⊆ T) (μ : PMF β) :
    (piFintype fun _ : ↥T => μ).map (fun f (i : ↥U) => f ⟨i.val, hUT i.property⟩) =
      piFintype fun _ : ↥U => μ := by
  classical
  let eSum : ↥U ⊕ ↥(T \ U) ≃ ↥T :=
    ⟨Sum.elim (fun i => ⟨i.val, hUT i.property⟩)
        (fun i => ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩),
     fun i => if hi : i.val ∈ U then Sum.inl ⟨i.val, hi⟩
        else Sum.inr ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩,
     by rintro (⟨_, hx⟩ | ⟨_, hx⟩)
        · simp [hx]
        · simp [(Finset.mem_sdiff.mp hx).2],
     fun ⟨x, hx⟩ => by by_cases hxU : x ∈ U <;> simp [hxU]⟩
  let e := (Equiv.arrowCongr eSum.symm (Equiv.refl β)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  have hp g' h : (fun i : ↥U => e.symm (g', h) ⟨i.val, hUT i.property⟩) = g' :=
    funext fun ⟨_, hx⟩ => by simp [e, eSum, hx]
  ext g
  rw [PMF.map_apply, ← e.symm.tsum_eq, tsum_prod', tsum_eq_single g]
  · simp only [hp, ↓reduceIte, piFintype_apply]
    simp_rw [show ∀ h, ∏ i : ↥T, μ (e.symm (g, h) i) =
        (∏ i : ↥U, μ (g i)) * ∏ i : ↥(T \ U), μ (h i) from fun h =>
        (Fintype.prod_equiv eSum (Sum.elim (fun i => μ (g i)) (fun i => μ (h i)))
          (fun i => μ (e.symm (g, h) i)) (by
          rintro (⟨_, hx⟩ | ⟨_, hx⟩)
          · simp [e, eSum, hx]
          · simp [e, eSum, (Finset.mem_sdiff.mp hx).2])).symm.trans (Fintype.prod_sum_type _),
      ENNReal.tsum_mul_left, ← piFintype_apply, PMF.tsum_coe, mul_one]
  · exact fun g' hg' => tsum_eq_zero_iff.mpr fun _ => by simp [hp, Ne.symm hg']

/-- Unconditional `Q`-query `CloseTo` bound between `multiShamirRefreshModQRealView` and
`multiShamirRefreshModQSimView`, reusing `ThresholdFHE.multiShamir_closeTo` directly on
`S_all := Finset.univ.biUnion S` (exact `= 0` at `Q = 0`). -/
theorem multiShamirRefreshModQView_closeTo {d q k n Q : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (η B_u B₀ : ℕ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (vs : Fin Q → Negacyclic ℤ d) (B_v : Fin Q → ℕ)
    (S : Fin Q → Finset (Fin n)) (C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k)
    (hphase : ∀ qIdx : Fin Q, (cts qIdx).phase s = castPoly (vs qIdx))
    (hv : ∀ qIdx : Fin Q, ∀ l : Fin d, |(vs qIdx).coeffs l| ≤ (B_v qIdx : ℤ)) :
    let S_all := Finset.univ.biUnion S
    CloseTo (multiShamirRefreshModQRealView hkn hnq η B_u B₀ s cts S C)
      (multiShamirRefreshModQSimView hkn hnq η B_u B₀ cts S C L hCL)
      (∑ qIdx : Fin Q,
        ((((S_all \ C).card * d * Nat.factorial n ^ 2 * B_v qIdx : ℕ) : ℝ≥0) /
          (2 * B_u + 1) : ℝ≥0)) := by
  intro S_all
  let row (qIdx : Fin Q) (sC : C → Negacyclic (ZMod q) d) (pH : ↥(S_all \ C) → _) :=
    (piFintype fun _ : C => polyUniformPMF d B_u).bind fun u_C =>
      (piFintype fun _ : C => polyUniformPMF d B₀).bind fun e_C =>
        (piFintype fun _ : ↥(S qIdx \ C) => polyUniformPMF d B₀).map fun e_H =>
          (fun i : C => (u_C i, e_C i), fun i : S qIdx =>
            if hi : i.val ∈ C then shamirRefreshShare0 n η (cts qIdx) (sC ⟨i.val, hi⟩)
              (u_C ⟨i.val, hi⟩) (e_C ⟨i.val, hi⟩)
            else pH ⟨i.val, Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨qIdx, Finset.mem_univ _, i.property⟩, hi⟩⟩ +
              castPoly ((η : ℤ) • e_H ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩))
  let post (tr : (C → _) × (Fin Q → ↥(S_all \ C) → _)) :=
    (PMF.piFin fun qIdx : Fin Q => row qIdx tr.1 (tr.2 qIdx)).map (tr.1, ·)
  have hreal : multiShamirRefreshModQRealView hkn hnq η B_u B₀ s cts S C =
      (multiShamirReal hkn hnq (-1) B_u s cts S_all C).bind post := by
    rw [multiShamirRefreshModQRealView, multiShamirReal, _root_.PMF.bind_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [_root_.PMF.bind_map, piFintype_eq_map_piFin _ (Equiv.refl (Fin Q)), _root_.PMF.bind_map]
    conv_rhs =>
      dsimp only [post, Function.comp_def]
      rw [← _root_.PMF.map_bind]
    refine congrArg (_root_.PMF.map _) ((congrArg PMF.piFin (funext fun qIdx => ?_)).trans
      (piFin_dep_bind (fun _ => piFintype fun _ : ↥(S_all \ C) => polyUniformPMF d B_u)
        (fun qIdx u_H => row qIdx (fun i => shamirShare hkn hnq r s i.val) fun i =>
          shamirPartial n (-1) (cts qIdx) (shamirShare hkn hnq r s i.val) (u_H i))).symm)
    dsimp only [row, Equiv.refl_symm, Equiv.refl_apply]
    rw [← piFintype_map_restrict (Finset.sdiff_subset_sdiff
      (Finset.subset_biUnion_of_mem S (Finset.mem_univ qIdx)) Finset.Subset.rfl)
      (polyUniformPMF d B_u), _root_.PMF.bind_map]
    refine congrArg (_root_.PMF.bind _) (funext fun u_H => congrArg (_root_.PMF.bind _)
      (funext fun u_C => congrArg (_root_.PMF.bind _) (funext fun e_C =>
        congrArg (fun f => _root_.PMF.map f _) (funext fun e_H =>
          Prod.ext rfl (funext fun i => ?_)))))
    by_cases hi : i.val ∈ C
    · simp [hi]
    · simp only [hi, ↓reduceDIte, shamirRefreshShare0, shamirPartial, partialScaled, neg_one_smul,
        map_neg]
      abel
  rw [hreal, show multiShamirRefreshModQSimView hkn hnq η B_u B₀ cts S C L hCL =
    (multiShamirSim hkn hnq (-1) B_u cts (fun _ => 0) S_all C L hCL).bind post from rfl]
  exact CloseTo.bind_left
    (multiShamir_closeTo hkn hnq (-1) B_u s cts (fun _ => 0) (fun qIdx => -vs qIdx) B_v S_all
      C L hCL hL (fun qIdx => by simp [hphase qIdx]) (fun qIdx l => by simpa using hv qIdx l))
    post

/-! ### 5. Concrete Non-Degenerate, Boundary, and Over-Threshold Witnesses -/

private def sbnCoinVal (b : Bool) : ℤ := if b then 1 else -1

private noncomputable def sbnCoinPoly : PMF (Negacyclic ℤ 2) :=
  (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun l => sbnCoinVal (ω l)

private noncomputable def sbnCoinFam : PMF (Fin 3 → Negacyclic ℤ 2) :=
  (PMF.pi fun _ : Fin 3 × Fin 2 => PMF.uniformOfFintype Bool).map fun ω i =>
    Negacyclic.ofCoeffs fun l => sbnCoinVal (ω (i, l))

private theorem mem_support_sbnCoinPoly {e : Negacyclic ℤ 2} (he : e ∈ sbnCoinPoly.support)
    (l : Fin 2) : |e.coeffs l| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  cases h : ω l <;> simp [sbnCoinVal, h]

private theorem mem_support_sbnCoinFam {e : Fin 3 → Negacyclic ℤ 2} (he : e ∈ sbnCoinFam.support)
    (i : Fin 3) (l : Fin 2) : |(e i).coeffs l| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  cases h : ω (i, l) <;> simp [sbnCoinVal, h]

private theorem sbnSubgaussian_lt_one :
    Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((({0, 2} : Finset (Fin 3)).card * 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((({0, 2} : Finset (Fin 3)).card * 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have he8 : Real.exp (-8) ≤ 1 / 256 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h256 : (256 : ℝ) ≤ Real.exp 8 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2e 8
      rw [← Real.exp_natCast_mul] at hp
      norm_num at hp
      exact hp
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h256
  have hpos : (0 : ℝ) ≤ Real.exp (-8) := (Real.exp_pos _).le
  rw [← NNReal.coe_lt_coe, show -((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -8 by
      norm_num, show (({0, 2} : Finset (Fin 3)).card * 2 : ℕ) = 4 by decide]
  simp only [NNReal.coe_add, NNReal.coe_one, Nat.cast_ofNat,
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 * (2 * Real.exp (-8))),
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 4 * (2 * Real.exp (-8)))]
  linarith

-- W1a: `n = 3, k = 1, S = {0, 2}` (party `1` offline), `d = 2`, primes `q = 7001, Q = 10007`,
-- `t = 5`: strict `< 1` sub-Gaussian tail bounds for BFV, BGV, and CKKS (`Δ = 1000`).
private example :
    ∃ (hq : Fact (Nat.Prime 7001)) (hQ : Fact (Nat.Prime 10007)),
      let _ := hq
      let _ := hQ
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 7001 := by decide
      let hnQ : 3 < 10007 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let s : Negacyclic (ZMod 7001) 2 := Negacyclic.ofCoeffs ![7, 3]
      let s' : Negacyclic (ZMod 10007) 2 := Negacyclic.ofCoeffs ![11, 5]
      let r : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 4
      let sh' := shamirShare hkn hnQ (fun _ _ => 9) s'
      let a : Negacyclic (ZMod 7001) 2 := Negacyclic.ofCoeffs ![13, 2]
      let a' : Negacyclic (ZMod 10007) 2 := Negacyclic.ofCoeffs ![17, 6]
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 3]
      let v₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
      (shamirBfvRefreshDecodeErrorGame hkn hnq hcop r s S s' sh' a a' sbnCoinPoly sbnCoinFam
        sbnCoinFam m).succProbability < 1 ∧
      (shamirBgvRefreshDecodeErrorGame 1 hkn hnq hcop r s S s' sh' a a' sbnCoinPoly sbnCoinFam
        sbnCoinFam m).succProbability < 1 ∧
      (shamirCkksRefreshErrorGame (by decide) 1 hkn hnq r s S s' sh' a a' v₀ sbnCoinPoly
        sbnCoinFam sbnCoinFam 1000 0 (CKKS.embedInt (by decide) v₀ 0 / 1000)
        (3 / 100)).succProbability < 1 := by
  have hq : Fact (Nat.Prime 7001) := ⟨by norm_num⟩
  have hQ : Fact (Nat.Prime 10007) := ⟨by norm_num⟩
  let v₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
  have hs' := sum_lagrangeInt_smul_shamirShare (k := 1) (n := 3) (q := 10007) (by decide)
    (by decide) (fun _ _ => 9) (Negacyclic.ofCoeffs ![11, 5]) ({0, 2} : Finset (Fin 3)) (by decide)
  refine ⟨hq, hQ, ?_, ?_, ?_⟩
  · exact (succProbability_shamirBfvRefreshDecodeErrorGame_le_of_subgaussian
      (B_e := 3) (B₀ := 3) (B₁ := 3) (by decide) (by decide) (by decide) _ _ {0, 2} (by decide) _ _
      hs' _ _ (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal 1
      (fun _ => hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal 1
      (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal
      1 (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin) _ (fun _ => by decide)
      (fun _ => by decide)).trans_lt sbnSubgaussian_lt_one
  · exact (succProbability_shamirBgvRefreshDecodeErrorGame_le_of_subgaussian
      (B_e := 3) (B₀ := 3) (B₁ := 3) (by decide) (by decide) (by decide) _ _ {0, 2} (by decide) _ _
      hs' _ _ (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal 1
      (fun _ => hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal 1
      (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal
      1 (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin) _ (fun _ => by decide)
      (fun _ => by decide)).trans_lt sbnSubgaussian_lt_one
  · exact (succProbability_shamirCkksRefreshErrorGame_le_of_subgaussian (B_v₀ := 2) (B_e := 3)
      (B₀ := 3) (B₁ := 3) (by decide) (by decide) (by decide) _ _ {0, 2} (by decide) _ _ hs' _ _ v₀
      (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal 1
      (fun _ => hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal 1
      (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.uniformOfFintype Bool) sbnCoinVal
      1 (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin) 1000 0 (3 / 100) (by norm_num) 0 _
      (fun l => by fin_cases l <;> decide) (by
        rw [show ((1000 : ℝ) : ℂ) * (CKKS.embedInt (by decide) v₀ 0 / 1000) =
          CKKS.embedInt (by decide) v₀ 0 by
            push_cast
            field_simp]
        simp) (by decide) (by decide) (by norm_num)).trans_lt sbnSubgaussian_lt_one

-- W1b: Exact `= 1` shift failures for BFV, BGV, and CKKS at `n = 3, k = 1, S = {0, 2}, d = 2`,
-- primes `q = 7001, Q = 10007`, `t = 5`, with non-degenerate `±1` coin error laws (`B = 1`).
private example :
    ∃ (hq : Fact (Nat.Prime 7001)) (hQ : Fact (Nat.Prime 10007)),
      let _ := hq
      let _ := hQ
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 7001 := by decide
      let hnQ : 3 < 10007 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let s : Negacyclic (ZMod 7001) 2 := Negacyclic.ofCoeffs ![7, 3]
      let s' : Negacyclic (ZMod 10007) 2 := Negacyclic.ofCoeffs ![11, 5]
      let r : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 4
      let sh' := shamirShare hkn hnQ (fun _ _ => 9) s'
      let a : Negacyclic (ZMod 7001) 2 := Negacyclic.ofCoeffs ![13, 2]
      let a' : Negacyclic (ZMod 10007) 2 := Negacyclic.ofCoeffs ![17, 6]
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 3]
      let δm : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 0]
      let v₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
      (shamirBfvRefreshDecodeErrorGame hkn hnq hcop r s S s' sh' a a'
        (sbnCoinPoly.map (· + (BFV.delta 7001 5 : ℤ) • BFV.plainLift δm))
        sbnCoinFam sbnCoinFam m).succProbability = 1 ∧
      (shamirBgvRefreshDecodeErrorGame 1 hkn hnq hcop r s S s' sh' a a'
        (sbnCoinPoly.map (· + Negacyclic.ofCoeffs fun _ => ((7001 / 5 : ℕ) : ℤ)))
        sbnCoinFam sbnCoinFam m).succProbability = 1 ∧
      (shamirCkksRefreshErrorGame (by decide) 1 hkn hnq r s S s' sh' a a' v₀
        (sbnCoinPoly.map (· + (30 : ℤ) • (1 : Negacyclic ℤ 2)))
        sbnCoinFam sbnCoinFam 1000 0 (CKKS.embedInt (by decide) v₀ 0 / 1000)
        (5 / 1000)).succProbability = 1 := by
  have hq : Fact (Nat.Prime 7001) := ⟨by norm_num⟩
  have hQ : Fact (Nat.Prime 10007) := ⟨by norm_num⟩
  let v₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
  have hs' := sum_lagrangeInt_smul_shamirShare (k := 1) (n := 3) (q := 10007) (by decide)
    (by decide) (fun _ _ => 9) (Negacyclic.ofCoeffs ![11, 5]) ({0, 2} : Finset (Fin 3)) (by decide)
  refine ⟨hq, hQ, ?_, ?_, ?_⟩
  · exact succProbability_shamirBfvRefreshDecodeErrorGame_shift_eq_one
      (B_e := 1) (B₀ := 1) (B₁ := 1) (by decide) (by decide) (by decide) _ _ {0, 2} (by decide) _ _
      hs' _ _ _ _ _ (fun _ he => mem_support_sbnCoinPoly he)
      (fun _ h i _ => mem_support_sbnCoinFam h i) (fun _ h i _ => mem_support_sbnCoinFam h i) _
      (Negacyclic.ofCoeffs ![1, 0]) (by decide) (fun _ => by decide) (fun _ => by decide)
  · exact succProbability_shamirBgvRefreshDecodeErrorGame_shift_eq_one
      (B_e := 1) (B₀ := 1) (B₁ := 1) (by decide) (by decide) (by decide) (by decide) _ _ {0, 2}
      (by decide) _ _ hs' _ _ _ _ _ (fun _ he => mem_support_sbnCoinPoly he)
      (fun _ h i _ => mem_support_sbnCoinFam h i) (fun _ h i _ => mem_support_sbnCoinFam h i) _
      (by decide) (by decide)
  · exact succProbability_shamirCkksRefreshErrorGame_shift_eq_one (B_v₀ := 2) (B_e := 1) (K := 30)
      (B₀ := 1) (B₁ := 1) (by decide) (by decide) (by decide) _ _ {0, 2} (by decide) _ _ hs' _ _ v₀
      _ _ _ (fun _ he => mem_support_sbnCoinPoly he) (fun _ h i _ => mem_support_sbnCoinFam h i)
      (fun _ h i _ => mem_support_sbnCoinFam h i) 1000 0 (5 / 1000) (by norm_num) 0 _
      (fun l => by fin_cases l <;> decide) (by
        rw [show ((1000 : ℝ) : ℂ) * (CKKS.embedInt (by decide) v₀ 0 / 1000) =
          CKKS.embedInt (by decide) v₀ 0 by
            push_cast
            field_simp]
        simp) (by decide) (by decide) (by norm_num)

-- W2: `Q = 2` multi-query Shamir refresh simulation (`S = ![{0, 2}, {0, 1}]`, `C = L = {1}`,
-- `B_u = 1000`, `ε < 1`) plus universal `Q = 0` empty-query boundary (`dist = 0`).
private example :
    (∃ hq : Fact (Nat.Prime 7001),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 7001 := by decide
      let s : Negacyclic (ZMod 7001) 2 := Negacyclic.ofCoeffs ![7, 3]
      let a : Fin 2 → Negacyclic (ZMod 7001) 2 :=
        ![Negacyclic.ofCoeffs ![13, 2], Negacyclic.ofCoeffs ![5, 11]]
      let vs : Fin 2 → Negacyclic ℤ 2 :=
        ![Negacyclic.ofCoeffs ![3, -2], Negacyclic.ofCoeffs ![-5, 1]]
      let B_v : Fin 2 → ℕ := ![3, 5]
      let cts : Fin 2 → Ciphertext 2 7001 := fun qIdx => ⟨a qIdx, a qIdx * s + castPoly (vs qIdx)⟩
      let S : Fin 2 → Finset (Fin 3) := ![{0, 2}, {0, 1}]
      let S_all := Finset.univ.biUnion S
      let ε : ℝ≥0 := ∑ qIdx : Fin 2,
        ((((S_all \ {1}).card * 2 * Nat.factorial 3 ^ 2 * B_v qIdx : ℕ) : ℝ≥0) / (2 * 1000 + 1))
      ε < 1 ∧
      CloseTo (multiShamirRefreshModQRealView hkn hnq 5 1000 1 s cts S {1})
        (multiShamirRefreshModQSimView hkn hnq 5 1000 1 cts S {1} {1} (by decide)) ε) ∧
    (∀ {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q) (η B_u B₀ : ℕ)
        (s : Negacyclic (ZMod q) d) (cts : Fin 0 → Ciphertext d q)
        (S : Fin 0 → Finset (Fin n)) (C L : Finset (Fin n)) (hCL : C ⊆ L), L.card = k →
      CloseTo (multiShamirRefreshModQRealView hkn hnq η B_u B₀ s cts S C)
        (multiShamirRefreshModQSimView hkn hnq η B_u B₀ cts S C L hCL) 0) := by
  refine ⟨?_, fun hkn hnq η B_u B₀ s cts S C L hCL hL => by
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      multiShamirRefreshModQView_closeTo hkn hnq η B_u B₀ s cts Fin.elim0 Fin.elim0 S C L hCL hL
        (fun i => i.elim0) (fun i => i.elim0)⟩
  have hq : Fact (Nat.Prime 7001) := ⟨by norm_num⟩
  refine ⟨hq, ?_, ?_⟩
  · have hcard : ((Finset.univ.biUnion (![{0, 2}, {0, 1}] : Fin 2 → Finset (Fin 3))) \ {1}).card =
        2 := by decide
    simp only [Fin.sum_univ_two, hcard, Nat.factorial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · exact multiShamirRefreshModQView_closeTo (d := 2) (q := 7001) (k := 1) (n := 3) (Q := 2)
      (by decide) (by decide) 5 1000 1 _ _
      ![Negacyclic.ofCoeffs ![3, -2], Negacyclic.ofCoeffs ![-5, 1]] ![3, 5]
      ![{0, 2}, {0, 1}] {1} {1} (by decide) (by decide)
      (fun qIdx => add_sub_cancel_left _ _)
      (fun qIdx l => by fin_cases qIdx <;> fin_cases l <;> decide)

-- W3: Closed negative over-threshold corruption witness (`Q = 1`, `n = 3, k = 1, S = C = {0, 2}`,
-- `C.card = 2 > k`, `d = 1, q = 5`, `ct = ⟨1, 1⟩`, `s₁ = 1` vs `s₀ = 0`): exposed corrupt coins
-- `(u_i, e₀_i)` unmask the published mod-`q` shares `h₀_i` in `multiShamirRefreshModQRealView`
-- to yield exact `Game.advantage = 1`, directly witnessing `multiShamirRefreshModQView_closeTo`'s
-- `C.card ≤ k` threshold.
private example :
    ∃ hq : Fact (Nat.Prime 5),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 5 := by decide
      let S : Fin 1 → Finset (Fin 3) := fun _ => {0, 2}
      let cts : Fin 1 → Ciphertext 1 5 := fun _ => ⟨1, 1⟩
      let test : MultiShamirRefreshModQView 1 5 3 1 S {0, 2} → Bool := fun tr =>
        decide (shamirCombine {0, 2} (cts 0) (fun i =>
          if hi : i ∈ ({0, 2} : Finset (Fin 3)) then
            (tr.2 0).2 ⟨i, hi⟩ + castPoly ((tr.2 0).1 ⟨i, hi⟩).1 -
              castPoly ((1 : ℤ) • ((tr.2 0).1 ⟨i, hi⟩).2)
          else 0) = 0)
      Game.advantage
        ((multiShamirRefreshModQRealView hkn hnq 1 1 1 1 cts S {0, 2}).map test)
        ((multiShamirRefreshModQRealView hkn hnq 1 1 1 0 cts S {0, 2}).map test) = 1 := by
  have hq : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  dsimp only
  set S : Fin 1 → Finset (Fin 3) := fun _ => {0, 2}
  set cts : Fin 1 → Ciphertext 1 5 := fun _ => ⟨1, 1⟩
  set test : MultiShamirRefreshModQView 1 5 3 1 S {0, 2} → Bool := fun tr =>
    decide (shamirCombine {0, 2} (cts 0) (fun i =>
      if hi : i ∈ ({0, 2} : Finset (Fin 3)) then
        (tr.2 0).2 ⟨i, hi⟩ + castPoly ((tr.2 0).1 ⟨i, hi⟩).1 -
          castPoly ((1 : ℤ) • ((tr.2 0).1 ⟨i, hi⟩).2)
      else 0) = 0)
  have hmap (s : Negacyclic (ZMod 5) 1) :
      (multiShamirRefreshModQRealView (k := 1) (n := 3) (by decide) (by decide) 1 1 1 s cts S
        {0, 2}).map test =
      PMF.pure (decide (((Nat.factorial 3 ^ 2 : ℕ) : ZMod 5) • (cts 0).phase s = 0)) := by
    rw [multiShamirRefreshModQRealView, _root_.PMF.map_bind]
    refine (congrArg _ (funext fun r => ?_)).trans (_root_.PMF.bind_const _ _)
    rw [_root_.PMF.map_comp]
    dsimp only [PMF.piFin]
    rw [_root_.PMF.map_bind]
    simp_rw [_root_.PMF.pure_map]
    rw [_root_.PMF.bind_bind]
    refine (congrArg _ (funext fun u_H => ?_)).trans (_root_.PMF.bind_const _ _)
    rw [_root_.PMF.bind_bind]
    refine (congrArg _ (funext fun u_C => ?_)).trans (_root_.PMF.bind_const _ _)
    rw [_root_.PMF.bind_bind]
    refine (congrArg _ (funext fun e_C => ?_)).trans (_root_.PMF.bind_const _ _)
    rw [_root_.PMF.bind_map]
    refine (congrArg (_root_.PMF.bind _) (funext fun e_H => ?_)).trans (_root_.PMF.bind_const _ _)
    have hcomb := shamirCombine_scaled_eq (1 : ℤ) (by decide : 1 < 3) (by decide : 3 < 5) r s
      {0, 2} (by decide) (cts 0) (fun _ => 0)
    have hsum : ∑ i ∈ ({0, 2} : Finset (Fin 3)), (ThresholdRSA.lagrangeInt 3 {0, 2} i : ZMod 5) •
          (if hi : i ∈ ({0, 2} : Finset (Fin 3)) then
            (if hi' : i ∈ ({0, 2} : Finset (Fin 3)) then
              shamirRefreshShare0 3 1 (cts 0) (shamirShare (by decide) (by decide) r s i)
                (u_C ⟨i, hi'⟩) (e_C ⟨i, hi'⟩)
             else shamirRefreshShare0 3 1 (cts 0) (shamirShare (by decide) (by decide) r s i)
               (u_H ⟨i, Finset.mem_sdiff.mpr ⟨hi, hi'⟩⟩)
               (e_H ⟨i, Finset.mem_sdiff.mpr ⟨hi, hi'⟩⟩)) +
            castPoly (u_C ⟨i, hi⟩) - castPoly ((1 : ℤ) • e_C ⟨i, hi⟩)
          else 0) =
        ∑ i ∈ ({0, 2} : Finset (Fin 3)), (ThresholdRSA.lagrangeInt 3 {0, 2} i : ZMod 5) •
          shamirPartial 3 (1 : ℤ) (cts 0) (shamirShare (by decide) (by decide) r s i) 0 :=
      Finset.sum_congr rfl fun i hi => congrArg _ (by
        simp only [hi, ↓reduceDIte, shamirRefreshShare0, shamirPartial, partialScaled,
          Nat.cast_one, map_zero, smul_zero, add_zero, sub_add_cancel, add_sub_cancel_right])
    simp only [Function.comp_apply, Fin.cons_zero, test, shamirCombine, combine, hsum]
    simpa only [shamirCombine, combine, map_zero, smul_zero, Finset.sum_const_zero, sub_zero] using
      congrArg (fun x => PMF.pure (decide (x = 0))) hcomb
  have h1 : ((Nat.factorial 3 ^ 2 : ℕ) : ZMod 5) • (cts 0).phase 1 = 0 := by
    simp [Ciphertext.phase, cts]
  have h0 : ((Nat.factorial 3 ^ 2 : ℕ) : ZMod 5) • (cts 0).phase 0 ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Negacyclic (ZMod 5) 1 => p.coeffs 0) h
    simp only [Ciphertext.phase, cts, mul_zero, sub_zero, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, Negacyclic.coeffs_one, Fin.val_zero, ↓reduceIte, mul_one,
      Negacyclic.coeffs_zero, Pi.zero_apply, Nat.factorial] at hc
    exact one_ne_zero (by exact hc : (1 : ZMod 5) = 0)
  rw [hmap 1, hmap 0, decide_eq_true h1, decide_eq_false h0]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.ThresholdFHE
