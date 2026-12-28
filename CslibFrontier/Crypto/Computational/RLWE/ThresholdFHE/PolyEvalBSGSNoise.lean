/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.PolyEvalBSGS
public import CslibFrontier.Crypto.Computational.RLWE.BGV.PolyEvalBSGS
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.BGV.PolyEvalBSGSNoise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Bounds for Collective-RKG BSGS Evaluation

Probabilistic decoding-error games, reusable collective-RKG key-law peeling, generic tail-union
bounds, independent sub-Gaussian `ℓ_∞` specializations, and exact `= 1` input-noise-shift failure
theorems for 1-round collective public-key generation (`ThresholdFHE.collectivePK`), 2-round
collective relinearization-key generation (`ThresholdFHE.rkgRound1Share` and
`ThresholdFHE.rkgRound2Share`), homomorphic baby-step/giant-step (BSGS) polynomial evaluation
(`BGV.bgvPolyEvalBSGS` and `BFV.bfvPolyEvalBSGS`), and 1-round additive `n`-of-`n` threshold
decryption (`ThresholdFHE.bgvDecrypt` and `ThresholdFHE.bfvDecrypt`). Background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [Brakerski2012],
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [PatersonStockmeyer1973],
[Hoeffding1963], [Vershynin2018].

1. **Bundled collective-RKG laws and peeling bridge (`CollectiveRkgNoiseLaws`,
   `collectiveRkgKeyLaw`, `toOuterMeasure_collectiveRkgKeyLaw_bind_le`)**: packages the seven
   collective public-key and 2-round RKG randomness/error laws into a named structure, samples the
   real `collectivePK` + `rkgRound1Share` + `rkgRound2Share` key parameterized by noise scale `η`
   (`η = t` for BGV, `η = 1` for BFV), and proves a reusable `PMF.bind` outer-measure tail peel
   handling `n = 0 ∨ ℓ = 0 ∨ d = 0` and `B_s = 0` via `ThresholdFHE.toOuterMeasure_bind_tail_le` and
   `ThresholdFHE.toOuterMeasure_guard_bind_le`.
2. **BGV collective-RKG BSGS game (`thresholdRkgBgvPolyEvalBSGSDecodeErrorGame`)**: fails closed
   (`PMF.pure true`) when `t ≤ 1 ∨ ¬ Nat.Coprime t q`; otherwise samples `s ← sLaw`, samples `rlk`
   from `collectiveRkgKeyLaw t b s rkgLaws` only when `2 < k ∨ (0 < k ∧ 0 < r)`, samples uniform
   mask `a`, input error `e_in ← inErrLaw`, and partial-decryption smudging errors
   `e_sm ← smErrLaw`,
   evaluates `BGV.bgvPolyEvalBSGS` on `BGV.encrypt t (castPoly (∑ i, s i)) a e_in m`, and checks
   whether `bgvDecrypt` disagrees with `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m`.
   Provides `_of_not_coprime_or_le_one`, `_le`, `_le_of_subgaussian`, and `_shift_eq_one`.
3. **BFV collective-RKG BSGS game (`thresholdRkgBfvPolyEvalBSGSDecodeErrorGame`)**: under
   `[NeZero q]`, samples `rlk` from `collectiveRkgKeyLaw 1 b s rkgLaws` only when
   `2 < k ∨ (0 < k ∧ 0 < r)`, evaluates `BFV.bfvPolyEvalBSGS` on
   `BFV.encrypt t (castPoly (∑ i, s i)) a e_in m`, and checks whether `bfvDecrypt` disagrees with
   `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m`. Provides `_le`, `_le_of_subgaussian`, and
   `_shift_eq_one` (shifting `inErrLaw` by `(BFV.delta q t : ℤ) • BFV.plainLift δm` and tracking
   `B_in + q % t` without requiring `t ∣ q`).

## Scope

* **Model and privacy boundaries**: probabilistic correctness only (no computational RLWE security,
  active/malicious corruption, or adaptive-corruption claim). `ThresholdFHE.isKSK_rkg` requires
  per-share integer bounds `|(s i).coeffs idx| ≤ B_s`, so these games do not model uniform
  `ZMod q` additive shares. No asymptotic runtime or circuit-size certificate is claimed.
* **BGV modulus coprimality**: BGV (`η = t`) requires `1 < t` and `Nat.Coprime t q`; the game
  returns `PMF.pure true` (`succProbability = 1`) whenever `t ≤ 1 ∨ ¬ Nat.Coprime t q` (mirroring
  `CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGSNoise.lean`). The BGV `_shift_eq_one`
  theorem therefore guards its active hypotheses on `1 < t → Nat.Coprime t q →`, keeping `hdec`
  unconditional so `NeZero q` stays derived locally.
* **Degenerate boundary guards**:
  - `d = 0` (and `t = 1` on BFV) makes `Negacyclic (ZMod t) d` subsingleton, collapsing the upper
    bounds to `0` unconditionally (under `1 < t` and `Nat.Coprime t q` on BGV).
  - `hq_decomp` is guarded on `2 < k ∨ (0 < k ∧ 0 < r) →`, inheriting its guard from
    `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/PolyEvalBSGS.lean` because
    `BGV.bgvPolyEvalBSGS` and `BFV.bfvPolyEvalBSGS` are non-exposed `module` definitions.
  - `inErrLaw` tails are guarded on `1 < k * 2 ^ r →`; `smErrLaw` tails are guarded on `n ≠ 0 →`;
    `hdec` is guarded on `k ≠ 0 ∨ n ≠ 0 →` (at `k = 0 ∧ n = 0`, decryption returns `0` with no
    noise budget).
  - `sLaw`, `ePkLaw`, `rLaw`, and `e₃Law` tails are guarded on
    `(2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →` (on BFV at `ℓ = 0, n ≠ 0, t ≥ 2`, `hq_decomp`
    forces `q = 1`, contradicting `hdec`); `uLaw`, `e₀Law`, `e₁Law`, and `e₂Law` tails are
    additionally guarded on `B_s ≠ 0 →`, since `B_s = 0` forces `S = 0` and annihilates Round 1
    and `e₂ * S`.
  - `[NeZero q]` is kept on both games and on theorems with guarded `hdec`, and derived locally
    from unconditional `hdec` on both `_shift_eq_one` theorems.
* **Total-division convention**: sub-Gaussian theorems impose no positivity hypothesis on any
  variance proxy `σ_* : ℝ≥0`; at `σ = 0`, Lean's division yields `-t ^ 2 / 0 = 0`, reducing each
  per-coordinate tail to `2 * Real.exp 0 = 2`.
* **Relation to sibling modules**: composes
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean`,
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean`,
  `CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGS.lean`, and
  `CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGS.lean`, reusing
  `RLWE.toOuterMeasure_polyOfCoeffLaw_le`, `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`,
  `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le`, `ThresholdFHE.toOuterMeasure_bind_tail_le`,
  `ThresholdFHE.toOuterMeasure_guard_bind_le`, `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp`,
  and `ThresholdFHE.toOuterMeasure_shift_le_zero` directly.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.CollectiveRkgNoiseLaws`: named bundle of the seven collective
  public-key and 2-round RKG randomness/error `PMF` laws.
* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveRkgKeyLaw`: `PMF` sampling a collective relinearization
  key from 1-round `collectivePK` and 2-round `rkgRound1Share` / `rkgRound2Share`.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdRkgBgvPolyEvalBSGSDecodeErrorGame`: probabilistic
  decoding-error game for collective-RKG BGV BSGS evaluation.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdRkgBfvPolyEvalBSGSDecodeErrorGame`: probabilistic
  decoding-error game for collective-RKG BFV BSGS evaluation.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_collectiveRkgKeyLaw_bind_le`:
  reusable outer-measure tail-peel bridge for `collectiveRkgKeyLaw`.
* `succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_of_not_coprime_or_le_one`:
  exact `= 1` rejection for invalid BGV moduli (`t ≤ 1 ∨ ¬ Nat.Coprime t q`).
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le`:
  generic tail-union bound for collective-RKG BGV BSGS evaluation.
* `ThresholdFHE.succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian specialization for collective-RKG BGV BSGS evaluation.
* `ThresholdFHE.succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_shift_eq_one`:
  exact `= 1` failure probability under a BGV re-encrypting input-noise shift.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le`:
  generic tail-union bound for collective-RKG BFV BSGS evaluation.
* `ThresholdFHE.succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian specialization for collective-RKG BFV BSGS evaluation.
* `ThresholdFHE.succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_shift_eq_one`:
  exact `= 1` failure probability under a BFV plaintext-scaling input-noise shift.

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
* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012, LNCS 7417, pp. 868–886, Springer, 2012.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM Journal on Computing 2(1), pp. 60–66,
  1973.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.BSGS Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Bundled Collective-RKG Laws and Peeling Bridge -/

/-- Named bundle of the seven randomness and error `PMF` laws used by 1-round collective
public-key generation (`ePkLaw`) and 2-round collective relinearization-key generation (`uLaw`,
`e₀Law`, `e₁Law`, `rLaw`, `e₂Law`, `e₃Law`). -/
structure CollectiveRkgNoiseLaws (d ℓ n : ℕ) where
  /-- Per-party public-key error vector law. -/
  ePkLaw : PMF (Fin n → Negacyclic ℤ d)
  /-- Round-1 ephemeral secret matrix law. -/
  uLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)
  /-- Round-1 first error matrix law. -/
  e₀Law : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)
  /-- Round-1 second error matrix law. -/
  e₁Law : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)
  /-- Round-2 ephemeral secret matrix law. -/
  rLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)
  /-- Round-2 first error matrix law. -/
  e₂Law : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)
  /-- Round-2 second error matrix law. -/
  e₃Law : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)

/-- Samples a collective relinearization key from 1-round `collectivePK` and 2-round
`rkgRound1Share` / `rkgRound2Share` at noise scale `η` (`η = t` for BGV, `η = 1` for BFV) under
fixed integer secret shares `s`. -/
@[expose] noncomputable def collectiveRkgKeyLaw {d q ℓ n : ℕ} [NeZero q]
    (η b : ℕ) (s : Fin n → Negacyclic ℤ d)
    (rkgLaws : CollectiveRkgNoiseLaws d ℓ n) : PMF (KeySwitchKey d q ℓ) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_pk =>
  rkgLaws.ePkLaw.bind fun e_pk =>
  rkgLaws.uLaw.bind fun u =>
  rkgLaws.e₀Law.bind fun e₀ =>
  rkgLaws.e₁Law.bind fun e₁ =>
  rkgLaws.rLaw.bind fun r =>
  rkgLaws.e₂Law.bind fun e₂ =>
  rkgLaws.e₃Law.bind fun e₃ =>
  let pk := collectivePK a_pk fun i =>
    PublicKey.keyGenDet η (castPoly (s i)) a_pk (castPoly (e_pk i))
  let h0 := sumKeySwitchKeys fun i =>
    rkgRound1Share η b pk (castPoly (s i))
      (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
  PMF.pure (sumKeySwitchKeys fun i =>
    rkgRound2Share η pk h0 (castPoly (s i))
      (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j)))

/-- Reusable outer-measure tail-peel bridge for `collectiveRkgKeyLaw`: handles
`n = 0 ∨ ℓ = 0 ∨ d = 0` (charging zero key tails) and `B_s = 0` (dropping
`δ_u, δ_e₀, δ_e₁, δ_e₂`), delivering an `IsKSK` witness bounded by `rkgNoiseBound`. -/
theorem toOuterMeasure_collectiveRkgKeyLaw_bind_le
    {d q ℓ n B_s B_pk B_u B_e1 B_r B_e2 : ℕ} [NeZero q] {β : Type*}
    (η b : ℕ) (s : Fin n → Negacyclic ℤ d) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (cont : KeySwitchKey d q ℓ → PMF β) (ev : Set β)
    (δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ err_tail : ℝ≥0)
    (hs : ℓ ≠ 0 → ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hcont : ∀ rlk,
      (∃ err : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly (∑ i, s i)) (castPoly (∑ i, s i) ^ 2) rlk (fun j => (η : ℤ) • err j) ∧
        ∀ j idx, |(err j).coeffs idx| ≤
          (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2 : ℤ)) →
      (cont rlk).toOuterMeasure ev ≤ err_tail) :
    ((collectiveRkgKeyLaw η b s rkgLaws).bind cont).toOuterMeasure ev ≤
      ((if n = 0 ∨ ℓ = 0 ∨ d = 0 then 0 else δ_pk + δ_r + δ_e₃) +
        (if n = 0 ∨ ℓ = 0 ∨ d = 0 ∨ B_s = 0 then 0 else δ_u + δ_e₀ + δ_e₁ + δ_e₂) +
        err_tail : ℝ≥0) := by
  simp only [collectiveRkgKeyLaw, PMF.bind_bind, PMF.pure_bind]
  by_cases h0 : n = 0 ∨ ℓ = 0 ∨ d = 0
  · rw [ite_eq_left h0, ite_eq_left (by rcases h0 with rfl | rfl | rfl <;> simp),
      zero_add, zero_add]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      hcont _ ?_
    rcases h0 with rfl | rfl | rfl
    · exact ⟨0, fun j => by simp [sumKeySwitchKeys, Ciphertext.phase], fun _ _ => by simp⟩
    · exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
    · exact ⟨0, fun _ => Negacyclic.ext (funext fun idx => idx.elim0), fun _ idx => idx.elim0⟩
  · have ⟨hn, hℓ, hd⟩ : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 :=
      ⟨fun h => h0 (.inl h), fun h => h0 (.inr (.inl h)), fun h => h0 (.inr (.inr h))⟩
    refine (PMF.toOuterMeasure_bind_le _ _ _ fun a_pk =>
      toOuterMeasure_bind_tail_le rkgLaws.ePkLaw _ _ ev (hepk ⟨hn, hℓ, hd⟩) fun e_pk hepk' =>
      toOuterMeasure_guard_bind_le rkgLaws.uLaw _ (B_s = 0) _ δ_u _ ev
        (fun hb => hu ⟨hn, hℓ, hd, hb⟩) fun u hu' =>
      toOuterMeasure_guard_bind_le rkgLaws.e₀Law _ (B_s = 0) _ δ_e₀ _ ev
        (fun hb => he₀ ⟨hn, hℓ, hd, hb⟩) fun e₀ he₀' =>
      toOuterMeasure_guard_bind_le rkgLaws.e₁Law _ (B_s = 0) _ δ_e₁ _ ev
        (fun hb => he₁ ⟨hn, hℓ, hd, hb⟩) fun e₁ he₁' =>
      toOuterMeasure_bind_tail_le rkgLaws.rLaw _ _ ev (hr ⟨hn, hℓ, hd⟩) fun r hr' =>
      toOuterMeasure_guard_bind_le rkgLaws.e₂Law _ (B_s = 0) _ δ_e₂ _ ev
        (fun hb => he₂ ⟨hn, hℓ, hd, hb⟩) fun e₂ he₂' =>
      toOuterMeasure_bind_tail_le rkgLaws.e₃Law _ _ ev (he₃ ⟨hn, hℓ, hd⟩) fun e₃ he₃' =>
        hcont _ (by
          have hpkEq : (collectivePK a_pk fun i =>
              PublicKey.keyGenDet η (castPoly (s i)) a_pk (castPoly (e_pk i))) =
              PublicKey.keyGenDet η (castPoly (∑ i, s i)) a_pk (castPoly (∑ i, e_pk i)) := by
            simpa only [map_sum] using collectivePK_eq_keyGenDet η a_pk
              (fun i => castPoly (s i)) (fun i => castPoly (e_pk i)) _ (fun _ => rfl)
          have hepkSum : ∀ idx, |(∑ i, e_pk i).coeffs idx| ≤ ((n * B_pk : ℕ) : ℤ) := fun idx =>
            (Negacyclic.abs_sum_coeffs_le Finset.univ e_pk idx
              (fun i _ => hepk' i idx)).trans_eq (by simp)
          rcases eq_or_ne B_s 0 with rfl | hb
          · have hS : ∑ i : Fin n, s i = 0 := Finset.sum_eq_zero fun i _ =>
              Negacyclic.ext (funext fun idx => by
                simpa [Negacyclic.coeffs_zero] using hs hℓ i idx)
            simpa only [rkgNoiseBound, mul_zero, zero_mul, zero_add] using
              isKSK_rkg_of_zero_secret η b _ a_pk s (∑ i, e_pk i) u e₀ e₁ r e₂ e₃ hpkEq
                hS hepkSum hr' he₃'
          · exact isKSK_rkg η b _ a_pk s (∑ i, e_pk i) u e₀ e₁ r e₂ e₃ hpkEq (hs hℓ) hepkSum
              (hu' hb) (he₀' hb) (he₁' hb) hr' (he₂' hb) he₃')).trans_eq ?_
    congr 1
    by_cases hb : B_s = 0 <;>
      simp only [hn, hℓ, hd, hb, or_self, or_true, ↓reduceIte, add_zero, zero_add] <;> ac_rfl

/-! ### 2. Shared Inner Peeling Helpers -/

private theorem toOuterMeasure_bsgs_inner_le {d q n B_in B_sm : ℕ} [NeZero q]
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (skipIn : Prop) [Decidable skipIn] (shift : Negacyclic ℤ d)
    (δ_in δ_sm : ℝ≥0) (ev : Set Bool) (pred : Negacyclic (ZMod q) d → Negacyclic ℤ d →
      (Fin n → Negacyclic ℤ d) → Bool)
    (hin : ¬ skipIn →
      inErrLaw.toOuterMeasure {e | ¬ ∀ idx, |(e - shift).coeffs idx| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsm : n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hclean : ∀ a e_in e_sm, (¬ skipIn → ∀ idx, |(e_in - shift).coeffs idx| ≤ (B_in : ℤ)) →
      (∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ)) → pred a e_in e_sm ∉ ev) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      inErrLaw.bind fun e_in =>
        smErrLaw.bind fun e_sm => PMF.pure (pred a e_in e_sm)).toOuterMeasure ev ≤
      (((if skipIn then 0 else δ_in) + (if n = 0 then 0 else δ_sm) : ℝ≥0) : ℝ≥0∞) := by
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    toOuterMeasure_guard_bind_le inErrLaw _ skipIn _ δ_in _ ev hin fun e_in he_in => ?_
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte]
    exact (PMF.toOuterMeasure_bind_le smErrLaw _ _ fun e_sm => by
      rw [PMF.toOuterMeasure_pure_apply,
        ite_eq_right (hclean a e_in e_sm he_in fun i => i.elim0)]
      exact le_rfl)
  · rw [ite_eq_right hn]
    exact (toOuterMeasure_bind_tail_le smErrLaw _ _ ev (hsm hn) fun e_sm he_sm => by
      rw [PMF.toOuterMeasure_pure_apply,
        ite_eq_right (hclean a e_in e_sm he_in he_sm)]
      exact le_rfl).trans_eq (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (add_zero _))

private theorem toOuterMeasure_rkgCond_bind_le {d q ℓ n B_s B_pk B_u B_e1 B_r B_e2 : ℕ} [NeZero q]
    (hd : d ≠ 0) (η b k r : ℕ) (sLaw : PMF (Fin n → Negacyclic ℤ d))
    (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (cont : (Fin n → Negacyclic ℤ d) → KeySwitchKey d q ℓ → PMF Bool) (ev : Set Bool)
    (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ err_tail : ℝ≥0)
    (hs : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hcont : ∀ s rlk,
      (2 < k ∨ (0 < k ∧ 0 < r) → ∃ err : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly (∑ i, s i)) (castPoly (∑ i, s i) ^ 2) rlk (fun j => (η : ℤ) • err j) ∧
        ∀ j idx, |(err j).coeffs idx| ≤
          (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2 : ℤ)) →
      (2 < k ∨ (0 < k ∧ 0 < r) → n ≠ 0 ∧ ℓ ≠ 0 → ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)) →
      (cont s rlk).toOuterMeasure ev ≤ err_tail) :
    (sLaw.bind fun s =>
      (if 2 < k ∨ (0 < k ∧ 0 < r) then collectiveRkgKeyLaw η b s rkgLaws
       else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind (cont s)).toOuterMeasure ev ≤
      (((if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) + err_tail : ℝ≥0) : ℝ≥0∞) := by
  by_cases hmul : 2 < k ∨ (0 < k ∧ 0 < r)
  · by_cases h0 : n = 0 ∨ ℓ = 0
    · simp only [hmul, ↓reduceIte, true_and,
        show ¬ (n ≠ 0 ∧ ℓ ≠ 0) by rcases h0 with rfl | rfl <;> simp,
        show ¬ (n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0) by rcases h0 with rfl | rfl <;> simp, zero_add]
      exact PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
        (toOuterMeasure_collectiveRkgKeyLaw_bind_le η b s rkgLaws (cont s) ev
          δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ err_tail
          (fun h => by
            rcases h0 with rfl | rfl
            · exact fun i => i.elim0
            · exact absurd rfl h)
          (fun h => absurd h (by rcases h0 with rfl | rfl <;> simp))
          (fun h => absurd h (by rcases h0 with rfl | rfl <;> simp))
          (fun h => absurd h (by rcases h0 with rfl | rfl <;> simp))
          (fun h => absurd h (by rcases h0 with rfl | rfl <;> simp))
          (fun h => absurd h (by rcases h0 with rfl | rfl <;> simp))
          (fun h => absurd h (by rcases h0 with rfl | rfl <;> simp))
          (fun h => absurd h (by rcases h0 with rfl | rfl <;> simp))
          fun rlk hex => hcont s rlk (fun _ => hex)
            (fun _ h => absurd h (by rcases h0 with rfl | rfl <;> simp))).trans_eq
          (by
            rcases h0 with rfl | rfl <;> simp)
    · have hne := not_or.mp h0
      refine (toOuterMeasure_bind_tail_le sLaw _ _ ev (hs ⟨hmul, hne⟩) fun s hs' => by
        simp only [hmul, ↓reduceIte]
        exact toOuterMeasure_collectiveRkgKeyLaw_bind_le η b s rkgLaws (cont s) ev
          δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ err_tail (fun _ => hs')
          (fun _ => hepk ⟨hmul, hne⟩) (fun ⟨_, _, _, hb⟩ => hu ⟨hmul, hne.1, hne.2, hb⟩)
          (fun ⟨_, _, _, hb⟩ => he₀ ⟨hmul, hne.1, hne.2, hb⟩)
          (fun ⟨_, _, _, hb⟩ => he₁ ⟨hmul, hne.1, hne.2, hb⟩)
          (fun _ => hr ⟨hmul, hne⟩) (fun ⟨_, _, _, hb⟩ => he₂ ⟨hmul, hne.1, hne.2, hb⟩)
          (fun _ => he₃ ⟨hmul, hne⟩)
          fun rlk hex => hcont s rlk (fun _ => hex) (fun _ _ => hs')).trans_eq ?_
      congr 1
      by_cases hb : B_s = 0 <;>
        simp only [hmul, hne.1, hne.2, hd, hb, ne_eq, not_true_eq_false, not_false_eq_true,
          or_self, or_true, true_and, and_false, ↓reduceIte, add_zero] <;> ac_rfl
  · simp only [hmul, false_and, ↓reduceIte, zero_add, PMF.pure_bind]
    exact PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
      hcont s _ (fun h => absurd h hmul) (fun h => absurd h hmul)

/-! ### 3. BGV Collective-RKG BSGS Game and Theorems -/

/-- Probabilistic decoding-error game for 1-round `collectivePK` + 2-round collective `RKG` +
`BGV.bgvPolyEvalBSGS` + 1-round additive `n`-of-`n` `bgvDecrypt`: fails closed (`PMF.pure true`)
when `t ≤ 1 ∨ ¬ Nat.Coprime t q`, and skips RKG sampling when `¬ (2 < k ∨ (0 < k ∧ 0 < r))`. -/
@[expose] noncomputable def thresholdRkgBgvPolyEvalBSGSDecodeErrorGame
    {d t q ℓ n : ℕ} [NeZero q] (b k r : ℕ) (f : Polynomial ℤ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  if t ≤ 1 ∨ ¬ Nat.Coprime t q then
    PMF.pure true
  else
    sLaw.bind fun s =>
    (if 2 < k ∨ (0 < k ∧ 0 < r) then
      collectiveRkgKeyLaw t b s rkgLaws
    else
      PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
    inErrLaw.bind fun e_in =>
    smErrLaw.bind fun e_sm =>
    let ctIn := BGV.encrypt t (castPoly (∑ i, s i)) a e_in m
    let ctOut := BGV.bgvPolyEvalBSGS b ℓ rlk k r f.coeff ctIn
    PMF.pure (decide (bgvDecrypt t Finset.univ ctOut
      (fun i => bgvPartial t ctOut (castPoly (s i)) (e_sm i)) ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m))

/-- Rejects invalid BGV modulus regimes (`t ≤ 1 ∨ ¬ Nat.Coprime t q`) with exact probability `1`. -/
theorem succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_of_not_coprime_or_le_one
    {d t q ℓ n : ℕ} [NeZero q] (b k r : ℕ) (hbad : t ≤ 1 ∨ ¬ Nat.Coprime t q)
    (f : Polynomial ℤ) (sLaw : PMF (Fin n → Negacyclic ℤ d))
    (rkgLaws : CollectiveRkgNoiseLaws d ℓ n) (inErrLaw : PMF (Negacyclic ℤ d))
    (smErrLaw : PMF (Fin n → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) :
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := q) b k r f sLaw rkgLaws inErrLaw smErrLaw
      m).succProbability = 1 := by
  rw [thresholdRkgBgvPolyEvalBSGSDecodeErrorGame, ite_eq_left hbad, Game.succProbability_pure_true]

private theorem polyFam_tail {n d : ℕ} {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Fin n × Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ p, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ p).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω i =>
      Negacyclic.ofCoeffs fun j => val (ω (i, j))).toOuterMeasure
        {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B : ℤ)} ≤
      Real.toNNReal (((n * d : ℕ) : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2)))) :=
  by simpa only [Fintype.card_fin] using toOuterMeasure_polyFamilyOfCoeffLaw_le μ val σ B hsub

private theorem polyMat_tail {n ℓ d : ℕ} {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : (Fin n × Fin ℓ) × Fin d → PMF Ω) (val : Ω → ℤ)
    (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ p, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ p).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω i j =>
      Negacyclic.ofCoeffs fun p => val (ω ((i, j), p))).toOuterMeasure
        {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B : ℤ)} ≤
      Real.toNNReal
        (((n * ℓ * d : ℕ) : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2)))) :=
  by simpa only [Fintype.card_fin] using toOuterMeasure_polyMatrixOfCoeffLaw_le μ val σ B hsub

private theorem toOuterMeasure_thresholdRkgBgv_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [NeZero q]
    (hd : d ≠ 0) (ht : 1 < t) (hcop : Nat.Coprime t q) (b k r : ℕ) (f : Polynomial ℤ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (m m' : Negacyclic (ZMod t) d) (δ_e : Negacyclic ℤ d)
    (hshift : castPoly (q := q) ((t : ℤ) • δ_e) =
      castPoly (centerLiftPoly m' - centerLiftPoly m))
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : k ≠ 0 ∨ n ≠ 0 → 2 * (BGV.bgvPolyEvalBSGSNoise d t b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (t / 2 + t * B_in) k r f.coeff +
      n * t * B_sm) < q)
    (ev : Set Bool) (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm : ℝ≥0)
    (hs : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hin : 1 < k * 2 ^ r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ idx, |(e - δ_e).coeffs idx| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsm : n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hev : decide (f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m' ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m) ∉ ev) :
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := q) b k r f sLaw rkgLaws inErrLaw smErrLaw
      m).toOuterMeasure ev ≤
      (((if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        (if 1 < k * 2 ^ r then δ_in else 0) + (if n = 0 then 0 else δ_sm) : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero t := ⟨by omega⟩
  have hguard : ¬ (t ≤ 1 ∨ ¬ Nat.Coprime t q) := fun h => h.elim (by omega) fun hc => hc hcop
  rw [thresholdRkgBgvPolyEvalBSGSDecodeErrorGame, ite_eq_right hguard]
  refine (toOuterMeasure_rkgCond_bind_le hd t b k r sLaw rkgLaws _ ev
    δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃
    ((if 1 < k * 2 ^ r then δ_in else 0) + (if n = 0 then 0 else δ_sm))
    hs hepk hu he₀ he₁ hr he₂ he₃ fun s rlk hrlk _ => ?_).trans_eq
    (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (by simp only [add_assoc]))
  refine (toOuterMeasure_bsgs_inner_le (q := q) inErrLaw smErrLaw (¬ 1 < k * 2 ^ r) δ_e δ_in δ_sm
    ev _ (fun h => hin (not_not.mp h)) hsm (fun a e_in e_sm he_in he_sm => ?_)).trans_eq
    (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (by by_cases h1 : 1 < k * 2 ^ r <;> simp [h1]))
  have hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      (BGV.encrypt t (castPoly (∑ i, s i)) a e_in m).phase (castPoly (∑ i, s i)) =
        castPoly v_in ∧ castPoly (q := t) v_in = m' ∧
      ∀ idx : Fin d, |v_in.coeffs idx| ≤ (t / 2 + t * B_in : ℕ) := fun h1 => by
    refine ⟨centerLiftPoly m' + (t : ℤ) • (e_in - δ_e), ?_,
      by rw [map_add, castPoly_centerLiftPoly, zsmul_eq_mul, map_mul, map_intCast, Int.cast_natCast,
        ← map_natCast (algebraMap (ZMod t) (Negacyclic (ZMod t) d)), ZMod.natCast_self, map_zero,
        zero_mul, add_zero],
      BGV.abs_encrypt_phase_le m' (he_in (not_not.mpr h1))⟩
    simp only [BGV.phase_encrypt, map_add, map_sub, smul_sub, hshift]
    abel
  let ctOut := BGV.bgvPolyEvalBSGS b ℓ rlk k r f.coeff
    (BGV.encrypt t (castPoly (∑ i, s i)) a e_in m)
  have hok : bgvDecrypt t Finset.univ ctOut
      (fun i => bgvPartial t ctOut (castPoly (s i)) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m' := by
    by_cases hkn : k = 0 ∧ n = 0
    · rcases hkn with ⟨rfl, rfl⟩
      rw [show ctOut = 0 from BGV.bgvPolyEvalBSGS_zero ..,
        show f = 0 from
          AddMonoidAlgebra.ext (Finsupp.ext fun i => by simpa using hsupp i (by simp)),
        Polynomial.eval₂_zero, bgvDecrypt, combine, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, BGV.decrypt, Ciphertext.phase]
      ext i
      simp [Negacyclic.coeffs_mapPoly, coeffs_centerLiftPoly]
    · have hkn' : k ≠ 0 ∨ n ≠ 0 := not_and_or.mp hkn
      have hphase : ∃ v : Negacyclic ℤ d,
          (BGV.bgvPolyEvalBSGS b ℓ rlk k r f.coeff
            (BGV.encrypt t (castPoly (∑ i, s i)) a e_in m)).phase (castPoly (∑ i, s i)) =
            castPoly v ∧
          castPoly (q := t) v =
            ∑ idx ∈ Finset.range (k * 2 ^ r), (f.coeff idx : ZMod t) • m' ^ idx ∧
          ∀ idx, |v.coeffs idx| ≤ BGV.bgvPolyEvalBSGSNoise d t b ℓ
            (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
            (t / 2 + t * B_in) k r f.coeff := by
        by_cases hmul : 2 < k ∨ (0 < k ∧ 0 < r)
        · obtain ⟨err, hksk, herr⟩ := hrlk hmul
          exact BGV.bgvPolyEvalBSGS_phase_and_noise_le b ℓ _ (t / 2 + t * B_in) k r f.coeff
            (fun _ => Nat.zero_lt_of_lt (hdec hkn')) hq_decomp
            (castPoly (∑ i, s i)) rlk err (fun _ => hksk) (fun _ => herr) _ m' hph_in
        · exact BGV.bgvPolyEvalBSGS_phase_and_noise_le b ℓ _ (t / 2 + t * B_in) k r f.coeff
            (fun h => absurd h hmul) hq_decomp (castPoly (∑ i, s i)) rlk
            (fun _ => 0) (fun h => absurd h hmul) (fun h => absurd h hmul) _ m' hph_in
      obtain ⟨v, hph, hmod, hv⟩ := hphase
      rw [← sum_range_zsmul_eq_eval₂ (S := ZMod t) f m' hsupp]
      exact bgv_decrypt_correct _ (fun i => castPoly (s i)) (map_sum _ _ _).symm _ v _ e_sm
        hph hmod hv he_sm (hdec hkn')
  dsimp only [ctOut] at hok
  exact (by simpa only [hok] using hev)

/-- Generic tail-union bound for collective-RKG BGV BSGS evaluation under `1 < t` and
`Nat.Coprime t q`: collapses to `0` at `d = 0`, drops key-switching and RKG tails outside their
active regimes, drops `δ_in` when `¬ (1 < k * 2 ^ r)`, and drops `δ_sm` at `n = 0`. -/
theorem succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [NeZero q]
    (ht : 1 < t) (hcop : Nat.Coprime t q) (b k r : ℕ) (f : Polynomial ℤ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hsupp : d ≠ 0 → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : d ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → k ≠ 0 ∨ n ≠ 0 → 2 * (BGV.bgvPolyEvalBSGSNoise d t b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (t / 2 + t * B_in) k r f.coeff +
      n * t * B_sm) < q)
    (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm : ℝ≥0)
    (hs : d ≠ 0 → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : d ≠ 0 → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : d ≠ 0 → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : d ≠ 0 → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : d ≠ 0 → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : d ≠ 0 → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : d ≠ 0 → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : d ≠ 0 → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hin : d ≠ 0 → 1 < k * 2 ^ r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsm : d ≠ 0 → n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := q) b k r f sLaw rkgLaws inErrLaw smErrLaw
      m).succProbability ≤
      if d = 0 then 0
      else (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        (if 1 < k * 2 ^ r then δ_in else 0) + (if n = 0 then 0 else δ_sm) := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hd0 : d = 0
  · subst hd0
    have hguard : ¬ (t ≤ 1 ∨ ¬ Nat.Coprime t q) := fun h => h.elim (by omega) fun hc => hc hcop
    simp only [↓reduceIte, ENNReal.coe_zero, thresholdRkgBgvPolyEvalBSGSDecodeErrorGame,
      ite_eq_right hguard]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le (PMF.uniformOfFintype (Negacyclic (ZMod q) _)) _ _ fun a =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e_in =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e_sm => ?_
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
      exact Negacyclic.ext (funext fun i => i.elim0))]
  simp only [hd0, ↓reduceIte]
  exact toOuterMeasure_thresholdRkgBgv_le hd0 ht hcop b k r f sLaw rkgLaws inErrLaw smErrLaw m m 0
    (by simp) (hsupp hd0) (hq_decomp hd0) (hdec hd0) {true}
    δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm
    (hs hd0) (hepk hd0) (hu hd0) (he₀ hd0) (he₁ hd0) (hr hd0) (he₂ hd0) (he₃ hd0)
    (by simpa only [sub_zero] using hin hd0) (hsm hd0) (by simp)

/-- Independent sub-Gaussian tail specialization of
`succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le` via
`RLWE.toOuterMeasure_poly{,Family,Matrix}OfCoeffLaw_le`. Variance proxies `σ_* : ℝ≥0` are
unguarded (under Lean's total-division convention, `-t ^ 2 / 0 = 0`, giving
`2 * Real.exp 0 = 2`). -/
theorem succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [NeZero q]
    {Ω_s Ω_pk Ω_u Ω_e₀ Ω_e₁ Ω_r Ω_e₂ Ω_e₃ Ω_in Ω_sm : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_pk] [MeasurableSpace Ω_pk] [MeasurableSingletonClass Ω_pk]
    [Finite Ω_u] [MeasurableSpace Ω_u] [MeasurableSingletonClass Ω_u]
    [Finite Ω_e₀] [MeasurableSpace Ω_e₀] [MeasurableSingletonClass Ω_e₀]
    [Finite Ω_e₁] [MeasurableSpace Ω_e₁] [MeasurableSingletonClass Ω_e₁]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω_e₂] [MeasurableSpace Ω_e₂] [MeasurableSingletonClass Ω_e₂]
    [Finite Ω_e₃] [MeasurableSpace Ω_e₃] [MeasurableSingletonClass Ω_e₃]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_sm] [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (ht : 1 < t) (hcop : Nat.Coprime t q) (b k r : ℕ) (f : Polynomial ℤ)
    (μ_s : Fin n × Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_pk : Fin n × Fin d → PMF Ω_pk) (val_pk : Ω_pk → ℤ) (σ_pk : ℝ≥0)
    (μ_u : (Fin n × Fin ℓ) × Fin d → PMF Ω_u) (val_u : Ω_u → ℤ) (σ_u : ℝ≥0)
    (μ_e₀ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₀) (val_e₀ : Ω_e₀ → ℤ) (σ_e₀ : ℝ≥0)
    (μ_e₁ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₁) (val_e₁ : Ω_e₁ → ℤ) (σ_e₁ : ℝ≥0)
    (μ_r : (Fin n × Fin ℓ) × Fin d → PMF Ω_r) (val_r : Ω_r → ℤ) (σ_r : ℝ≥0)
    (μ_e₂ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₂) (val_e₂ : Ω_e₂ → ℤ) (σ_e₂ : ℝ≥0)
    (μ_e₃ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₃) (val_e₃ : Ω_e₃ → ℤ) (σ_e₃ : ℝ≥0)
    (μ_in : Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_s : 2 < k ∨ (0 < k ∧ 0 < r) → ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s p).toMeasure)
    (hsub_pk : 2 < k ∨ (0 < k ∧ 0 < r) → ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_pk x : ℝ)) (σ_pk ^ 2) (μ_pk p).toMeasure)
    (hsub_u : 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_u x : ℝ)) (σ_u ^ 2) (μ_u p).toMeasure)
    (hsub_e₀ : 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₀ x : ℝ)) (σ_e₀ ^ 2) (μ_e₀ p).toMeasure)
    (hsub_e₁ : 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₁ x : ℝ)) (σ_e₁ ^ 2) (μ_e₁ p).toMeasure)
    (hsub_r : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ p, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r p).toMeasure)
    (hsub_e₂ : 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₂ x : ℝ)) (σ_e₂ ^ 2) (μ_e₂ p).toMeasure)
    (hsub_e₃ : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₃ x : ℝ)) (σ_e₃ ^ 2) (μ_e₃ p).toMeasure)
    (hsub_in : 1 < k * 2 ^ r →
      ∀ idx, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in idx).toMeasure)
    (hsub_sm :
      ∀ p, HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hsupp : d ≠ 0 → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : d ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → k ≠ 0 ∨ n ≠ 0 → 2 * (BGV.bgvPolyEvalBSGSNoise d t b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (t / 2 + t * B_in) k r f.coeff +
      n * t * B_sm) < q) :
    let rkgLaws : CollectiveRkgNoiseLaws d ℓ n :=
      ⟨(Probability.PMF.pi μ_pk).map fun ω i => Negacyclic.ofCoeffs fun j => val_pk (ω (i, j)),
       (Probability.PMF.pi μ_u).map fun ω i j => Negacyclic.ofCoeffs fun p => val_u (ω ((i, j), p)),
       (Probability.PMF.pi μ_e₀).map fun ω i j =>
         Negacyclic.ofCoeffs fun p => val_e₀ (ω ((i, j), p)),
       (Probability.PMF.pi μ_e₁).map fun ω i j =>
         Negacyclic.ofCoeffs fun p => val_e₁ (ω ((i, j), p)),
       (Probability.PMF.pi μ_r).map fun ω i j => Negacyclic.ofCoeffs fun p => val_r (ω ((i, j), p)),
       (Probability.PMF.pi μ_e₂).map fun ω i j =>
         Negacyclic.ofCoeffs fun p => val_e₂ (ω ((i, j), p)),
       (Probability.PMF.pi μ_e₃).map fun ω i j =>
         Negacyclic.ofCoeffs fun p => val_e₃ (ω ((i, j), p))⟩
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := q) b k r f
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun j => val_s (ω (i, j)))
      rkgLaws
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun idx => val_in (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      m).succProbability ≤
      if d = 0 then 0
      else
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 then
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pk : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₃ : ℝ) ^ 2))))
        else 0) +
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_u : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₀ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₁ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₂ : ℝ) ^ 2))))
        else 0) +
        (if 1 < k * 2 ^ r then
          Real.toNNReal ((d : ℝ) *
            (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
        else 0) +
        (if n = 0 then 0 else
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le ht hcop b k r f _ _ _ _ m
    hsupp hq_decomp hdec _ _ _ _ _ _ _ _ _ _
    (fun _ hg => polyFam_tail μ_s val_s σ_s B_s (hsub_s hg.1 hg.2.2))
    (fun _ hg => polyFam_tail μ_pk val_pk σ_pk B_pk (hsub_pk hg.1 hg.2.2))
    (fun _ hg => polyMat_tail μ_u val_u σ_u B_u (hsub_u hg.1 hg.2.2.2))
    (fun _ hg => polyMat_tail μ_e₀ val_e₀ σ_e₀ B_e1 (hsub_e₀ hg.1 hg.2.2.2))
    (fun _ hg => polyMat_tail μ_e₁ val_e₁ σ_e₁ B_e1 (hsub_e₁ hg.1 hg.2.2.2))
    (fun _ hg => polyMat_tail μ_r val_r σ_r B_r (hsub_r hg.1))
    (fun _ hg => polyMat_tail μ_e₂ val_e₂ σ_e₂ B_e2 (hsub_e₂ hg.1 hg.2.2.2))
    (fun _ hg => polyMat_tail μ_e₃ val_e₃ σ_e₃ B_e2 (hsub_e₃ hg.1))
    (fun _ h1 => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in h1))
    (fun _ _ => polyFam_tail μ_sm val_sm σ_sm B_sm hsub_sm)

/-- Exact `= 1` failure for collective-RKG BGV BSGS evaluation under an input-noise shift `δ_e`
re-encrypting `m` as `m'` modulo `q` with `f(m') ≠ f(m)`. Active hypotheses are guarded on
`1 < t → Nat.Coprime t q →` (outside which the game fails closed with `PMF.pure true`), while
`hdec` stays unconditional to derive `NeZero q` locally. -/
theorem succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_shift_eq_one
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ}
    (b k r : ℕ) (f : Polynomial ℤ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (m m' : Negacyclic (ZMod t) d) (δ_e : Negacyclic ℤ d)
    (hshift : 1 < t → Nat.Coprime t q →
      castPoly (q := q) ((t : ℤ) • δ_e) = castPoly (centerLiftPoly m' - centerLiftPoly m))
    (hsupp : 1 < t → Nat.Coprime t q → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hne : 1 < t → Nat.Coprime t q →
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m' ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m)
    (hq_decomp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (BGV.bgvPolyEvalBSGSNoise d t b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (t / 2 + t * B_in) k r f.coeff +
      n * t * B_sm) < q)
    (hs_supp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ s ∈ sLaw.support, ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk_supp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ e ∈ rkgLaws.ePkLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ))
    (hu_supp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ e ∈ rkgLaws.uLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ))
    (he₀_supp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₀Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (he₁_supp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₁Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (hr_supp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ e ∈ rkgLaws.rLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ))
    (he₂_supp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₂Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (he₃_supp : 1 < t → Nat.Coprime t q → 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ e ∈ rkgLaws.e₃Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (hin_supp : 1 < t → Nat.Coprime t q →
      ∀ e ∈ inErrLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_in : ℤ))
    (hsm_supp : 1 < t → Nat.Coprime t q →
      ∀ e ∈ smErrLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := q) b k r f sLaw rkgLaws
      (inErrLaw.map (· + δ_e)) smErrLaw m).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  by_cases hbad : t ≤ 1 ∨ ¬ Nat.Coprime t q
  · exact succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_of_not_coprime_or_le_one
      b k r hbad f sLaw rkgLaws _ smErrLaw m
  have ht : 1 < t := by omega
  have hcop : Nat.Coprime t q := Classical.not_not.mp (not_or.mp hbad).2
  have hd : d ≠ 0 := by
    rintro rfl
    exact hne ht hcop (Negacyclic.ext (funext fun i => i.elim0))
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [add_zero, ite_self, ENNReal.coe_zero] using
    toOuterMeasure_thresholdRkgBgv_le hd ht hcop b k r f sLaw rkgLaws
      (inErrLaw.map (· + δ_e)) smErrLaw m m' δ_e (hshift ht hcop) (hsupp ht hcop)
      (hq_decomp ht hcop) (fun _ => hdec) {false} 0 0 0 0 0 0 0 0 0 0
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hs_supp ht hcop h.1))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hepk_supp ht hcop h.1))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hu_supp ht hcop h.1 h.2.2.2))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₀_supp ht hcop h.1 h.2.2.2))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₁_supp ht hcop h.1 h.2.2.2))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hr_supp ht hcop h.1))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₂_supp ht hcop h.1 h.2.2.2))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₃_supp ht hcop h.1))
      (fun _ => toOuterMeasure_shift_le_zero inErrLaw δ_e (hin_supp ht hcop))
      (fun _ => toOuterMeasure_bad_le_zero_of_supp (hsm_supp ht hcop))
      (by simp [hne ht hcop])

/-! ### 4. BFV Collective-RKG BSGS Game and Theorems -/

/-- Probabilistic decoding-error game for 1-round `collectivePK` + 2-round collective `RKG` +
`BFV.bfvPolyEvalBSGS` + 1-round additive `n`-of-`n` `bfvDecrypt`: skips RKG sampling when
`¬ (2 < k ∨ (0 < k ∧ 0 < r))` and performs no short-circuiting on degenerate plaintext rings. -/
@[expose] noncomputable def thresholdRkgBfvPolyEvalBSGSDecodeErrorGame
    {d t q ℓ n : ℕ} [NeZero q] (b k r : ℕ) (f : Polynomial ℤ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  sLaw.bind fun s =>
  (if 2 < k ∨ (0 < k ∧ 0 < r) then
    collectiveRkgKeyLaw 1 b s rkgLaws
  else
    PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
  inErrLaw.bind fun e_in =>
  smErrLaw.bind fun e_sm =>
  let ctIn := BFV.encrypt t (castPoly (∑ i, s i)) a e_in m
  let ctOut := BFV.bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ctIn
  PMF.pure (decide (bfvDecrypt t Finset.univ ctOut
    (fun i => bfvPartial ctOut (castPoly (s i)) (e_sm i)) ≠
    f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m))

private theorem bfv_ell_ne_zero_of_hdec {t q b ℓ B : ℕ} [NeZero q]
    (ht2 : 1 < t) (hq : q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * B + (q % t) * (t - 1)) < q) : ℓ ≠ 0 := by
  intro hℓ0
  have hq1 : q = 1 := by
    rw [hℓ0, zero_mul, pow_zero] at hq
    exact le_antisymm hq (NeZero.pos q)
  rw [hq1, Nat.mod_eq_of_lt ht2] at hdec
  nlinarith [Nat.sub_pos_of_lt ht2]

private theorem toOuterMeasure_thresholdRkgBfv_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_inEff B_sm : ℕ} [NeZero t] [NeZero q]
    (hdeg : ¬ (d = 0 ∨ t = 1)) (b k r : ℕ) (f : Polynomial ℤ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (m m' : Negacyclic (ZMod t) d) (shift : Negacyclic ℤ d)
    (hph_shift : ∀ (S : Negacyclic (ZMod q) d) (a : Negacyclic (ZMod q) d) (e_in : Negacyclic ℤ d),
      (∀ idx, |(e_in - shift).coeffs idx| ≤ (B_in : ℤ)) →
      ∃ v_in : Negacyclic ℤ d,
        BFV.PhaseRel t S (BFV.encrypt t S a e_in m) (BFV.plainLift m') v_in ∧
        ∀ idx, |v_in.coeffs idx| ≤ (B_inEff : ℤ))
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : k ≠ 0 ∨ n ≠ 0 → 2 * (t * (BFV.bfvPolyEvalBSGSNoise d t q b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (n * B_s) B_inEff k r f.coeff +
      n * B_sm) + (q % t) * (t - 1)) < q)
    (ev : Set Bool) (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm : ℝ≥0)
    (hs : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hin : 1 < k * 2 ^ r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ idx, |(e - shift).coeffs idx| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsm : n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hev : decide (f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m' ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m) ∉ ev) :
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := q) b k r f sLaw rkgLaws inErrLaw smErrLaw
      m).toOuterMeasure ev ≤
      (((if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        (if 1 < k * 2 ^ r then δ_in else 0) + (if n = 0 then 0 else δ_sm) : ℝ≥0) : ℝ≥0∞) := by
  rw [thresholdRkgBfvPolyEvalBSGSDecodeErrorGame]
  refine (toOuterMeasure_rkgCond_bind_le (fun hd => hdeg (Or.inl hd)) 1 b k r sLaw rkgLaws _ ev
    δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃
    ((if 1 < k * 2 ^ r then δ_in else 0) + (if n = 0 then 0 else δ_sm))
    hs hepk hu he₀ he₁ hr he₂ he₃ fun s rlk hrlk hs' => ?_).trans_eq
    (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (by simp only [add_assoc]))
  refine (toOuterMeasure_bsgs_inner_le (q := q) inErrLaw smErrLaw (¬ 1 < k * 2 ^ r) shift δ_in δ_sm
    ev _ (fun h => hin (not_not.mp h)) hsm (fun a e_in e_sm he_in he_sm => ?_)).trans_eq
    (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (by by_cases h1 : 1 < k * 2 ^ r <;> simp [h1]))
  let ctOut := BFV.bfvPolyEvalBSGS t b ℓ rlk k r f.coeff
    (BFV.encrypt t (castPoly (∑ i, s i)) a e_in m)
  have hok : bfvDecrypt t Finset.univ ctOut
      (fun i => bfvPartial ctOut (castPoly (s i)) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m' := by
    by_cases hkn : k = 0 ∧ n = 0
    · rcases hkn with ⟨rfl, rfl⟩
      rw [show ctOut = BFV.trivialCt t 0 from BFV.bfvPolyEvalBSGS_zero ..,
        show f = 0 from
          AddMonoidAlgebra.ext (Finsupp.ext fun i => by simpa using hsupp i (by simp)),
        Polynomial.eval₂_zero, bfvDecrypt, combine, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero]
      ext i
      simp [BFV.decrypt, BFV.trivialCt, Ciphertext.phase, ZMod.modulusSwitch]
    · have hkn' : k ≠ 0 ∨ n ≠ 0 := not_and_or.mp hkn
      have hphase : ∃ v : Negacyclic ℤ d,
          BFV.PhaseRel t (castPoly (∑ i, s i))
            (BFV.bfvPolyEvalBSGS t b ℓ rlk k r f.coeff
              (BFV.encrypt t (castPoly (∑ i, s i)) a e_in m))
            (BFV.plainLift (∑ idx ∈ Finset.range (k * 2 ^ r), (f.coeff idx : ZMod t) • m' ^ idx))
            v ∧
          ∀ idx, |v.coeffs idx| ≤ BFV.bfvPolyEvalBSGSNoise d t q b ℓ
            (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (n * B_s) B_inEff k r f.coeff := by
        by_cases hmul : 2 < k ∨ (0 < k ∧ 0 < r)
        · have hS : ∀ idx, |(∑ i, s i).coeffs idx| ≤ ((n * B_s : ℕ) : ℤ) := by
            rcases eq_or_ne n 0 with rfl | hn
            · intro idx
              simp [Finset.univ_eq_empty]
            · have hℓ : ℓ ≠ 0 :=
                bfv_ell_ne_zero_of_hdec
                  (Nat.lt_of_le_of_ne (NeZero.pos t) (fun h => hdeg (.inr h.symm)))
                  (hq_decomp hmul) (hdec hkn')
              exact fun idx =>
                (Negacyclic.abs_sum_coeffs_le Finset.univ s idx
                  (fun i _ => hs' hmul ⟨hn, hℓ⟩ i idx)).trans_eq (by simp)
          obtain ⟨err, hksk, herr⟩ := hrlk hmul
          exact BFV.bfvPolyEvalBSGS_phase_and_noise_le b ℓ _ (n * B_s) B_inEff k r f.coeff
            (fun _ => NeZero.pos q) hq_decomp (∑ i, s i) (fun _ => hS)
            rlk err (fun _ => by simpa only [Nat.cast_one, one_smul] using hksk) (fun _ => herr)
            _ m' (fun h1 => hph_shift _ a e_in (he_in (not_not.mpr h1)))
        · exact BFV.bfvPolyEvalBSGS_phase_and_noise_le b ℓ _ (n * B_s) B_inEff k r f.coeff
            (fun h => absurd h hmul) hq_decomp (∑ i, s i)
            (fun h => absurd h hmul) rlk (fun _ => 0) (fun h => absurd h hmul)
            (fun h => absurd h hmul) _ m' (fun h1 => hph_shift _ a e_in (he_in (not_not.mpr h1)))
      obtain ⟨v, hph, hv⟩ := hphase
      rw [← sum_range_zsmul_eq_eval₂ (S := ZMod t) f m' hsupp]
      exact bfv_decrypt_correct (castPoly (∑ i, s i)) (fun i => castPoly (s i))
        (map_sum _ _ _).symm _ _ v e_sm hph hv he_sm (hdec hkn')
  dsimp only [ctOut] at hok
  exact (by simpa only [hok] using hev)

/-- Generic tail-union bound for collective-RKG BFV BSGS evaluation under `[NeZero t]` and
`[NeZero q]`: collapses to `0` at `d = 0 ∨ t = 1`, drops key-switching and RKG tails outside their
active regimes (including `ℓ = 0` on `δ_s`, forced vacuous by `hq_decomp` and `hdec`), drops `δ_in`
when `¬ (1 < k * 2 ^ r)`, and drops `δ_sm` at `n = 0`. -/
theorem succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [NeZero t] [NeZero q]
    (b k r : ℕ) (f : Polynomial ℤ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hsupp : ¬ (d = 0 ∨ t = 1) → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : ¬ (d = 0 ∨ t = 1) → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) → k ≠ 0 ∨ n ≠ 0 → 2 * (t * (BFV.bfvPolyEvalBSGSNoise d t q b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (n * B_s) B_in k r f.coeff +
      n * B_sm) + (q % t) * (t - 1)) < q)
    (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm : ℝ≥0)
    (hs : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hin : ¬ (d = 0 ∨ t = 1) → 1 < k * 2 ^ r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsm : ¬ (d = 0 ∨ t = 1) → n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := q) b k r f sLaw rkgLaws inErrLaw smErrLaw
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        (if 1 < k * 2 ^ r then δ_in else 0) + (if n = 0 then 0 else δ_sm) := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hdeg : d = 0 ∨ t = 1
  · simp only [hdeg, ↓reduceIte, ENNReal.coe_zero, thresholdRkgBfvPolyEvalBSGSDecodeErrorGame]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le (PMF.uniformOfFintype (Negacyclic (ZMod q) _)) _ _ fun a =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e_in =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e_sm => ?_
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
      rcases hdeg with rfl | rfl
      · exact Negacyclic.ext (funext fun i => i.elim0)
      · exact Negacyclic.ext (funext fun i => Subsingleton.elim _ _))]
  simp only [hdeg, ↓reduceIte]
  exact toOuterMeasure_thresholdRkgBfv_le hdeg b k r f sLaw rkgLaws inErrLaw smErrLaw m m 0
    (fun S a e_in he => ⟨e_in, BFV.phase_encrypt t S a e_in m, by simpa only [sub_zero] using he⟩)
    (hsupp hdeg) (hq_decomp hdeg) (hdec hdeg) {true}
    δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm
    (hs hdeg) (hepk hdeg) (hu hdeg) (he₀ hdeg) (he₁ hdeg) (hr hdeg) (he₂ hdeg) (he₃ hdeg)
    (by simpa only [sub_zero] using hin hdeg) (hsm hdeg) (by simp)

/-- Independent sub-Gaussian tail specialization of
`succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le` via
`RLWE.toOuterMeasure_poly{,Family,Matrix}OfCoeffLaw_le`. Variance proxies `σ_* : ℝ≥0` are
unguarded (under Lean's total-division convention, `-t ^ 2 / 0 = 0`, giving
`2 * Real.exp 0 = 2`). -/
theorem succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [NeZero t] [NeZero q]
    {Ω_s Ω_pk Ω_u Ω_e₀ Ω_e₁ Ω_r Ω_e₂ Ω_e₃ Ω_in Ω_sm : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_pk] [MeasurableSpace Ω_pk] [MeasurableSingletonClass Ω_pk]
    [Finite Ω_u] [MeasurableSpace Ω_u] [MeasurableSingletonClass Ω_u]
    [Finite Ω_e₀] [MeasurableSpace Ω_e₀] [MeasurableSingletonClass Ω_e₀]
    [Finite Ω_e₁] [MeasurableSpace Ω_e₁] [MeasurableSingletonClass Ω_e₁]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω_e₂] [MeasurableSpace Ω_e₂] [MeasurableSingletonClass Ω_e₂]
    [Finite Ω_e₃] [MeasurableSpace Ω_e₃] [MeasurableSingletonClass Ω_e₃]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_sm] [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (b k r : ℕ) (f : Polynomial ℤ)
    (μ_s : Fin n × Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_pk : Fin n × Fin d → PMF Ω_pk) (val_pk : Ω_pk → ℤ) (σ_pk : ℝ≥0)
    (μ_u : (Fin n × Fin ℓ) × Fin d → PMF Ω_u) (val_u : Ω_u → ℤ) (σ_u : ℝ≥0)
    (μ_e₀ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₀) (val_e₀ : Ω_e₀ → ℤ) (σ_e₀ : ℝ≥0)
    (μ_e₁ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₁) (val_e₁ : Ω_e₁ → ℤ) (σ_e₁ : ℝ≥0)
    (μ_r : (Fin n × Fin ℓ) × Fin d → PMF Ω_r) (val_r : Ω_r → ℤ) (σ_r : ℝ≥0)
    (μ_e₂ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₂) (val_e₂ : Ω_e₂ → ℤ) (σ_e₂ : ℝ≥0)
    (μ_e₃ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₃) (val_e₃ : Ω_e₃ → ℤ) (σ_e₃ : ℝ≥0)
    (μ_in : Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_s : t ≠ 1 → 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ p, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s p).toMeasure)
    (hsub_pk : t ≠ 1 → 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ p, HasSubgaussianMGF (fun x => (val_pk x : ℝ)) (σ_pk ^ 2) (μ_pk p).toMeasure)
    (hsub_u : t ≠ 1 → 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_u x : ℝ)) (σ_u ^ 2) (μ_u p).toMeasure)
    (hsub_e₀ : t ≠ 1 → 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₀ x : ℝ)) (σ_e₀ ^ 2) (μ_e₀ p).toMeasure)
    (hsub_e₁ : t ≠ 1 → 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₁ x : ℝ)) (σ_e₁ ^ 2) (μ_e₁ p).toMeasure)
    (hsub_r : t ≠ 1 → 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ p, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r p).toMeasure)
    (hsub_e₂ : t ≠ 1 → 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₂ x : ℝ)) (σ_e₂ ^ 2) (μ_e₂ p).toMeasure)
    (hsub_e₃ : t ≠ 1 → 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₃ x : ℝ)) (σ_e₃ ^ 2) (μ_e₃ p).toMeasure)
    (hsub_in : t ≠ 1 → 1 < k * 2 ^ r →
      ∀ idx, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in idx).toMeasure)
    (hsub_sm : t ≠ 1 →
      ∀ p, HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hsupp : ¬ (d = 0 ∨ t = 1) → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : ¬ (d = 0 ∨ t = 1) → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) → k ≠ 0 ∨ n ≠ 0 → 2 * (t * (BFV.bfvPolyEvalBSGSNoise d t q b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (n * B_s) B_in k r f.coeff +
      n * B_sm) + (q % t) * (t - 1)) < q) :
    let rkgLaws : CollectiveRkgNoiseLaws d ℓ n :=
      ⟨(Probability.PMF.pi μ_pk).map fun ω i => Negacyclic.ofCoeffs fun j => val_pk (ω (i, j)),
       (Probability.PMF.pi μ_u).map fun ω i j => Negacyclic.ofCoeffs fun p => val_u (ω ((i, j), p)),
       (Probability.PMF.pi μ_e₀).map fun ω i j =>
         Negacyclic.ofCoeffs fun p => val_e₀ (ω ((i, j), p)),
       (Probability.PMF.pi μ_e₁).map fun ω i j =>
         Negacyclic.ofCoeffs fun p => val_e₁ (ω ((i, j), p)),
       (Probability.PMF.pi μ_r).map fun ω i j => Negacyclic.ofCoeffs fun p => val_r (ω ((i, j), p)),
       (Probability.PMF.pi μ_e₂).map fun ω i j =>
         Negacyclic.ofCoeffs fun p => val_e₂ (ω ((i, j), p)),
       (Probability.PMF.pi μ_e₃).map fun ω i j =>
         Negacyclic.ofCoeffs fun p => val_e₃ (ω ((i, j), p))⟩
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := q) b k r f
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun j => val_s (ω (i, j)))
      rkgLaws
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun idx => val_in (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 then
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pk : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₃ : ℝ) ^ 2))))
        else 0) +
        (if (2 < k ∨ (0 < k ∧ 0 < r)) ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_u : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₀ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₁ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₂ : ℝ) ^ 2))))
        else 0) +
        (if 1 < k * 2 ^ r then
          Real.toNNReal ((d : ℝ) *
            (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
        else 0) +
        (if n = 0 then 0 else
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le b k r f _ _ _ _ m
    hsupp hq_decomp hdec _ _ _ _ _ _ _ _ _ _
    (fun hd hg => polyFam_tail μ_s val_s σ_s B_s (hsub_s (not_or.mp hd).2 hg.1))
    (fun hd hg => polyFam_tail μ_pk val_pk σ_pk B_pk (hsub_pk (not_or.mp hd).2 hg.1))
    (fun hd hg => polyMat_tail μ_u val_u σ_u B_u (hsub_u (not_or.mp hd).2 hg.1 hg.2.2.2))
    (fun hd hg => polyMat_tail μ_e₀ val_e₀ σ_e₀ B_e1 (hsub_e₀ (not_or.mp hd).2 hg.1 hg.2.2.2))
    (fun hd hg => polyMat_tail μ_e₁ val_e₁ σ_e₁ B_e1 (hsub_e₁ (not_or.mp hd).2 hg.1 hg.2.2.2))
    (fun hd hg => polyMat_tail μ_r val_r σ_r B_r (hsub_r (not_or.mp hd).2 hg.1))
    (fun hd hg => polyMat_tail μ_e₂ val_e₂ σ_e₂ B_e2 (hsub_e₂ (not_or.mp hd).2 hg.1 hg.2.2.2))
    (fun hd hg => polyMat_tail μ_e₃ val_e₃ σ_e₃ B_e2 (hsub_e₃ (not_or.mp hd).2 hg.1))
    (fun hd h1 => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in
      (hsub_in (not_or.mp hd).2 h1))
    (fun hd _ => polyFam_tail μ_sm val_sm σ_sm B_sm (hsub_sm (not_or.mp hd).2))

/-- Exact `= 1` failure for collective-RKG BFV BSGS evaluation under input-noise shift
`(BFV.delta q t : ℤ) • BFV.plainLift δm` with `f(m + δm) ≠ f(m)`, tracking wrap penalty
`B_in + q % t` for all `q` (no `t ∣ q` required) and deriving `NeZero q` from `hdec`. -/
theorem succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_shift_eq_one
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [NeZero t]
    (b k r : ℕ) (f : Polynomial ℤ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (m δm : Negacyclic (ZMod t) d)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hne : f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (m + δm) ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * (BFV.bfvPolyEvalBSGSNoise d t q b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (n * B_s) (B_in + q % t) k r f.coeff +
      n * B_sm) + (q % t) * (t - 1)) < q)
    (hs_supp : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ s ∈ sLaw.support, ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk_supp : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ e ∈ rkgLaws.ePkLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ))
    (hu_supp : 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ e ∈ rkgLaws.uLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ))
    (he₀_supp : 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₀Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (he₁_supp : 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₁Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (hr_supp : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ e ∈ rkgLaws.rLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ))
    (he₂_supp : 2 < k ∨ (0 < k ∧ 0 < r) → B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₂Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (he₃_supp : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ e ∈ rkgLaws.e₃Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (hin_supp : ∀ e ∈ inErrLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_in : ℤ))
    (hsm_supp : ∀ e ∈ smErrLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := q) b k r f sLaw rkgLaws
      (inErrLaw.map (· + e_shift)) smErrLaw m).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
  have hdeg : ¬ (d = 0 ∨ t = 1) := by
    rintro (rfl | rfl)
    · exact hne (Negacyclic.ext (funext fun i => i.elim0))
    · exact hne (Negacyclic.ext (funext fun i => Subsingleton.elim _ _))
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [add_zero, ite_self, ENNReal.coe_zero] using
    toOuterMeasure_thresholdRkgBfv_le hdeg b k r f sLaw rkgLaws
      (inErrLaw.map (· + e_shift)) smErrLaw m (m + δm) e_shift
      (fun S a e_in he => by
        have hv := BFV.phase_encrypt_add_shift S a (e_in - e_shift) he m δm
        refine ⟨_, ?_, hv.2⟩
        rw [BFV.PhaseRel]
        simpa only [e_shift, sub_add_cancel] using hv.1)
      hsupp hq_decomp (fun _ => hdec) {false} 0 0 0 0 0 0 0 0 0 0
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hs_supp h.1))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hepk_supp h.1))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hu_supp h.1 h.2.2.2))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₀_supp h.1 h.2.2.2))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₁_supp h.1 h.2.2.2))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hr_supp h.1))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₂_supp h.1 h.2.2.2))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₃_supp h.1))
      (fun _ => toOuterMeasure_shift_le_zero inErrLaw e_shift hin_supp)
      (fun _ => toOuterMeasure_bad_le_zero_of_supp hsm_supp)
      (by simp [hne])

/-! ### 5. Closed Non-Vacuity, Shift-Failure, and Boundary Witnesses -/

private def bsgsCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem abs_bsgsCoin_le_one (x : Bool) : |bsgsCoin x| ≤ (1 : ℤ) := by
  cases x <;> decide

private noncomputable def bsgsCoinPoly : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun idx => bsgsCoin (ω idx)

private noncomputable def bsgsCoinVec : PMF (Fin 2 → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω i => Negacyclic.ofCoeffs fun idx => bsgsCoin (ω (i, idx))

private noncomputable def bsgsCoinMat : PMF (Fin 2 → Fin 21 → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : (Fin 2 × Fin 21) × Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω i j => Negacyclic.ofCoeffs fun idx => bsgsCoin (ω ((i, j), idx))

private noncomputable def bsgsCoinRkgLaws : CollectiveRkgNoiseLaws 2 21 2 :=
  ⟨bsgsCoinVec, bsgsCoinMat, bsgsCoinMat, bsgsCoinMat, bsgsCoinMat, bsgsCoinMat, bsgsCoinMat⟩

private def bsgsEvalCoeffs : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => -1
  | _ => 0

private noncomputable def bsgsEvalPoly : Polynomial ℤ :=
  ∑ i ∈ Finset.range 4, Polynomial.monomial i (bsgsEvalCoeffs i)

private theorem coeff_bsgsEvalPoly : bsgsEvalPoly.coeff = bsgsEvalCoeffs := by
  funext i
  simp only [bsgsEvalPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  match i with
  | 0 | 1 | 2 | 3 => simp [bsgsEvalCoeffs]
  | n + 4 => simp [bsgsEvalCoeffs, show ¬ n + 4 < 4 by omega]

private theorem bsgsEvalPoly_supp (i : ℕ) (hi : 2 * 2 ^ 2 ≤ i) : bsgsEvalPoly.coeff i = 0 := by
  rw [congrFun coeff_bsgsEvalPoly i]
  match i with
  | 0 | 1 | 2 | 3 => omega
  | _ + 4 => rfl

private theorem bsgsEvalPoly_eval_ne :
    bsgsEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) (Negacyclic.ofCoeffs ![2, 2]) ≠
      bsgsEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2))
        (Negacyclic.ofCoeffs ![1, 2]) := by
  rw [← sum_range_zsmul_eq_eval₂ (S := ZMod 5) bsgsEvalPoly _ bsgsEvalPoly_supp,
    ← sum_range_zsmul_eq_eval₂ (S := ZMod 5) bsgsEvalPoly _ bsgsEvalPoly_supp]
  intro h
  have h0 := congrArg (fun p => p.coeffs 0) h
  simp only [congrFun coeff_bsgsEvalPoly, bsgsEvalCoeffs, pow_zero, pow_succ] at h0
  exact absurd h0 (by decide)

private theorem bsgs_bfv_bsgs_hdec {B_ksk B_s B_in B_sm : ℕ}
    (hk : B_ksk ≤ 8610) (hs : B_s ≤ 10) (hin : B_in ≤ 5) (hsm : B_sm ≤ 5) :
    2 * (5 * (BFV.bfvPolyEvalBSGSNoise 2 5 (2 ^ 84) 4 21 B_ksk B_s B_in 2 2 bsgsEvalPoly.coeff +
      2 * B_sm) + ((2 ^ 84) % 5) * (5 - 1)) < 2 ^ 84 := by
  have hmod : (2 ^ 84) % 5 = 1 := by decide
  have hpow : 2 ^ 4 - 1 = 15 := by decide
  have hmn {B₁ B₂ M₁ M₂ K : ℕ} (h1 : B₁ ≤ M₁) (h2 : B₂ ≤ M₂) (hm : 10 * M₁ * M₂ ≤ 2 ^ 84)
      (hK : 2 * (5 * ((2 * B_s + 3) / 2) + 4) * (M₁ + M₂) + 1 +
        16 * 1 * (1 + (2 * B_s + 3) / 2) + (1 + 2 * B_s + 4 * B_s ^ 2) +
        21 * 2 * 15 * B_ksk ≤ K) :
      BFV.mulNoise 2 5 (2 ^ 84) 4 21 B_ksk B_s B₁ B₂ ≤ K := by
    have hterm : (5 : ℚ) / ((2 ^ 84 : ℕ) : ℚ) * ((2 : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast (by nlinarith : 5 * (2 * B₁ * B₂) ≤ 2 ^ 84)
    have htnb : BFV.tensorNoiseBound 2 5 (2 ^ 84) B_s B₁ B₂ ≤
        ((2 * (5 * ((2 * B_s + 3) / 2) + 4) * (B₁ + B₂) + 1 +
          16 * 1 * (1 + (2 * B_s + 3) / 2) +
          (1 + 2 * B_s + 4 * B_s ^ 2) : ℕ) : ℚ) := by
      have hrnd : (0 : ℚ) ≤ 1 + 2 * (B_s : ℚ) + 4 * (B_s : ℚ) ^ 2 := by positivity
      simp only [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound, hmod,
        show ((5 - 1 : ℕ) : ℚ) = 4 by norm_num]
      cast_linarith [hterm, hrnd]
    have hfl := Nat.floor_le_of_le htnb
    have hmul := Nat.mul_le_mul_left (2 * (5 * ((2 * B_s + 3) / 2) + 4))
      (Nat.add_le_add h1 h2)
    dsimp only [BFV.mulNoise]
    rw [hpow]
    omega
  rw [coeff_bsgsEvalPoly]
  let mn := BFV.mulNoise 2 5 (2 ^ 84) 4 21 B_ksk B_s
  have hBK : (2 * B_s + 3) / 2 ≤ 11 := by omega
  have hsq : B_s ^ 2 ≤ 100 := by nlinarith
  have hb2 : mn B_in B_in ≤ 6000000 :=
    hmn le_rfl le_rfl (by nlinarith) (by nlinarith)
  have hg1 : mn (mn B_in B_in) (mn B_in B_in) ≤ 2000000000 :=
    hmn hb2 hb2 (by norm_num) (by nlinarith)
  have hc1 : mn (mn B_in B_in) (B_in + 4) ≤ 1000000000 :=
    hmn hb2 le_rfl (by nlinarith) (by nlinarith)
  have hz1 : mn (mn B_in B_in) 0 ≤ 1000000000 :=
    hmn hb2 le_rfl (by norm_num) (by nlinarith)
  have hhi : mn (mn (mn B_in B_in) (mn B_in B_in)) (0 + mn (mn B_in B_in) 0 + 1) ≤
      500000000000 := hmn hg1 (by omega : _ ≤ 1000000001) (by norm_num) (by nlinarith)
  have hval : ∀ (fn : ℕ → ℕ → ℕ),
      polyEvalBSGSWith (fun a b => a + b + 1) fn (fun c a => c.natAbs * (a + 1))
        0 0 2 2 bsgsEvalCoeffs B_in =
      ((B_in + 5 + fn (fn B_in B_in) (B_in + 4) + 1) +
        fn (fn (fn B_in B_in) (fn B_in B_in)) (0 + fn (fn B_in B_in) 0 + 1) + 1) := by
    intro fn
    have hbaby : polyEvalBSGSWith.babyOf fn 0 B_in 2 = [fn B_in B_in, B_in, 0] := rfl
    have hgs : polyEvalBSGSWith.gs fn (fn B_in B_in) 2 =
        [fn (fn B_in B_in) (fn B_in B_in), fn B_in B_in] := rfl
    rw [polyEvalBSGSWith]
    simp only [show ¬ (2 = 0) by decide, ↓reduceIte, hbaby, List.getD_cons_zero, hgs]
    change (((0 + 2 * (0 + 1) + 1) + 1 * (B_in + 1) + 1) +
        fn (fn B_in B_in) ((0 + 1 * (0 + 1) + 1) + 1 * (B_in + 1) + 1) + 1) +
      fn (fn (fn B_in B_in) (fn B_in B_in)) (0 + fn (fn B_in B_in) 0 + 1) + 1 = _
    rw [show ((0 + 2 * (0 + 1) + 1) + 1 * (B_in + 1) + 1) = B_in + 5 by omega,
      show ((0 + 1 * (0 + 1) + 1) + 1 * (B_in + 1) + 1) = B_in + 4 by omega]
  rw [BFV.bfvPolyEvalBSGSNoise, hmod, hval mn]
  omega

private theorem bsgs_coin_tail_lt_one :
    (Real.toNNReal (((2 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) +
      Real.toNNReal (((2 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) +
      Real.toNNReal (((2 * 21 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) +
      Real.toNNReal (((2 * 21 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))))) +
    (Real.toNNReal (((2 * 21 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) +
      Real.toNNReal (((2 * 21 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) +
      Real.toNNReal (((2 * 21 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) +
      Real.toNNReal (((2 * 21 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))))) +
    Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) +
    Real.toNNReal (((2 * 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) < 1 := by
  have h18 := Real.exp_le_half_pow 18 (x := -18) (by norm_num)
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num at h18 ⊢
  have he : 0 ≤ Real.exp (-18) := (Real.exp_pos _).le
  simp only [max_eq_left (by linarith : 0 ≤ 2 * (2 * Real.exp (-18))),
    max_eq_left (by linarith : 0 ≤ 4 * (2 * Real.exp (-18))),
    max_eq_left (by linarith : 0 ≤ 84 * (2 * Real.exp (-18)))]
  linarith

-- W1a: Non-degenerate `n = 2, d = 2, t = 5, q = 2 ^ 84, b = 4, ℓ = 21, k = 2, r = 2` sub-Gaussian
-- witnesses (`σ = 1` fair `±1` coins, `B = 5`, degree-3 `f = 2 + X + X^2 - X^3`, `m = ![1, 2]`):
-- both collective-RKG BGV and BFV BSGS games satisfy `succProbability < 1`.
private example :
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := 2 ^ 84) 4 2 2 bsgsEvalPoly
      bsgsCoinVec bsgsCoinRkgLaws bsgsCoinPoly bsgsCoinVec m).succProbability < 1 ∧
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := 2 ^ 84) 4 2 2 bsgsEvalPoly
      bsgsCoinVec bsgsCoinRkgLaws bsgsCoinPoly bsgsCoinVec m).succProbability < 1 := by
  intro m
  have hsg : ∀ {ι : Type}, ∀ _p : ι,
      HasSubgaussianMGF (fun x : Bool => (bsgsCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hrkg : rkgNoiseBound 2 2 5 (2 * 5) 5 5 5 5 = 8610 := by
    norm_num [rkgNoiseBound, PublicKey.pkNoiseBound]
  have hbgv_dec : 2 * (BGV.bgvPolyEvalBSGSNoise 2 5 4 21 8610 (5 / 2 + 5 * 5) 2 2
      bsgsEvalPoly.coeff + 2 * 5 * 5) < 2 ^ 84 := by
    rw [coeff_bsgsEvalPoly]
    decide
  have hbgv := succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 84) (ℓ := 21) (n := 2)
    (B_s := 5) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5) (B_in := 5) (B_sm := 5)
    (by decide) (by decide) 4 2 2 bsgsEvalPoly
    _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1
    _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1
    (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg)
    (fun _ => hsg) (fun _ _ => hsg) (fun _ => hsg) (fun _ => hsg) hsg m
    (fun _ => bsgsEvalPoly_supp) (fun _ _ => by norm_num)
    (fun _ _ => by simpa only [hrkg] using hbgv_dec)
  have hbfv := succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 84) (ℓ := 21) (n := 2)
    (B_s := 5) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5) (B_in := 5) (B_sm := 5)
    4 2 2 bsgsEvalPoly
    _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1
    _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1 _ bsgsCoin 1
    (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ _ => hsg) (fun _ _ _ => hsg) (fun _ _ _ => hsg)
    (fun _ _ => hsg) (fun _ _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (fun _ => hsg) m
    (fun _ => bsgsEvalPoly_supp) (fun _ _ => by norm_num)
    (fun _ _ => by
      rw [hrkg]
      exact bsgs_bfv_bsgs_hdec le_rfl le_rfl le_rfl le_rfl)
  simp only [show ¬ (2 = 0) by decide,
    show (2 < 2 ∨ (0 < 2 ∧ 0 < 2)) ∧ 2 ≠ 0 ∧ 21 ≠ 0 by decide,
    show 1 < 2 * 2 ^ 2 by decide, ↓reduceIte] at hbgv hbfv
  exact ⟨lt_of_le_of_lt hbgv bsgs_coin_tail_lt_one, lt_of_le_of_lt hbfv bsgs_coin_tail_lt_one⟩

-- W1b: Exact `= 1` true-target input-noise shift witnesses (`B = 1` fair `±1` coins, `q = 2 ^ 84`,
-- `b = 4, ℓ = 21, k = 2, r = 2`, `m = ![1, 2]`, `m' = ![2, 2]`, `f(m') = ![0, 4] ≠ ![1, 3] = f(m)`)
-- for BGV (`BGV.bgvReencryptShift`) and BFV (`(BFV.delta q 5 : ℤ) • BFV.plainLift 1`).
private example :
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m' : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 2]
    let hcop : Nat.Coprime 5 (2 ^ 84) := by decide
    let δ_e : Negacyclic ℤ 2 := BGV.bgvReencryptShift hcop m m'
    let e_bfv : Negacyclic ℤ 2 :=
      (BFV.delta (2 ^ 84) 5 : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod 5) 2)
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := 2 ^ 84) 4 2 2 bsgsEvalPoly
      bsgsCoinVec bsgsCoinRkgLaws (bsgsCoinPoly.map (· + δ_e)) bsgsCoinVec m).succProbability = 1 ∧
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := 2 ^ 84) 4 2 2 bsgsEvalPoly
      bsgsCoinVec bsgsCoinRkgLaws (bsgsCoinPoly.map (· + e_bfv)) bsgsCoinVec m).succProbability =
      1 := by
  intro m m' hcop δ_e e_bfv
  have hp : ∀ e ∈ bsgsCoinPoly.support, ∀ idx, |e.coeffs idx| ≤ ((1 : ℕ) : ℤ) := fun _ he idx => by
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_bsgsCoin_le_one (ω idx)
  have hv : ∀ e ∈ bsgsCoinVec.support, ∀ i idx, |(e i).coeffs idx| ≤ ((1 : ℕ) : ℤ) :=
    fun _ he i idx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_bsgsCoin_le_one (ω (i, idx))
  have hm : ∀ e ∈ bsgsCoinMat.support, ∀ i j idx, |(e i j).coeffs idx| ≤ ((1 : ℕ) : ℤ) :=
    fun _ he i j idx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using
        abs_bsgsCoin_le_one (ω ((i, j), idx))
  have hrkg : rkgNoiseBound 2 2 1 (2 * 1) 1 1 1 1 = 90 := by
    norm_num [rkgNoiseBound, PublicKey.pkNoiseBound]
  have hbgv_dec : 2 * (BGV.bgvPolyEvalBSGSNoise 2 5 4 21 90 (5 / 2 + 5 * 1) 2 2
      bsgsEvalPoly.coeff + 2 * 5 * 1) < 2 ^ 84 := by
    rw [coeff_bsgsEvalPoly]
    decide
  have hne_bfv : bsgsEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) (m + 1) ≠
      bsgsEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m := by
    have hm1 : m + (1 : Negacyclic (ZMod 5) 2) = m' := by
      ext i
      fin_cases i <;> decide
    simpa only [hm1] using bsgsEvalPoly_eval_ne
  exact ⟨succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_shift_eq_one
      (B_s := 1) (B_pk := 1) (B_u := 1) (B_e1 := 1) (B_r := 1) (B_e2 := 1) (B_in := 1) (B_sm := 1)
      4 2 2 bsgsEvalPoly bsgsCoinVec bsgsCoinRkgLaws bsgsCoinPoly bsgsCoinVec m m' δ_e
      (fun _ _ => BGV.castPoly_smul_bgvReencryptShift hcop m m')
      (fun _ _ => bsgsEvalPoly_supp) (fun _ _ => bsgsEvalPoly_eval_ne)
      (fun _ _ _ => by norm_num) (by simpa only [hrkg] using hbgv_dec)
      (fun _ _ _ => hv) (fun _ _ _ => hv) (fun _ _ _ _ => hm) (fun _ _ _ _ => hm)
      (fun _ _ _ _ => hm) (fun _ _ _ => hm) (fun _ _ _ _ => hm) (fun _ _ _ => hm)
      (fun _ _ => hp) (fun _ _ => hv),
    succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_shift_eq_one
      (B_s := 1) (B_pk := 1) (B_u := 1) (B_e1 := 1) (B_r := 1) (B_e2 := 1) (B_in := 1) (B_sm := 1)
      4 2 2 bsgsEvalPoly bsgsCoinVec bsgsCoinRkgLaws bsgsCoinPoly bsgsCoinVec m 1
      bsgsEvalPoly_supp hne_bfv (fun _ => by norm_num)
      (by
        simpa only [hrkg, show (2 ^ 84) % 5 = 1 by decide] using
          bsgs_bfv_bsgs_hdec (by omega) (by omega) (by omega) (by omega))
      (fun _ => hv) (fun _ => hv) (fun _ _ => hm) (fun _ _ => hm) (fun _ _ => hm)
      (fun _ => hm) (fun _ _ => hm) (fun _ => hm) hp hv⟩

-- W2a: Closed `0`-binder boundary witnesses covering `d = 0` (BGV and BFV), BFV `t = 1`,
-- `k = 0, n = 0, b = ℓ = 0` (with live `δ_* = 1`), and BGV rejection (`= 1`) on `t = 0`, `t = 1`,
-- and non-coprime `t = 5, q = 5 * 2 ^ 10`.
private example :
    let f := bsgsEvalPoly
    let s0 : PMF (Fin 2 → Negacyclic ℤ 0) := PMF.pure 0
    let r0 : CollectiveRkgNoiseLaws 0 1 2 :=
      ⟨PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0⟩
    let e0 : PMF (Negacyclic ℤ 0) := PMF.pure 0
    let sm0 : PMF (Fin 2 → Negacyclic ℤ 0) := PMF.pure 0
    let s1 : PMF (Fin 2 → Negacyclic ℤ 2) := bsgsCoinVec
    let r1 : CollectiveRkgNoiseLaws 2 1 2 :=
      ⟨PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0⟩
    let e1 : PMF (Negacyclic ℤ 2) := bsgsCoinPoly
    let sN : PMF (Fin 0 → Negacyclic ℤ 2) := PMF.pure 0
    let rN : CollectiveRkgNoiseLaws 2 0 0 :=
      ⟨PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.pure 0⟩
    let smN : PMF (Fin 0 → Negacyclic ℤ 2) := PMF.pure 0
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := 17) 0 2 2 f s0 r0 e0 sm0
      (0 : Negacyclic (ZMod 5) 0)).succProbability = 0 ∧
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := 17) 0 2 2 f s0 r0 e0 sm0
      (0 : Negacyclic (ZMod 5) 0)).succProbability = 0 ∧
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := 17) 0 2 2 f s1 r1 e1 s1
      (0 : Negacyclic (ZMod 1) 2)).succProbability = 0 ∧
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := 17) 0 0 0 (0 : Polynomial ℤ) sN rN e1 smN
      (0 : Negacyclic (ZMod 5) 2)).succProbability = 0 ∧
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := 17) 0 0 0 (0 : Polynomial ℤ) sN rN e1 smN
      (0 : Negacyclic (ZMod 5) 2)).succProbability = 0 ∧
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := 17) 0 0 0 f s1 r1 e1 s1
      (0 : Negacyclic (ZMod 0) 2)).succProbability = 1 ∧
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := 17) 0 0 0 f s1 r1 e1 s1
      (0 : Negacyclic (ZMod 1) 2)).succProbability = 1 ∧
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := 5 * 2 ^ 10) 0 0 0 f s1 r1 e1 s1
      (0 : Negacyclic (ZMod 5) 2)).succProbability = 1 := by
  intro f s0 r0 e0 sm0 s1 r1 e1 sN rN smN
  have hgv0 := succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le (d := 0) (t := 5)
    (q := 17) (ℓ := 1) (n := 2) (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0)
    (B_in := 0) (B_sm := 0) (by decide) (by decide) 0 2 2 f s0 r0 e0 sm0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    1 1 1 1 1 1 1 1 1 1 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hfv0 := succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le (d := 0) (t := 5)
    (q := 17) (ℓ := 1) (n := 2) (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0)
    (B_in := 0) (B_sm := 0) 0 2 2 f s0 r0 e0 sm0 0
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
    (fun h => absurd (Or.inl rfl) h) 1 1 1 1 1 1 1 1 1 1
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
  have hfvt1 := succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le (d := 2) (t := 1)
    (q := 17) (ℓ := 1) (n := 2) (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0)
    (B_in := 0) (B_sm := 0) 0 2 2 f s1 r1 e1 s1 0
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) 1 1 1 1 1 1 1 1 1 1
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
  have hgvK0 := succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le (d := 2) (t := 5)
    (q := 17) (ℓ := 0) (n := 0) (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0)
    (B_in := 0) (B_sm := 0) (by decide) (by decide) 0 0 0 0 sN rN e1 smN 0
    (fun _ i _ => Polynomial.coeff_zero i) (fun _ h => by simp at h) (fun _ h => by simp at h)
    1 1 1 1 1 1 1 1 1 1 (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  have hfvK0 := succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le (d := 2) (t := 5)
    (q := 17) (ℓ := 0) (n := 0) (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0)
    (B_in := 0) (B_sm := 0) 0 0 0 0 sN rN e1 smN 0
    (fun _ i _ => Polynomial.coeff_zero i) (fun _ h => by simp at h) (fun _ h => by simp at h)
    1 1 1 1 1 1 1 1 1 1 (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨le_antisymm (by simpa using hgv0) zero_le, le_antisymm (by simpa using hfv0) zero_le,
    le_antisymm (by simpa using hfvt1) zero_le, le_antisymm (by simpa using hgvK0) zero_le,
    le_antisymm (by simpa using hfvK0) zero_le,
    succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_of_not_coprime_or_le_one
      0 0 0 (Or.inl (by decide)) f s1 r1 e1 s1 0,
    succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_of_not_coprime_or_le_one
      0 0 0 (Or.inl (by decide)) f s1 r1 e1 s1 0,
    succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_of_not_coprime_or_le_one
      0 0 0 (Or.inr (by decide)) f s1 r1 e1 s1 0⟩

-- W2b: Closed `0`-binder `B_s = 0` boundary witness dropping `u / e₀ / e₁ / e₂` tails (with
-- `bsgsCoinMat`, violating `B = 0` with probability `1`, and live `δ = 1` tails) on both BGV and
-- BFV at `n = 2, d = 2, t = 5, q = 2 ^ 84, b = 4, ℓ = 21`.
private example :
    let uL : PMF (Fin 2 → Fin 21 → Negacyclic ℤ 2) := bsgsCoinMat
    (thresholdRkgBgvPolyEvalBSGSDecodeErrorGame (q := 2 ^ 84) 4 2 2 bsgsEvalPoly
      (PMF.pure 0) ⟨PMF.pure 0, uL, uL, uL, PMF.pure 0, uL, PMF.pure 0⟩ (PMF.pure 0) (PMF.pure 0)
      (0 : Negacyclic (ZMod 5) 2)).succProbability = 0 ∧
    (thresholdRkgBfvPolyEvalBSGSDecodeErrorGame (q := 2 ^ 84) 4 2 2 bsgsEvalPoly
      (PMF.pure 0) ⟨PMF.pure 0, uL, uL, uL, PMF.pure 0, uL, PMF.pure 0⟩ (PMF.pure 0) (PMF.pure 0)
      (0 : Negacyclic (ZMod 5) 2)).succProbability = 0 := by
  intro uL
  have hzP : (PMF.pure (0 : Negacyclic ℤ 2)).toOuterMeasure
      {e | ¬ ∀ idx, |e.coeffs idx| ≤ ((0 : ℕ) : ℤ)} ≤ (0 : ℝ≥0) :=
    toOuterMeasure_bad_le_zero_of_supp fun _ h idx => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at h
      simp [h]
  have hzV : (PMF.pure (0 : Fin 2 → Negacyclic ℤ 2)).toOuterMeasure
      {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ ((0 : ℕ) : ℤ)} ≤ (0 : ℝ≥0) :=
    toOuterMeasure_bad_le_zero_of_supp fun _ h i idx => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at h
      simp [h]
  have hzM : (PMF.pure (0 : Fin 2 → Fin 21 → Negacyclic ℤ 2)).toOuterMeasure
      {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ ((0 : ℕ) : ℤ)} ≤ (0 : ℝ≥0) :=
    toOuterMeasure_bad_le_zero_of_supp fun _ h i j idx => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at h
      simp [h]
  have hgv := succProbability_thresholdRkgBgvPolyEvalBSGSDecodeErrorGame_le (d := 2) (t := 5)
    (q := 2 ^ 84) (ℓ := 21) (n := 2) (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0)
    (B_e2 := 0) (B_in := 0) (B_sm := 0) (by decide) (by decide) 4 2 2 bsgsEvalPoly
    (PMF.pure 0) ⟨PMF.pure 0, uL, uL, uL, PMF.pure 0, uL, PMF.pure 0⟩ (PMF.pure 0) (PMF.pure 0) 0
    (fun _ => bsgsEvalPoly_supp) (fun _ _ => by norm_num)
    (fun _ _ => by
      rw [coeff_bsgsEvalPoly]
      norm_num [rkgNoiseBound]
      decide)
    0 0 1 1 1 0 1 0 0 0 (fun _ _ => hzV) (fun _ _ => hzV)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ _ => hzM) (fun _ h => by simp at h) (fun _ _ => hzM) (fun _ _ => hzP) (fun _ _ => hzV)
  have hfv := succProbability_thresholdRkgBfvPolyEvalBSGSDecodeErrorGame_le (d := 2) (t := 5)
    (q := 2 ^ 84) (ℓ := 21) (n := 2) (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0)
    (B_e2 := 0) (B_in := 0) (B_sm := 0) 4 2 2 bsgsEvalPoly
    (PMF.pure 0) ⟨PMF.pure 0, uL, uL, uL, PMF.pure 0, uL, PMF.pure 0⟩ (PMF.pure 0) (PMF.pure 0) 0
    (fun _ => bsgsEvalPoly_supp) (fun _ _ => by norm_num)
    (fun _ _ => by
      have := bsgs_bfv_bsgs_hdec (B_ksk := 0) (B_s := 0) (B_in := 0) (B_sm := 0)
        (by omega) (by omega) (by omega) (by omega)
      simpa only [rkgNoiseBound, PublicKey.pkNoiseBound, mul_zero, zero_mul, add_zero] using this)
    0 0 1 1 1 0 1 0 0 0 (fun _ _ => hzV) (fun _ _ => hzV)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ _ => hzM) (fun _ h => by simp at h) (fun _ _ => hzM) (fun _ _ => hzP) (fun _ _ => hzV)
  exact ⟨le_antisymm (by simpa using hgv) zero_le, le_antisymm (by simpa using hfv) zero_le⟩

end Cslib.Crypto.RLWE.ThresholdFHE
