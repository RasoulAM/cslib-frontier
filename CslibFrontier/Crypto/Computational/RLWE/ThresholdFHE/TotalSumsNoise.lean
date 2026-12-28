/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.TotalSums
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Threshold Total-Sum Aggregations

Companion to `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.TotalSums`, formalizing bundled
collective key-switching key laws, probabilistic decoding-error games, tail union bounds,
independent sub-Gaussian specializations, and exact `= 1` true-target additive input-noise-shift
failure theorems for 1-round threshold RLWE total-sum aggregations across BGV, BFV, and CKKS
(additive `n`-of-`n` and Shamir `(k + 1)`-of-`n`). Background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012], [CheonKimKimSong2017], [Shamir1979], [Shoup2000Threshold], [Hoeffding1963],
[Vershynin2018].

## Scope

* Passive (honest-but-curious) model over `Negacyclic (ZMod q) (2 ^ m)` with independent `PMF` laws
  and no PPT witnesses. Distributed key-generation transcripts, active corruptions, adaptive
  committee selection, and runtime certificates are outside scope.
* **BGV coprimality (`Nat.Coprime t q`)**: following `CollectiveEvalKeyNoise`, both
  `totalSumBgvDecodeErrorGame` and `shamirTotalSumBgvDecodeErrorGame` fail closed (`PMF.pure true`,
  `succProbability = 1`) whenever `¬ Nat.Coprime t q` because `t`-scaled key shares leak the
  secret modulo any common divisor of `t` and `q`. Additive BGV tail bounds assume `hcop_tq`
  (Shamir derives it from `hm`, `hdec`, and primality), `_of_not_coprime` proves exact rejection,
  and `_shift_eq_one` holds unconditionally (Shamir guards its nontrivial hypotheses on
  `Nat.Coprime t q →`).
* **Shamir key separation**: matching `TotalSums`, all three Shamir games form `collectiveAutKey`
  from `n`-of-`n` additive shares `s` and decrypt via a separate `shamirShare hkn hnq r (∑ i, s i)`.
  Smudging tails are charged only on `i ∈ S` (`k + 1 ≤ S.card`).
* **Operators and guards**: BGV/BFV evaluate `SlotBatching.totalSum` (`rotKeys` + `swapKey`); CKKS
  evaluates rotation-only `RLWE.totalSumsCt` (no `swapKey`). None short-circuits to `PMF.pure false`
  on `n = 0` or `m = 0`. Rotation tails are guarded by `1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 →` (Shamir:
  `1 < m ∧ ℓ ≠ 0 →`), swap tails by `n ≠ 0 ∧ ℓ ≠ 0 →` (Shamir: `ℓ ≠ 0 →`), additive smudging
  tails in `*_le` by `n ≠ 0 →`, Shamir CKKS `*_le` / `*_le_of_subgaussian` nontrivial hypotheses by
  `m ≠ 0 →`, BGV/BFV modulus coverage by `n ≠ 0 → q ≤ 2 ^ (ℓ * b)` (Shamir: `q ≤ 2 ^ (ℓ * b)`),
  and CKKS coverage by `n ≠ 0 → 1 < m → q ≤ 2 ^ (ℓ * b)` (Shamir: `1 < m → q ≤ 2 ^ (ℓ * b)`).
* **Modulus and total division**: the 18 main tail, sub-Gaussian, and shift theorems derive
  `NeZero q` from `hdec`/`hnowrap` (or `[Fact q.Prime]` in Shamir); `totalSumBgvDecodeErrorGame`
  and its `_of_not_coprime` theorem take `[NeZero q]`. No positivity guard is placed on
  `σ_* : ℝ≥0` (`2 * Real.exp (-(B + 1)² / 0) = 2 * 1 = 2`, a valid trivial bound). Secret shares
  `sLaw` carry no norm bound.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `ThresholdFHE.CollectiveTotalSumKeys`, `ThresholdFHE.collectiveAutKeyLaw`,
  `ThresholdFHE.collectiveTotalSumsRotKeysLaw`, `ThresholdFHE.collectiveTotalSumKeysLaw`
* `ThresholdFHE.totalSumBfvDecodeErrorGame`, `ThresholdFHE.totalSumBgvDecodeErrorGame`,
  `ThresholdFHE.totalSumsCkksDecodeErrorGame`
* `ThresholdFHE.shamirTotalSumBfvDecodeErrorGame`,
  `ThresholdFHE.shamirTotalSumBgvDecodeErrorGame`,
  `ThresholdFHE.shamirTotalSumsCkksDecodeErrorGame`

## Main results

* `ThresholdFHE.succProbability_totalSumBfvDecodeErrorGame_le`,
  `ThresholdFHE.succProbability_totalSumBfvDecodeErrorGame_le_of_subgaussian`,
  `ThresholdFHE.succProbability_totalSumBfvDecodeErrorGame_shift_eq_one`
* `ThresholdFHE.succProbability_totalSumBgvDecodeErrorGame_of_not_coprime`,
  `ThresholdFHE.succProbability_totalSumBgvDecodeErrorGame_le`,
  `ThresholdFHE.succProbability_totalSumBgvDecodeErrorGame_le_of_subgaussian`,
  `ThresholdFHE.succProbability_totalSumBgvDecodeErrorGame_shift_eq_one`
* `ThresholdFHE.succProbability_totalSumsCkksDecodeErrorGame_le`,
  `ThresholdFHE.succProbability_totalSumsCkksDecodeErrorGame_le_of_subgaussian`,
  `ThresholdFHE.succProbability_totalSumsCkksDecodeErrorGame_shift_eq_one`
* `ThresholdFHE.succProbability_shamirTotalSumBfvDecodeErrorGame_le`,
  `ThresholdFHE.succProbability_shamirTotalSumBfvDecodeErrorGame_le_of_subgaussian`,
  `ThresholdFHE.succProbability_shamirTotalSumBfvDecodeErrorGame_shift_eq_one`
* `ThresholdFHE.succProbability_shamirTotalSumBgvDecodeErrorGame_of_not_coprime`,
  `ThresholdFHE.succProbability_shamirTotalSumBgvDecodeErrorGame_le`,
  `ThresholdFHE.succProbability_shamirTotalSumBgvDecodeErrorGame_le_of_subgaussian`,
  `ThresholdFHE.succProbability_shamirTotalSumBgvDecodeErrorGame_shift_eq_one`
* `ThresholdFHE.succProbability_shamirTotalSumsCkksDecodeErrorGame_le`,
  `ThresholdFHE.succProbability_shamirTotalSumsCkksDecodeErrorGame_le_of_subgaussian`,
  `ThresholdFHE.succProbability_shamirTotalSumsCkksDecodeErrorGame_shift_eq_one`

## References

Background references only.

* [G. Asharov et al., *Multiparty Computation with Low Communication, Computation and Interaction
  via Threshold FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, 2012.
* [D. Boneh et al., *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  JASA 58(301), pp. 13–30, 1963.
* [A. Shamir, *How to Share a Secret*][Shamir1979], CACM 22(11), pp. 612–613, 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220, 2000.
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018], Cambridge Univ. Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching Cslib.Probability ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Collective Total-Sum Key Bundle and Sampling Laws -/

/-- Bundled collective key-switching keys for `SlotBatching.totalSum`: `m - 1` power-of-two
rotation keys and one row-swap conjugation key over `Negacyclic (ZMod q) (2 ^ m)`. -/
structure CollectiveTotalSumKeys (m q ℓ : ℕ) where
  /-- Power-of-two Galois rotation keys (`5 ^ (2 ^ r)` for `r : Fin (m - 1)`). -/
  rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ
  /-- Row-swap conjugation key (`2 * 2 ^ m - 1`). -/
  swapKey : KeySwitchKey (2 ^ m) q ℓ

/-- Sampling law for a 1-round collective Galois automorphism key at noise scale `η` and odd
exponent `k`: draws a common uniform mask `a` and per-party errors `e ← errLaw`, then aggregates
`collectiveAutKeyShare` via `collectiveAutKey`. -/
@[expose] noncomputable def collectiveAutKeyLaw {d q ℓ n : ℕ} [NeZero q]
    (η b k : ℕ) (hk : Odd k) (s : Fin n → Negacyclic (ZMod q) d)
    (errLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) : PMF (KeySwitchKey d q ℓ) := do
  let a ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let e ← errLaw
  pure (collectiveAutKey a fun i =>
    collectiveAutKeyShare η b k hk a (s i) fun j => castPoly (e i j))

/-- Independent sampling law for `m - 1` power-of-two collective rotation keys at noise scale `η`
and exponents `kRot`. -/
@[expose] noncomputable def collectiveTotalSumsRotKeysLaw {m q ℓ n : ℕ} [NeZero q]
    (η b : ℕ) (kRot : Fin (m - 1) → ℕ) (hkRot : ∀ r, Odd (kRot r))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) :
    PMF (Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) :=
  Probability.PMF.pi fun r => collectiveAutKeyLaw η b (kRot r) (hkRot r) s (rotErrLaw r)

/-- Sampling law for `CollectiveTotalSumKeys`: draws `m - 1` independent collective rotation keys
at exponents `5 ^ (2 ^ r)` and one independent row-swap conjugation key at `2 * 2 ^ m - 1`. -/
@[expose] noncomputable def collectiveTotalSumKeysLaw {m q ℓ n : ℕ} [NeZero q]
    (η b : ℕ) (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) :
    PMF (CollectiveTotalSumKeys m q ℓ) := do
  let rotKeys ← collectiveTotalSumsRotKeysLaw η b
    (fun r => 5 ^ (2 ^ r.val)) (fun _ => Odd.pow odd_five) s rotErrLaw
  let swapKey ← collectiveAutKeyLaw η b (2 * 2 ^ m - 1)
    (odd_two_mul_two_pow_sub_one m) s swapErrLaw
  pure ⟨rotKeys, swapKey⟩

private def IsCollectiveAutKey {d q ℓ n : ℕ} (η b k : ℕ) (hk : Odd k) (B_e : ℕ)
    (s : Fin n → Negacyclic (ZMod q) d) (key : KeySwitchKey d q ℓ) : Prop :=
  ∃ (a : Fin ℓ → Negacyclic (ZMod q) d) (e : Fin n → Fin ℓ → Negacyclic ℤ d),
    key = collectiveAutKey a (fun i =>
      collectiveAutKeyShare η b k hk a (s i) fun j => castPoly (e i j)) ∧
    ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)

private theorem toOuterMeasure_collectiveAutKeyLaw_bad_le {d q ℓ n B_e : ℕ} [NeZero q]
    (η b k : ℕ) (hk : Odd k) (s : Fin n → Negacyclic (ZMod q) d)
    (errLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) {δ : ℝ≥0}
    (herr : n ≠ 0 ∧ ℓ ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ) :
    (collectiveAutKeyLaw η b k hk s errLaw).toOuterMeasure
      {key | ¬ IsCollectiveAutKey η b k hk B_e s key} ≤
      ((if n = 0 ∨ ℓ = 0 then 0 else δ : ℝ≥0) : ℝ≥0∞) := by
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  by_cases h0 : n = 0 ∨ ℓ = 0
  · refine (PMF.toOuterMeasure_bind_le errLaw _ _ (error := 0) fun e => ?_).trans_eq (by simp [h0])
    have hok : IsCollectiveAutKey η b k hk B_e s (collectiveAutKey a fun i =>
        collectiveAutKeyShare η b k hk a (s i) fun j => castPoly (e i j)) :=
      ⟨a, e, rfl, fun i j => by
        rcases h0 with rfl | rfl
        · exact i.elim0
        · exact j.elim0⟩
    change (PMF.pure _).toOuterMeasure {key | ¬ IsCollectiveAutKey η b k hk B_e s key} ≤ 0
    rw [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, ite_eq_right (not_not.mpr hok)]
  · push Not at h0
    refine (toOuterMeasure_bind_tail_le errLaw _
      (fun e => ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)) _ (err := 0) (herr h0)
      fun e he => ?_).trans_eq (by simp [h0.1, h0.2])
    have hmem : collectiveAutKey a (fun i =>
        collectiveAutKeyShare η b k hk a (s i) fun j => castPoly (e i j)) ∉
        {key | ¬ IsCollectiveAutKey η b k hk B_e s key} := not_not.mpr ⟨a, e, rfl, he⟩
    change (PMF.pure _).toOuterMeasure {key | ¬ IsCollectiveAutKey η b k hk B_e s key} ≤
      ((0 : ℝ≥0) : ℝ≥0∞)
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hmem]
    rfl

private theorem toOuterMeasure_collectiveTotalSumsRotKeysLaw_bind_le {m q ℓ n B_e : ℕ} [NeZero q]
    (η b : ℕ) (kRot : Fin (m - 1) → ℕ) (hkRot : ∀ r, Odd (kRot r))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (cont : (Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) → PMF Bool) {δ_rot errRest : ℝ≥0}
    (hrot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hgood : ∀ rotKeys, (∀ r, IsCollectiveAutKey η b (kRot r) (hkRot r) B_e s (rotKeys r)) →
      (cont rotKeys).toOuterMeasure ev ≤ errRest) :
    ((collectiveTotalSumsRotKeysLaw η b kRot hkRot s rotErrLaw).bind cont).toOuterMeasure ev ≤
      (((if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        errRest : ℝ≥0) : ℝ≥0∞) := by
  refine toOuterMeasure_bind_tail_le _ cont
    (fun rks => ∀ r, IsCollectiveAutKey η b (kRot r) (hkRot r) B_e s (rks r)) ev ?_ hgood
  refine (MeasureTheory.OuterMeasure.mono _ (fun _ h => not_forall.mp h)).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ fun r =>
      {key | ¬ IsCollectiveAutKey η b (kRot r) (hkRot r) B_e s key}).trans ?_)
  refine (Finset.sum_le_sum fun r _ => toOuterMeasure_collectiveAutKeyLaw_bad_le η b (kRot r)
    (hkRot r) s (rotErrLaw r) fun ⟨hn, hℓ⟩ => hrot ⟨by
      have := r.isLt
      omega, hn, hℓ⟩ r).trans_eq ?_
  by_cases htriv : m ≤ 1 ∨ n = 0 ∨ ℓ = 0
  · rcases htriv with hm1 | hn0 | hℓ0
    · simp [hm1, show m - 1 = 0 by omega]
    · simp [hn0]
    · simp [hℓ0]
  · push Not at htriv
    simp [show ¬ m ≤ 1 by omega, htriv.2.1, htriv.2.2, ENNReal.coe_mul, ENNReal.coe_natCast]

private theorem toOuterMeasure_encSmudg_bind_le {d q n : ℕ} [NeZero q]
    (vLaw : PMF (Negacyclic ℤ d)) (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (goodV : Negacyclic ℤ d → Prop) (goodSm : (Fin n → Negacyclic ℤ d) → Prop) (ev : Set Bool)
    (out : Negacyclic (ZMod q) d → Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) → Bool)
    {δ_v δ_sm : ℝ≥0} (hv : vLaw.toOuterMeasure {v | ¬ goodV v} ≤ δ_v)
    (hsm : smudgLaw.toOuterMeasure {e | ¬ goodSm e} ≤ δ_sm)
    (hclean : ∀ a v e_sm, goodV v → goodSm e_sm → out a v e_sm ∉ ev) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      vLaw.bind fun v => smudgLaw.map fun e_sm => out a v e_sm).toOuterMeasure ev ≤
      ((δ_v + δ_sm : ℝ≥0) : ℝ≥0∞) :=
  PMF.toOuterMeasure_bind_le _ _ _ (error := ((δ_v + δ_sm : ℝ≥0) : ℝ≥0∞)) fun a =>
    toOuterMeasure_bind_tail_le vLaw _ goodV ev hv fun v hv' =>
      (toOuterMeasure_bind_tail_le smudgLaw (fun e_sm => PMF.pure (out a v e_sm))
        goodSm ev (err := 0) hsm fun e_sm hsm' => by
          rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (hclean a v e_sm hv' hsm')]
          rfl).trans_eq (by rw [add_zero])

private theorem toOuterMeasure_totalSumKeys_enc_le {m q ℓ n B_e : ℕ} [NeZero q] (η b : ℕ)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (goodV : Negacyclic ℤ (2 ^ m) → Prop) (goodSm : (Fin n → Negacyclic ℤ (2 ^ m)) → Prop)
    (ev : Set Bool) (out : CollectiveTotalSumKeys m q ℓ → Negacyclic (ZMod q) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → (Fin n → Negacyclic ℤ (2 ^ m)) → Bool) {δ_rot δ_swap δ_v δ_sm : ℝ≥0}
    (hrot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hswap : n ≠ 0 ∧ ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_swap)
    (hv : vLaw.toOuterMeasure {v | ¬ goodV v} ≤ δ_v)
    (hsm : smudgLaw.toOuterMeasure {e | ¬ goodSm e} ≤ δ_sm)
    (hclean : ∀ (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
      (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
      (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
      (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
      a_in v_in e_sm, (∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_e : ℤ)) →
      (∀ i j idx, |(e_swap i j).coeffs idx| ≤ (B_e : ℤ)) → goodV v_in → goodSm e_sm →
      out ⟨fun r => collectiveAutKey (a_rot r) fun i =>
            collectiveAutKeyShare η b (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (a_rot r) (s i)
              fun j => castPoly (e_rot r i j),
          collectiveAutKey a_swap fun i =>
            collectiveAutKeyShare η b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) a_swap
              (s i) fun j => castPoly (e_swap i j)⟩ a_in v_in e_sm ∉ ev) :
    ((collectiveTotalSumKeysLaw η b s rotErrLaw swapErrLaw).bind fun keys =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        vLaw.bind fun v => smudgLaw.map fun e_sm => out keys a v e_sm).toOuterMeasure ev ≤
      (((if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        (if n = 0 ∨ ℓ = 0 then 0 else δ_swap) + (δ_v + δ_sm) : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [collectiveTotalSumKeysLaw]
  let cont := fun keys : CollectiveTotalSumKeys m q ℓ =>
    (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
      vLaw.bind fun v => smudgLaw.map fun e_sm => out keys a v e_sm
  have hrew : ((collectiveTotalSumsRotKeysLaw η b (fun r => 5 ^ 2 ^ r.val)
      (fun _ => Odd.pow odd_five) s rotErrLaw).bind fun rotKeys =>
      (collectiveAutKeyLaw η b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s swapErrLaw).bind
        fun swapKey => PMF.pure ⟨rotKeys, swapKey⟩).bind cont =
      (collectiveTotalSumsRotKeysLaw η b (fun r => 5 ^ 2 ^ r.val)
        (fun _ => Odd.pow odd_five) s rotErrLaw).bind fun rotKeys =>
        (collectiveAutKeyLaw η b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s swapErrLaw).bind
          fun swapKey => cont ⟨rotKeys, swapKey⟩ := by simp only [PMF.bind_bind, PMF.pure_bind]
  refine (congrArg (fun p => p.toOuterMeasure ev) hrew).trans_le ?_
  refine (toOuterMeasure_collectiveTotalSumsRotKeysLaw_bind_le η b _ _ s rotErrLaw ev _
    hrot fun rotKeys hrot' => toOuterMeasure_bind_tail_le _ _
      (IsCollectiveAutKey η b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) B_e s) ev
      (toOuterMeasure_collectiveAutKeyLaw_bad_le η b _ _ s swapErrLaw hswap)
      fun swapKey hswap' => by
        choose a_rot e_rot hrot_eq he_rot using hrot'
        obtain ⟨a_swap, e_swap, hswap_eq, he_swap⟩ := hswap'
        refine toOuterMeasure_encSmudg_bind_le vLaw smudgLaw goodV goodSm ev _ hv hsm
          fun a_in v_in e_sm hv' hsm' => ?_
        simpa only [show rotKeys = fun r => collectiveAutKey (a_rot r) _ from funext hrot_eq,
          hswap_eq] using hclean a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm'
    ).trans_eq (by
      push_cast
      ring)

private theorem toOuterMeasure_totalSumsRot_enc_le {m q ℓ n B_e : ℕ} [NeZero q] (b : ℕ)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (goodE : Negacyclic ℤ (2 ^ m) → Prop) (goodSm : (Fin n → Negacyclic ℤ (2 ^ m)) → Prop)
    (ev : Set Bool) (out : (Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) → Negacyclic (ZMod q) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → (Fin n → Negacyclic ℤ (2 ^ m)) → Bool) {δ_rot δ_v δ_sm : ℝ≥0}
    (hrot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hv : errLaw.toOuterMeasure {e | ¬ goodE e} ≤ δ_v)
    (hsm : smudgLaw.toOuterMeasure {e | ¬ goodSm e} ≤ δ_sm)
    (hclean : ∀ (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
      (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)) a_in e_in e_sm,
      (∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_e : ℤ)) → goodE e_in → goodSm e_sm →
      out (fun r => collectiveAutKey (a_rot r) fun i =>
        collectiveAutKeyShare 1 b (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (a_rot r) (s i) fun j => castPoly (e_rot r i j))
        a_in e_in e_sm ∉ ev) :
    ((collectiveTotalSumsRotKeysLaw 1 b
      (fun r => Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (fun r => odd_powMod_five m (2 ^ r.val))
      s rotErrLaw).bind fun rotKeys =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        errLaw.bind fun e => smudgLaw.map fun e_sm => out rotKeys a e e_sm).toOuterMeasure ev ≤
      (((if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        (δ_v + δ_sm) : ℝ≥0) : ℝ≥0∞) :=
  toOuterMeasure_collectiveTotalSumsRotKeysLaw_bind_le 1 b _ _ s rotErrLaw ev _ hrot
    fun rotKeys hrot' => by
      choose a_rot e_rot hrot_eq he_rot using hrot'
      refine toOuterMeasure_encSmudg_bind_le errLaw smudgLaw goodE goodSm ev _ hv hsm
        fun a_in e_in e_sm he' hsm' => ?_
      simpa only [show rotKeys = fun r => collectiveAutKey (a_rot r) _ from funext hrot_eq]
        using hclean a_rot e_rot a_in e_in e_sm he_rot he' hsm'

private theorem bfv_shift_sum_ne {m t : ℕ} (hm : 1 ≤ m)
    (u δu : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hδu : ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), δu r c ≠ 0) :
    (fun _ _ => ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), (u + δu) r c) ≠
      (fun _ _ => ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c :
        Fin 2 → Fin (2 ^ m / 2) → ZMod t) := fun heq => by
  have h0 := congrFun (congrFun heq 0) ⟨0, halfDim_pos hm⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, add_eq_left] at h0
  exact hδu h0

private theorem bgv_castPoly_shift_mu {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    {ζ : ZMod t} (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hmod : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u - (q : ZMod t) • castPoly 1) :
    castPoly (q := t) v = (batchEquiv hm ζ hprim).symm (u - fun _ _ => (q : ZMod t)) := by
  have hq : (batchEquiv hm ζ hprim).symm (fun _ _ => (q : ZMod t)) =
      (q : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ m)) := by
    change (batchEquiv hm ζ hprim).symm (q : Fin 2 → Fin (2 ^ m / 2) → ZMod t) = _
    rw [map_natCast, Nat.cast_smul_eq_nsmul (ZMod t) q, nsmul_eq_mul, mul_one]
  simpa only [map_one, map_sub, hq] using hmod

private theorem totalSum_bgv_shift_sum {m t q : ℕ} (hm : 1 ≤ m)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), (u - fun _ _ => (q : ZMod t) :
      Fin 2 → Fin (2 ^ m / 2) → ZMod t) r c =
      (∑ r, ∑ c, u r c) - (q : ZMod t) * (2 ^ m : ZMod t) := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h2 : ((2 : ℕ) : ZMod t) * ((2 ^ m / 2 : ℕ) : ZMod t) = (2 ^ m : ZMod t) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (dvd_pow_self 2 (by omega : m ≠ 0)),
      Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, h2, mul_comm]

private theorem totalSum_bgv_shift_ne {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    {ζ : ZMod t} (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hcop_tq : Nat.Coprime t q)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    (fun _ _ => (∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c) -
      (q : ZMod t) * (2 ^ m : ZMod t)) ≠
      (fun _ _ => ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c :
        Fin 2 → Fin (2 ^ m / 2) → ZMod t) := by
  have hdvd : ¬ t ∣ q * 2 ^ m := fun h => by
    rcases (Fact.out : t.Prime).dvd_mul.mp h with hq | h2
    · exact ((Fact.out : t.Prime).coprime_iff_not_dvd.mp hcop_tq) hq
    · exact ne_two_of_isPrimitiveRoot hprim ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
        ((Fact.out : t.Prime).dvd_of_dvd_pow h2))
  have hne := BGV.sub_natSmul_ne_self_of_not_dvd (d := 2 ^ m) (t := t) (q := q * 2 ^ m)
    (Negacyclic.ofCoeffs fun _ => ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c) 1
    ⟨0, by positivity⟩ (by simp [Negacyclic.coeffs_one]) hdvd
  intro heq
  refine hne (Negacyclic.ext (funext fun idx => ?_))
  have h0 := congrFun (congrFun heq 0) ⟨0, halfDim_pos hm⟩
  by_cases h : idx.val = 0
  · simpa only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Negacyclic.coeffs_ofCoeffs,
      Negacyclic.coeffs_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h, ↓reduceIte, mul_one,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h0
  · simp [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Negacyclic.coeffs_one, h]

private theorem ckks_embedInt_add_shift {m B_v shift : ℕ} {Δ ε_m : ℝ} (hΔ : 0 < Δ)
    (v_in e_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hm_in : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (he_in : ∀ idx, |e_in.coeffs idx| ≤ (B_v : ℤ)) (j : Fin (2 ^ m / 2)) :
    ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (v_in + (e_in + (shift : ℤ) • 1)) j -
        (Δ : ℂ) * (z j + (shift : ℂ) / (Δ : ℂ))‖ ≤ ε_m + (2 ^ m : ℝ) * (B_v : ℝ) := by
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hrew : CKKS.embedInt (pow_ne_zero m two_ne_zero) (v_in + (e_in + (shift : ℤ) • 1)) j -
      (Δ : ℂ) * (z j + (shift : ℂ) / (Δ : ℂ)) =
      (CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j) +
        CKKS.embedInt (pow_ne_zero m two_ne_zero) e_in j := by
    simp only [map_add, Pi.add_apply, show (shift : ℤ) • (1 : Negacyclic ℤ (2 ^ m)) =
      (shift : Negacyclic ℤ (2 ^ m)) by simp, map_natCast, Pi.natCast_apply, mul_add,
      mul_div_cancel₀ _ hΔC]
    ring
  rw [hrew]
  exact (norm_add_le _ _).trans (add_le_add (hm_in j) (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) e_in
        (fun idx => by exact_mod_cast he_in idx) j))

private theorem bfv_shift_phase_eq {m t q B_v : ℕ} [Fact t.Prime] (hm : 1 ≤ m) {ζ : ZMod t}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (s : Negacyclic (ZMod q) (2 ^ m))
    (a_in : Negacyclic (ZMod q) (2 ^ m)) (v_in : Negacyclic ℤ (2 ^ m))
    (u δu : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hv : ∀ idx, |(v_in - (BFV.delta q t : ℤ) •
      BFV.plainLift ((batchEquiv hm ζ hprim).symm δu)).coeffs idx| ≤ (B_v : ℤ)) :
    let m1 := (batchEquiv hm ζ hprim).symm u
    let m2 := (batchEquiv hm ζ hprim).symm δu
    let v0 := v_in - (BFV.delta q t : ℤ) • BFV.plainLift m2
    let vEff := v0 - ((q % t : ℕ) : ℤ) • BFV.addWrap m1 m2
    (BFV.encrypt t s a_in v_in m1).phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm (u + δu)) + vEff)
      ∧ ∀ idx, |vEff.coeffs idx| ≤ ((B_v + q % t : ℕ) : ℤ) := by
  intro m1 m2 v0 vEff
  obtain ⟨hph, hv_eff⟩ := BFV.phase_encrypt_add_shift (q := q) s a_in v0 hv m1 m2
  rw [sub_add_cancel, ← map_add] at hph
  exact ⟨hph, hv_eff⟩

private theorem ckks_shift_sum_norm {m shift : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ) :
    ‖(∑ r : Fin (2 ^ m / 2), (z r + (shift : ℂ) / (Δ : ℂ))) -
        ∑ r : Fin (2 ^ m / 2), z r‖ =
      ((2 ^ m / 2 : ℕ) : ℝ) * (shift : ℝ) / Δ := by
  rw [Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_natCast, Complex.norm_of_nonneg hΔ.le, mul_div_assoc]

/-! ### 2. Additive `n`-of-`n` Threshold Total-Sum Decoding-Error Games -/

/-- Additive `n`-of-`n` threshold BFV `SlotBatching.totalSum` decoding-error game against target
`fun _ _ => ∑ r, ∑ c, u r c`. -/
@[expose] noncomputable def totalSumBfvDecodeErrorGame {m t q ℓ n : ℕ} [NeZero q] [Fact t.Prime]
    (hm : 1 ≤ m) (b : ℕ) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) (vLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    Game := do
  let s ← sLaw
  let keys ← collectiveTotalSumKeysLaw 1 b s rotErrLaw swapErrLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v_in ← vLaw
  let e_sm ← smudgLaw
  let ctOut := totalSum b ℓ keys.rotKeys keys.swapKey
    (BFV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
  pure (decide (batchEquiv hm ζ hprim
    (bfvDecrypt t Finset.univ ctOut fun i => bfvPartial ctOut (s i) (e_sm i)) ≠
      fun _ _ => ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c))

/-- Tail union bound for `totalSumBfvDecodeErrorGame` (derives `NeZero q` from `hdec`). -/
theorem succProbability_totalSumBfvDecodeErrorGame_le {m t q ℓ n b B_e B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b)) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) +
        n * B_sm) + (q % t) * (2 ^ m * (t - 1))) < q) {δ_rot δ_swap δ_v δ_sm : ℝ≥0}
    (hrot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hswap : n ≠ 0 ∧ ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_swap)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : n ≠ 0 →
      smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (totalSumBfvDecodeErrorGame hm b ζ hprim sLaw rotErrLaw swapErrLaw vLaw smudgLaw u
      ).succProbability ≤
      (if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        (if n = 0 ∨ ℓ = 0 then 0 else δ_swap) + (δ_v + if n = 0 then 0 else δ_sm) := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have hsm' : smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤
      ((if n = 0 then 0 else δ_sm : ℝ≥0) : ℝ≥0∞) := by
    by_cases hn0 : n = 0
    · subst hn0
      simpa only [↓reduceIte] using toOuterMeasure_bad_le_zero_of_supp (p := smudgLaw)
        fun _ _ i => i.elim0
    · simpa only [hn0, ↓reduceIte] using hsm hn0
  unfold totalSumBfvDecodeErrorGame
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_totalSumKeys_enc_le 1 b s rotErrLaw swapErrLaw vLaw smudgLaw _ _ {true} _
        hrot hswap hv hsm' fun a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm_e =>
          by
            let ctOut := totalSum b ℓ
              (fun r => collectiveAutKey (a_rot r) fun i => collectiveAutKeyShare 1 b
                (5 ^ 2 ^ r.val) (Odd.pow odd_five) (a_rot r) (s i) fun j => castPoly (e_rot r i j))
              (collectiveAutKey a_swap fun i => collectiveAutKeyShare 1 b (2 * 2 ^ m - 1)
                (odd_two_mul_two_pow_sub_one m) a_swap (s i) fun j => castPoly (e_swap i j))
              (BFV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
            have hok : batchEquiv hm ζ hprim
                (bfvDecrypt t Finset.univ ctOut fun i => bfvPartial ctOut (s i) (e_sm i)) =
                fun _ _ => ∑ r, ∑ c, u r c :=
              funext fun row => funext fun col =>
                batchEquiv_threshold_totalSum_bfvDecrypt hm ζ hprim hq s a_rot e_rot _
                  (fun _ _ => rfl) he_rot a_swap e_swap _ (fun _ => rfl) he_swap _ u v_in e_sm
                  (BFV.phase_encrypt t _ a_in v_in _) hv' hsm_e hdec row col
            exact fun h => (decide_eq_true_eq.mp (Set.mem_singleton_iff.mp h)) hok

/-- Sub-Gaussian tail specialization of `succProbability_totalSumBfvDecodeErrorGame_le`. -/
theorem succProbability_totalSumBfvDecodeErrorGame_le_of_subgaussian {m t q ℓ n b B_e B_v B_sm : ℕ}
    [Fact t.Prime] {Ω_rot Ω_swap Ω_v Ω_sm : Type*} [Finite Ω_rot] [Finite Ω_swap] [Finite Ω_v]
    [Finite Ω_sm] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot] [MeasurableSpace Ω_swap]
    [MeasurableSingletonClass Ω_swap] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (val_rot : Ω_rot → ℤ)
    (σ_rot : ℝ≥0) (μ_swap : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ)
    (σ_swap : ℝ≥0) (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_rot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r p,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot r p).toMeasure)
    (hsub_swap : n ≠ 0 ∧ ℓ ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : ∀ p, HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) +
        n * B_sm) + (q % t) * (2 ^ m * (t - 1))) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (totalSumBfvDecodeErrorGame hm b ζ hprim sLaw
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω i j =>
        Negacyclic.ofCoeffs fun idx => val_rot (ω ((i, j), idx)))
      ((Probability.PMF.pi μ_swap).map fun ω i j =>
        Negacyclic.ofCoeffs fun idx => val_swap (ω ((i, j), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      u).succProbability ≤
      (if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
      (if n = 0 ∨ ℓ = 0 then 0 else Real.toNNReal (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       Real.toNNReal (((n * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  (succProbability_totalSumBfvDecodeErrorGame_le hm ζ hprim hq sLaw _ _ _ _ u hdec
    (fun h r => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot r) val_rot σ_rot B_e (hsub_rot h r))
    (fun h => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le μ_swap val_swap σ_swap B_e (hsub_swap h))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun _ => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le μ_sm val_sm σ_sm B_sm hsub_sm)).trans_eq
    (by by_cases hn : n = 0 <;> simp [hn])

/-- Exact `= 1` true-target failure for `totalSumBfvDecodeErrorGame` under a plaintext-step shift
whose total slot sum `∑ r, ∑ c, δu r c` is nonzero. -/
theorem succProbability_totalSumBfvDecodeErrorGame_shift_eq_one {m t q ℓ n b B_e B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b)) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (u δu : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (hδu : ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), δu r c ≠ 0)
    (hrot_supp : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r, ∀ e ∈ (rotErrLaw r).support,
      ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ))
    (hswap_supp : n ≠ 0 ∧ ℓ ≠ 0 → ∀ e ∈ swapErrLaw.support,
      ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (2 ^ m * (B_v + q % t) +
        (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) + n * B_sm) +
        (q % t) * (2 ^ m * (t - 1))) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) :=
      (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm δu)
    (totalSumBfvDecodeErrorGame hm b ζ hprim sLaw rotErrLaw swapErrLaw
      (vLaw.map fun v => v + shift) smudgLaw u).succProbability = 1 := by
  intro _ shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold totalSumBfvDecodeErrorGame
  refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
    (toOuterMeasure_totalSumKeys_enc_le (δ_rot := 0) (δ_swap := 0) (δ_v := 0) (δ_sm := 0) 1 b s
      rotErrLaw swapErrLaw _ smudgLaw (fun v => ∀ idx, |(v - shift).coeffs idx| ≤ (B_v : ℤ)) _
      {false} _ (fun h r => toOuterMeasure_bad_le_zero_of_supp (hrot_supp h r))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hswap_supp h))
      (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) vLaw shift hv_supp)
      (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
      fun a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm' => by
        obtain ⟨hph, hv_eff⟩ := bfv_shift_phase_eq hm hprim (∑ i, s i) a_in v_in u δu hv'
        have hok : batchEquiv hm ζ hprim
            (bfvDecrypt t Finset.univ _ fun i => bfvPartial _ (s i) (e_sm i)) =
            fun _ _ => ∑ r, ∑ c, (u + δu) r c :=
          funext fun row => funext fun col =>
            batchEquiv_threshold_totalSum_bfvDecrypt hm ζ hprim hq s a_rot e_rot _ (fun _ _ => rfl)
              he_rot a_swap e_swap _ (fun _ => rfl) he_swap _ (u + δu) _ e_sm hph hv_eff hsm'
              hdec row col
        rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
        exact fun h => bfv_shift_sum_ne hm u δu hδu (hok.symm.trans h)
    ).trans (by simp)).trans (by simp)

/-- Additive `n`-of-`n` threshold BGV `SlotBatching.totalSum` decoding-error game: fails closed
with `PMF.pure true` whenever `¬ Nat.Coprime t q`. -/
@[expose] noncomputable def totalSumBgvDecodeErrorGame {m t q ℓ n : ℕ} [NeZero q] [Fact t.Prime]
    (hm : 1 ≤ m) (b : ℕ) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) (vLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game :=
  if Nat.Coprime t q then do
    let s ← sLaw
    let keys ← collectiveTotalSumKeysLaw t b s rotErrLaw swapErrLaw
    let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
    let v_in ← vLaw
    let e_sm ← smudgLaw
    let ctOut := totalSum b ℓ keys.rotKeys keys.swapKey
      (BGV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
    pure (decide (batchEquiv hm ζ hprim
      (bgvDecrypt t Finset.univ ctOut fun i => bgvPartial t ctOut (s i) (e_sm i)) ≠
        fun _ _ => ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c))
  else PMF.pure true

/-- When `¬ Nat.Coprime t q`, `totalSumBgvDecodeErrorGame` fails closed with probability `1`. -/
theorem succProbability_totalSumBgvDecodeErrorGame_of_not_coprime {m t q ℓ n : ℕ} [NeZero q]
    [Fact t.Prime] (hm : 1 ≤ m) (b : ℕ) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hncop : ¬ Nat.Coprime t q) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) (vLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    (totalSumBgvDecodeErrorGame hm b ζ hprim sLaw rotErrLaw swapErrLaw vLaw smudgLaw u
      ).succProbability = 1 := by
  rw [totalSumBgvDecodeErrorGame, ite_eq_right hncop, Game.succProbability_pure_true]

/-- Tail union bound for `totalSumBgvDecodeErrorGame` under `Nat.Coprime t q`. -/
theorem succProbability_totalSumBgvDecodeErrorGame_le {m t q ℓ n b B_e B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hcop_tq : Nat.Coprime t q) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (2 ^ m * (t / 2 + t * B_v) +
        (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t + n * t * B_sm) < q)
    {δ_rot δ_swap δ_v δ_sm : ℝ≥0}
    (hrot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hswap : n ≠ 0 ∧ ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_swap)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : n ≠ 0 →
      smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (totalSumBgvDecodeErrorGame hm b ζ hprim sLaw rotErrLaw swapErrLaw vLaw smudgLaw u
      ).succProbability ≤
      (if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        (if n = 0 ∨ ℓ = 0 then 0 else δ_swap) + (δ_v + if n = 0 then 0 else δ_sm) := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have hsm' : smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤
      ((if n = 0 then 0 else δ_sm : ℝ≥0) : ℝ≥0∞) := by
    by_cases hn0 : n = 0
    · subst hn0
      simpa only [↓reduceIte] using toOuterMeasure_bad_le_zero_of_supp (p := smudgLaw)
        fun _ _ i => i.elim0
    · simpa only [hn0, ↓reduceIte] using hsm hn0
  dsimp only [totalSumBgvDecodeErrorGame]
  rw [ite_eq_left hcop_tq]
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_totalSumKeys_enc_le t b s rotErrLaw swapErrLaw vLaw smudgLaw _ _ {true} _
        hrot hswap hv hsm' fun a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm_e =>
          by
            let mIn := (batchEquiv hm ζ hprim).symm u
            let ctOut := totalSum b ℓ
              (fun r => collectiveAutKey (a_rot r) fun i => collectiveAutKeyShare t b
                (5 ^ 2 ^ r.val) (Odd.pow odd_five) (a_rot r) (s i) fun j => castPoly (e_rot r i j))
              (collectiveAutKey a_swap fun i => collectiveAutKeyShare t b (2 * 2 ^ m - 1)
                (odd_two_mul_two_pow_sub_one m) a_swap (s i) fun j => castPoly (e_swap i j))
              (BGV.encrypt t (∑ i, s i) a_in v_in mIn)
            have hok : batchEquiv hm ζ hprim
                (bgvDecrypt t Finset.univ ctOut fun i => bgvPartial t ctOut (s i) (e_sm i)) =
                fun _ _ => ∑ r, ∑ c, u r c :=
              funext fun row => funext fun col =>
                batchEquiv_threshold_totalSum_bgvDecrypt hm ζ hprim hq s a_rot e_rot _
                  (fun _ _ => rfl) he_rot a_swap e_swap _ (fun _ => rfl) he_swap _
                  (centerLiftPoly mIn + (t : ℤ) • v_in) u e_sm
                  (BGV.phase_encrypt t _ a_in v_in mIn)
                  (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
                  (BGV.abs_encrypt_phase_le mIn hv') hsm_e hdec row col
            exact fun h => (decide_eq_true_eq.mp (Set.mem_singleton_iff.mp h)) hok

/-- Sub-Gaussian tail specialization of `succProbability_totalSumBgvDecodeErrorGame_le`. -/
theorem succProbability_totalSumBgvDecodeErrorGame_le_of_subgaussian {m t q ℓ n b B_e B_v B_sm : ℕ}
    [Fact t.Prime] {Ω_rot Ω_swap Ω_v Ω_sm : Type*} [Finite Ω_rot] [Finite Ω_swap] [Finite Ω_v]
    [Finite Ω_sm] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot] [MeasurableSpace Ω_swap]
    [MeasurableSingletonClass Ω_swap] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hcop_tq : Nat.Coprime t q)
    (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b)) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (val_rot : Ω_rot → ℤ)
    (σ_rot : ℝ≥0) (μ_swap : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ)
    (σ_swap : ℝ≥0) (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_rot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r p,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot r p).toMeasure)
    (hsub_swap : n ≠ 0 ∧ ℓ ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : ∀ p, HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (2 ^ m * (t / 2 + t * B_v) +
        (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t + n * t * B_sm) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (totalSumBgvDecodeErrorGame hm b ζ hprim sLaw
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω i j =>
        Negacyclic.ofCoeffs fun idx => val_rot (ω ((i, j), idx)))
      ((Probability.PMF.pi μ_swap).map fun ω i j =>
        Negacyclic.ofCoeffs fun idx => val_swap (ω ((i, j), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      u).succProbability ≤
      (if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
      (if n = 0 ∨ ℓ = 0 then 0 else Real.toNNReal (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       Real.toNNReal (((n * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  (succProbability_totalSumBgvDecodeErrorGame_le hm ζ hprim hcop_tq hq sLaw _ _ _ _ u hdec
    (fun h r => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot r) val_rot σ_rot B_e (hsub_rot h r))
    (fun h => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le μ_swap val_swap σ_swap B_e (hsub_swap h))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun _ => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le μ_sm val_sm σ_sm B_sm hsub_sm)).trans_eq
    (by by_cases hn : n = 0 <;> simp [hn])

/-- Unconditional exact `= 1` true-target failure for `totalSumBgvDecodeErrorGame` under the
`⌊q / t⌋ • 1` input-noise shift. -/
theorem succProbability_totalSumBgvDecodeErrorGame_shift_eq_one {m t q ℓ n b B_e B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b)) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hrot_supp : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r, ∀ e ∈ (rotErrLaw r).support,
      ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ))
    (hswap_supp : n ≠ 0 ∧ ℓ ≠ 0 → ∀ e ∈ swapErrLaw.support,
      ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (2 ^ m * (t / 2 + t * B_v + q % t) +
        (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t + n * t * B_sm) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (totalSumBgvDecodeErrorGame hm b ζ hprim sLaw rotErrLaw swapErrLaw
      (vLaw.map fun v => v + ((q / t : ℕ) : ℤ) • 1) smudgLaw u).succProbability = 1 := by
  intro _
  by_cases hcop_tq : Nat.Coprime t q
  · refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
    dsimp only [totalSumBgvDecodeErrorGame]
    rw [ite_eq_left hcop_tq]
    refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
      (toOuterMeasure_totalSumKeys_enc_le (δ_rot := 0) (δ_swap := 0) (δ_v := 0) (δ_sm := 0) t b s
        rotErrLaw swapErrLaw _ smudgLaw
        (fun v => ∀ idx, |(v - ((q / t : ℕ) : ℤ) • 1).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
        (fun h r => toOuterMeasure_bad_le_zero_of_supp (hrot_supp h r))
        (fun h => toOuterMeasure_bad_le_zero_of_supp (hswap_supp h))
        (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) vLaw _ hv_supp)
        (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
        fun a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm' => by
          let mIn := (batchEquiv hm ζ hprim).symm u
          let vEff : Negacyclic ℤ (2 ^ m) :=
            centerLiftPoly mIn + (t : ℤ) • (v_in - ((q / t : ℕ) : ℤ) • 1) - ((q % t : ℕ) : ℤ) • 1
          obtain ⟨hph, hmod, hv_eff⟩ := BGV.phase_encrypt_add_shift (q := q) (∑ i, s i) a_in
            (v_in - ((q / t : ℕ) : ℤ) • 1) 1 hv' Negacyclic.abs_one_coeffs_le mIn
          have hmu := bgv_castPoly_shift_mu hm hprim u vEff hmod
          have hok : batchEquiv hm ζ hprim
              (bgvDecrypt t Finset.univ _ fun i => bgvPartial t _ (s i) (e_sm i)) =
              fun _ _ => (∑ r, ∑ c, u r c) - (q : ZMod t) * (2 ^ m : ZMod t) :=
            funext fun row => funext fun col => by
              simpa only [totalSum_bgv_shift_sum hm u] using
                batchEquiv_threshold_totalSum_bgvDecrypt hm ζ hprim hq s a_rot e_rot _
                  (fun _ _ => rfl) he_rot a_swap e_swap _ (fun _ => rfl) he_swap _ vEff
                  (u - fun _ _ => (q : ZMod t)) e_sm (by simpa only [sub_add_cancel] using hph)
                  hmu hv_eff hsm' hdec row col
          simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
          exact fun h => totalSum_bgv_shift_ne hm hprim hcop_tq u (hok.symm.trans h)
      ).trans (by simp)).trans (by simp)
  · exact succProbability_totalSumBgvDecodeErrorGame_of_not_coprime hm b ζ hprim hcop_tq
      _ _ _ _ _ _

/-- Additive `n`-of-`n` threshold CKKS `RLWE.totalSumsCt` approximate decoding-error game against
target `∑ r, z r` (rotation-only, no `swapKey`). -/
@[expose] noncomputable def totalSumsCkksDecodeErrorGame {m q ℓ n : ℕ} [NeZero q] (b : ℕ)
    (Δ ε : ℝ) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ) : Game :=
  open scoped Classical in do
  let s ← sLaw
  let rotKeys ← collectiveTotalSumsRotKeysLaw 1 b
    (fun r => Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (fun r => odd_powMod_five m (2 ^ r.val))
    s rotErrLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e_in ← errLaw
  let e_sm ← smudgLaw
  let ctOut := totalSumsCt b ℓ rotKeys (CKKS.encrypt (∑ i, s i) a_in v_in e_in)
  pure (decide (∃ j : Fin (2 ^ m / 2),
    ε < ‖ckksDecrypt (pow_ne_zero m two_ne_zero) Δ Finset.univ ctOut
      (fun i => partialScaled 1 ctOut (s i) (e_sm i)) j - ∑ r : Fin (2 ^ m / 2), z r‖))

/-- Tail union bound for `totalSumsCkksDecodeErrorGame` (derives `NeZero q` from `hnowrap`). -/
theorem succProbability_totalSumsCkksDecodeErrorGame_le {m q ℓ n b B_e B_v B_sm : ℕ}
    (hm : 1 ≤ m) {Δ ε_m ε : ℝ} (hΔ : 0 < Δ) (hq : n ≠ 0 → 1 < m → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hm_in : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hbudget : (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      (2 ^ m : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ ≤ ε)
    (hnowrap : Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
      ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      ((n * B_sm : ℕ) : ℝ) < (q : ℝ) / 2)
    {δ_rot δ_v δ_sm : ℝ≥0}
    (hrot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hv : errLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : n ≠ 0 →
      smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    let _ : NeZero q := ⟨by
      have hεm : 0 ≤ ε_m := (norm_nonneg _).trans (hm_in ⟨0, halfDim_pos hm⟩)
      have hnn : 0 ≤ Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
          ((n * B_sm : ℕ) : ℝ) := by
        unfold ckksTotalSumsErr
        positivity
      exact (show 0 < q by exact_mod_cast (by linarith : (0 : ℝ) < q)).ne'⟩
    (totalSumsCkksDecodeErrorGame b Δ ε sLaw rotErrLaw errLaw smudgLaw v_in z).succProbability ≤
      (if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        (δ_v + if n = 0 then 0 else δ_sm) := by
  classical
  intro _
  have hsm' : smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤
      ((if n = 0 then 0 else δ_sm : ℝ≥0) : ℝ≥0∞) := by
    by_cases hn0 : n = 0
    · subst hn0
      simpa only [↓reduceIte] using toOuterMeasure_bad_le_zero_of_supp (p := smudgLaw)
        fun _ _ i => i.elim0
    · simpa only [hn0, ↓reduceIte] using hsm hn0
  unfold totalSumsCkksDecodeErrorGame
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_totalSumsRot_enc_le b s rotErrLaw errLaw smudgLaw _ _ {true} _ hrot hv hsm'
        fun a_rot e_rot a_in e_in e_sm he_rot he' hsm_e => by
          have hnot : ¬ ∃ j : Fin (2 ^ m / 2),
              let ctOut := totalSumsCt b ℓ
                (fun r => collectiveAutKey (a_rot r) fun i =>
                  collectiveAutKeyShare 1 b (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
                    (odd_powMod_five m (2 ^ r.val)) (a_rot r) (s i) fun j => castPoly (e_rot r i j))
                (CKKS.encrypt (∑ i, s i) a_in v_in e_in)
              ε < ‖ckksDecrypt (pow_ne_zero m two_ne_zero) Δ Finset.univ ctOut
                (fun i => partialScaled 1 ctOut (s i) (e_sm i)) j - ∑ r, z r‖ := by
            rintro ⟨j, hj⟩
            have hE := fun j' => by
              simpa only [show (0 : ℤ) • (1 : Negacyclic ℤ (2 ^ m)) = 0 by simp, add_zero,
                Nat.cast_zero, zero_div] using
                ckks_embedInt_add_shift (shift := 0) hΔ v_in e_in z hm_in he' j'
            have hbd := threshold_ckksTotalSums_decrypt_error_le hΔ hq s a_rot e_rot _
              (fun _ _ => rfl) he_rot (CKKS.encrypt (∑ i, s i) a_in v_in e_in) (v_in + e_in) z e_sm
              (CKKS.phase_encrypt _ _ _ _) hE hsm_e hnowrap j
            linarith
          simp [hnot]

/-- Sub-Gaussian tail specialization of `succProbability_totalSumsCkksDecodeErrorGame_le`. -/
theorem succProbability_totalSumsCkksDecodeErrorGame_le_of_subgaussian
    {m q ℓ n b B_e B_v B_sm : ℕ} {Ω_rot Ω_v Ω_sm : Type*} [Finite Ω_rot] [Finite Ω_v]
    [Finite Ω_sm] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot] [MeasurableSpace Ω_v]
    [MeasurableSingletonClass Ω_v] [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hm : 1 ≤ m) {Δ ε_m ε : ℝ} (hΔ : 0 < Δ) (hq : n ≠ 0 → 1 < m → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (val_rot : Ω_rot → ℤ)
    (σ_rot : ℝ≥0) (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_rot : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r p,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot r p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : ∀ p, HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hm_in : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hbudget : (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      (2 ^ m : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ ≤ ε)
    (hnowrap : Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
      ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      ((n * B_sm : ℕ) : ℝ) < (q : ℝ) / 2) :
    let _ : NeZero q := ⟨by
      have hεm : 0 ≤ ε_m := (norm_nonneg _).trans (hm_in ⟨0, halfDim_pos hm⟩)
      have hnn : 0 ≤ Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
          ((n * B_sm : ℕ) : ℝ) := by
        unfold ckksTotalSumsErr
        positivity
      exact (show 0 < q by exact_mod_cast (by linarith : (0 : ℝ) < q)).ne'⟩
    (totalSumsCkksDecodeErrorGame b Δ ε sLaw
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω i j =>
        Negacyclic.ofCoeffs fun idx => val_rot (ω ((i, j), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      v_in z).succProbability ≤
      (if m ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       Real.toNNReal (((n * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  (succProbability_totalSumsCkksDecodeErrorGame_le hm hΔ hq sLaw _ _ _ v_in z hm_in hbudget
    hnowrap (fun h r => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot r) val_rot σ_rot B_e (hsub_rot h r))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun _ => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le μ_sm val_sm σ_sm B_sm hsub_sm)).trans_eq
    (by by_cases hn : n = 0 <;> simp [hn])

/-- Exact `= 1` true-target failure for `totalSumsCkksDecodeErrorGame` under the additive input
error shift `(shift : ℤ) • 1`. -/
theorem succProbability_totalSumsCkksDecodeErrorGame_shift_eq_one
    {m q ℓ n b B_e B_v B_sm shift : ℕ}
    (hm : 1 ≤ m) {Δ ε_m ε : ℝ} (hΔ : 0 < Δ) (hq : n ≠ 0 → 1 < m → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hm_in : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hrot_supp : 1 < m ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ r, ∀ e ∈ (rotErrLaw r).support,
      ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ e ∈ errLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hnowrap : Δ * ‖∑ r : Fin (2 ^ m / 2), (z r + (shift : ℂ) / (Δ : ℂ))‖ +
      ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      ((n * B_sm : ℕ) : ℝ) < (q : ℝ) / 2)
    (hmis : ε + (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      (2 ^ m : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ <
      ((2 ^ m / 2 : ℕ) : ℝ) * (shift : ℝ) / Δ) :
    let _ : NeZero q := ⟨by
      have hεm : 0 ≤ ε_m := (norm_nonneg _).trans (hm_in ⟨0, halfDim_pos hm⟩)
      have hnn : 0 ≤ Δ * ‖∑ r : Fin (2 ^ m / 2), (z r + (shift : ℂ) / (Δ : ℂ))‖ +
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
          ((n * B_sm : ℕ) : ℝ) := by
        unfold ckksTotalSumsErr
        positivity
      exact (show 0 < q by exact_mod_cast (by linarith : (0 : ℝ) < q)).ne'⟩
    (totalSumsCkksDecodeErrorGame b Δ ε sLaw rotErrLaw
      (errLaw.map fun e => e + (shift : ℤ) • 1) smudgLaw v_in z).succProbability = 1 := by
  classical
  intro _
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold totalSumsCkksDecodeErrorGame
  refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
    (toOuterMeasure_totalSumsRot_enc_le (δ_rot := 0) (δ_v := 0) (δ_sm := 0) b s rotErrLaw _
      smudgLaw (fun e => ∀ idx, |(e - (shift : ℤ) • 1).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
      (fun h r => toOuterMeasure_bad_le_zero_of_supp (hrot_supp h r))
      (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) errLaw _ hv_supp)
      (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
      fun a_rot e_rot a_in e_in e_sm he_rot he' hsm' => by
        let j₀ : Fin (2 ^ m / 2) := ⟨0, halfDim_pos hm⟩
        have hbd := threshold_ckksTotalSums_decrypt_error_le hΔ hq s a_rot e_rot _ (fun _ _ => rfl)
          he_rot (CKKS.encrypt (∑ i, s i) a_in v_in e_in) (v_in + e_in)
          (fun r => z r + (shift : ℂ) / (Δ : ℂ)) e_sm (CKKS.phase_encrypt _ _ _ _)
          (fun j => by simpa only [sub_add_cancel, add_assoc] using
            ckks_embedInt_add_shift (shift := shift) hΔ v_in (e_in - (shift : ℤ) • 1) z hm_in he' j)
          hsm' hnowrap j₀
        have hgt := CKKS.norm_sub_triangle_of_lt hbd (by rwa [ckks_shift_sum_norm hΔ z])
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
        exact ⟨j₀, hgt⟩
    ).trans (by simp)).trans (by simp)

/-! ### 3. Shamir `(k + 1)`-of-`n` Threshold Total-Sum Decoding-Error Games -/

/-- Shamir `(k + 1)`-of-`n` threshold BFV `SlotBatching.totalSum` decoding-error game: builds
collective keys from additive shares `s` and decrypts via `shamirBfvDecrypt` over a separate
`shamirShare hkn hnq r (∑ i, s i)` and committee `S`. -/
@[expose] noncomputable def shamirTotalSumBfvDecodeErrorGame {m t q k n ℓ : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (b : ℕ) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (S : Finset (Fin n))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) (vLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    Game := do
  let s ← sLaw
  let r ← PMF.uniformOfFintype (Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
  let keys ← collectiveTotalSumKeysLaw 1 b s rotErrLaw swapErrLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v_in ← vLaw
  let e_sm ← smudgLaw
  let ctOut := totalSum b ℓ keys.rotKeys keys.swapKey
    (BFV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
  let shares := shamirShare hkn hnq r (∑ i, s i)
  pure (decide (batchEquiv hm ζ hprim
    (shamirBfvDecrypt t hcop S ctOut fun i => shamirPartial n 1 ctOut (shares i) (e_sm i)) ≠
      fun _ _ => ∑ rw : Fin 2, ∑ c : Fin (2 ^ m / 2), u rw c))

/-- Tail union bound for `shamirTotalSumBfvDecodeErrorGame` (smudging charged only on `i ∈ S`). -/
theorem succProbability_shamirTotalSumBfvDecodeErrorGame_le {m t q k n ℓ b B_e B_v B_sm : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (Nat.factorial n ^ 2 *
          (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
        S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (2 ^ m * (t - 1)))) < q)
    {δ_rot δ_swap δ_v δ_sm : ℝ≥0}
    (hrot : 1 < m ∧ ℓ ≠ 0 → ∀ j,
      (rotErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hswap : ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_swap)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : smudgLaw.toOuterMeasure
      {e | ¬ ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirTotalSumBfvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw rotErrLaw swapErrLaw vLaw
      smudgLaw u).succProbability ≤
      (if m ≤ 1 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        (if ℓ = 0 then 0 else δ_swap) + (δ_v + δ_sm) := by
  have hn0 : n ≠ 0 := by omega
  unfold shamirTotalSumBfvDecodeErrorGame
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_bind_le_of_support _ _ fun r _ =>
      Game.succProbability_le_of_toOuterMeasure_true_le <|
        (toOuterMeasure_totalSumKeys_enc_le 1 b s rotErrLaw swapErrLaw vLaw smudgLaw _ _ {true} _
          (fun ⟨hm', _, hℓ'⟩ => hrot ⟨hm', hℓ'⟩) (fun ⟨_, hℓ'⟩ => hswap hℓ') hv hsm
          fun a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm' => by
            let ctOut := totalSum b ℓ
              (fun r => collectiveAutKey (a_rot r) fun i => collectiveAutKeyShare 1 b
                (5 ^ 2 ^ r.val) (Odd.pow odd_five) (a_rot r) (s i) fun j => castPoly (e_rot r i j))
              (collectiveAutKey a_swap fun i => collectiveAutKeyShare 1 b (2 * 2 ^ m - 1)
                (odd_two_mul_two_pow_sub_one m) a_swap (s i) fun j => castPoly (e_swap i j))
              (BFV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
            have hok : batchEquiv hm ζ hprim
                (shamirBfvDecrypt t hcop S ctOut fun i =>
                  shamirPartial n 1 ctOut (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) =
                fun _ _ => ∑ rw, ∑ c, u rw c :=
              funext fun row => funext fun col =>
                batchEquiv_shamir_totalSum_bfvDecrypt hm hkn hnq hcop ζ hprim hq s r S hS a_rot
                  e_rot _ (fun _ _ => rfl) he_rot a_swap e_swap _ (fun _ => rfl) he_swap _ u v_in
                  e_sm (BFV.phase_encrypt t _ a_in v_in _) hv' hsm' hdec row col
            exact fun h => (decide_eq_true_eq.mp (Set.mem_singleton_iff.mp h)) hok
        ).trans_eq (by simp [hn0])

/-- Sub-Gaussian tail specialization of `succProbability_shamirTotalSumBfvDecodeErrorGame_le`. -/
theorem succProbability_shamirTotalSumBfvDecodeErrorGame_le_of_subgaussian
    {m t q k n ℓ b B_e B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime] {Ω_rot Ω_swap Ω_v Ω_sm : Type*}
    [Finite Ω_rot] [Finite Ω_swap] [Finite Ω_v] [Finite Ω_sm] [MeasurableSpace Ω_rot]
    [MeasurableSingletonClass Ω_rot] [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v] [MeasurableSpace Ω_sm]
    [MeasurableSingletonClass Ω_sm] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (val_rot : Ω_rot → ℤ)
    (σ_rot : ℝ≥0) (μ_swap : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ)
    (σ_swap : ℝ≥0) (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_rot : 1 < m ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot j p).toMeasure)
    (hsub_swap : ℓ ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : ∀ i ∈ S, ∀ idx,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, idx)).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (Nat.factorial n ^ 2 *
          (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
        S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (2 ^ m * (t - 1)))) < q) :
    (shamirTotalSumBfvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw
      (fun j => (Probability.PMF.pi (μ_rot j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_rot (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_swap).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_swap (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      u).succProbability ≤
      (if m ≤ 1 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
      (if ℓ = 0 then 0 else Real.toNNReal (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       Real.toNNReal (((S.card * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_shamirTotalSumBfvDecodeErrorGame_le hm hkn hnq hcop ζ hprim hq S hS sLaw
    _ _ _ _ u hdec
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot j) val_rot σ_rot B_e (hsub_rot h j))
    (fun h => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le μ_swap val_swap σ_swap B_e (hsub_swap h))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ_sm val_sm σ_sm B_sm hsub_sm)

/-- Exact `= 1` true-target failure for `shamirTotalSumBfvDecodeErrorGame` under a plaintext-step
shift with nonzero total slot sum `∑ rw, ∑ c, δu rw c ≠ 0`. -/
theorem succProbability_shamirTotalSumBfvDecodeErrorGame_shift_eq_one
    {m t q k n ℓ b B_e B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime]
    (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (u δu : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hδu : ∑ rw : Fin 2, ∑ c : Fin (2 ^ m / 2), δu rw c ≠ 0)
    (hrot_supp : 1 < m ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (rotErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hswap_supp : ℓ ≠ 0 → ∀ e ∈ swapErrLaw.support, ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (Nat.factorial n ^ 2 *
          (2 ^ m * (B_v + q % t) + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
        S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (2 ^ m * (t - 1)))) < q) :
    let shift : Negacyclic ℤ (2 ^ m) :=
      (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm δu)
    (shamirTotalSumBfvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw rotErrLaw swapErrLaw
      (vLaw.map fun v => v + shift) smudgLaw u).succProbability = 1 := by
  intro shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold shamirTotalSumBfvDecodeErrorGame
  refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
    PMF.toOuterMeasure_bind_le _ _ {false} (error := 0) fun r =>
      (toOuterMeasure_totalSumKeys_enc_le (δ_rot := 0) (δ_swap := 0) (δ_v := 0) (δ_sm := 0) 1 b s
        rotErrLaw swapErrLaw _ smudgLaw (fun v => ∀ idx, |(v - shift).coeffs idx| ≤ (B_v : ℤ)) _
        {false} _
        (fun ⟨hm', _, hℓ'⟩ j => toOuterMeasure_bad_le_zero_of_supp (hrot_supp ⟨hm', hℓ'⟩ j))
        (fun ⟨_, hℓ'⟩ => toOuterMeasure_bad_le_zero_of_supp (hswap_supp hℓ'))
        (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) vLaw shift hv_supp)
        (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
        fun a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm' => by
          obtain ⟨hph, hv_eff⟩ := bfv_shift_phase_eq hm hprim (∑ i, s i) a_in v_in u δu hv'
          have hok : batchEquiv hm ζ hprim
              (shamirBfvDecrypt t hcop S _ fun i =>
                shamirPartial n 1 _ (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) =
              fun _ _ => ∑ rw, ∑ c, (u + δu) rw c :=
            funext fun row => funext fun col =>
              batchEquiv_shamir_totalSum_bfvDecrypt hm hkn hnq hcop ζ hprim hq s r S hS a_rot e_rot
                _ (fun _ _ => rfl) he_rot a_swap e_swap _ (fun _ => rfl) he_swap _ (u + δu) _ e_sm
                hph hv_eff hsm' hdec row col
          rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
          exact fun h => bfv_shift_sum_ne hm u δu hδu (hok.symm.trans h)
      ).trans (by simp)).trans (by simp)

/-- Shamir `(k + 1)`-of-`n` threshold BGV `SlotBatching.totalSum` decoding-error game: fails
closed with `PMF.pure true` whenever `¬ Nat.Coprime t q`. -/
@[expose] noncomputable def shamirTotalSumBgvDecodeErrorGame {m t q k n ℓ : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (b : ℕ) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (S : Finset (Fin n))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) (vLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game :=
  if Nat.Coprime t q then do
    let s ← sLaw
    let r ← PMF.uniformOfFintype
      (Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    let keys ← collectiveTotalSumKeysLaw t b s rotErrLaw swapErrLaw
    let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
    let v_in ← vLaw
    let e_sm ← smudgLaw
    let ctOut := totalSum b ℓ keys.rotKeys keys.swapKey
      (BGV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
    let shares := shamirShare hkn hnq r (∑ i, s i)
    pure (decide (batchEquiv hm ζ hprim
      (shamirBgvDecrypt t hcop S ctOut
        fun i => shamirPartial n (t : ℤ) ctOut (shares i) (e_sm i)) ≠
        fun _ _ => ∑ rw : Fin 2, ∑ c : Fin (2 ^ m / 2), u rw c))
  else PMF.pure true

/-- When `¬ Nat.Coprime t q`, `shamirTotalSumBgvDecodeErrorGame` fails closed with probability
`1`. -/
theorem succProbability_shamirTotalSumBgvDecodeErrorGame_of_not_coprime {m t q k n ℓ : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (b : ℕ) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hncop : ¬ Nat.Coprime t q) (S : Finset (Fin n))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) (vLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    (shamirTotalSumBgvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw rotErrLaw swapErrLaw vLaw
      smudgLaw u).succProbability = 1 := by
  rw [shamirTotalSumBgvDecodeErrorGame, ite_eq_right hncop, Game.succProbability_pure_true]

/-- Tail union bound for `shamirTotalSumBgvDecodeErrorGame` (derives `Nat.Coprime t q` from
`hm`, `hdec`, and primality). -/
theorem succProbability_shamirTotalSumBgvDecodeErrorGame_le {m t q k n ℓ b B_e B_v B_sm : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (Nat.factorial n ^ 2 *
          (2 ^ m * (t / 2 + t * B_v) + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q)
    {δ_rot δ_swap δ_v δ_sm : ℝ≥0}
    (hrot : 1 < m ∧ ℓ ≠ 0 → ∀ j,
      (rotErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hswap : ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_swap)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : smudgLaw.toOuterMeasure
      {e | ¬ ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirTotalSumBgvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw rotErrLaw swapErrLaw vLaw
      smudgLaw u).succProbability ≤
      (if m ≤ 1 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        (if ℓ = 0 then 0 else δ_swap) + (δ_v + δ_sm) := by
  have hn0 : n ≠ 0 := by omega
  have hlt : t < q := by
    have ht2 : 2 ≤ t := (Fact.out : t.Prime).two_le
    have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    have hfac : 1 ≤ Nat.factorial n ^ 2 := Nat.one_le_pow _ _ (Nat.factorial_pos n)
    have h1 : 4 * (t / 2) ≤ 2 * (Nat.factorial n ^ 2 * (2 ^ m * (t / 2))) :=
      le_trans (by omega : 4 * (t / 2) ≤ 2 * (1 * (2 * (t / 2))))
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hfac (Nat.mul_le_mul_right (t / 2) h2m)))
    have h2 : 2 * (Nat.factorial n ^ 2 * (2 ^ m * (t / 2))) ≤
        2 * (Nat.factorial n ^ 2 * (2 ^ m * (t / 2 + t * B_v) +
          (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
          S.card * Nat.factorial n ^ 2 * t * B_sm) :=
      Nat.mul_le_mul_left 2 (le_trans (Nat.mul_le_mul_left _
        (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)))
        (Nat.le_add_right _ _))
    have h3 : t ≤ 4 * (t / 2) := by omega
    omega
  have hcop_tq : Nat.Coprime t q := (Nat.coprime_primes Fact.out Fact.out).mpr hlt.ne
  rw [shamirTotalSumBgvDecodeErrorGame, ite_eq_left hcop_tq]
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_bind_le_of_support _ _ fun r _ =>
      Game.succProbability_le_of_toOuterMeasure_true_le <|
        (toOuterMeasure_totalSumKeys_enc_le t b s rotErrLaw swapErrLaw vLaw smudgLaw _ _ {true} _
          (fun ⟨hm', _, hℓ'⟩ => hrot ⟨hm', hℓ'⟩) (fun ⟨_, hℓ'⟩ => hswap hℓ') hv hsm
          fun a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm' => by
            let mIn := (batchEquiv hm ζ hprim).symm u
            let ctOut := totalSum b ℓ
              (fun r => collectiveAutKey (a_rot r) fun i => collectiveAutKeyShare t b
                (5 ^ 2 ^ r.val) (Odd.pow odd_five) (a_rot r) (s i) fun j => castPoly (e_rot r i j))
              (collectiveAutKey a_swap fun i => collectiveAutKeyShare t b (2 * 2 ^ m - 1)
                (odd_two_mul_two_pow_sub_one m) a_swap (s i) fun j => castPoly (e_swap i j))
              (BGV.encrypt t (∑ i, s i) a_in v_in mIn)
            have hok : batchEquiv hm ζ hprim
                (shamirBgvDecrypt t hcop S ctOut fun i =>
                  shamirPartial n (t : ℤ) ctOut (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) =
                fun _ _ => ∑ rw, ∑ c, u rw c :=
              funext fun row => funext fun col =>
                batchEquiv_shamir_totalSum_bgvDecrypt hm hkn hnq hcop ζ hprim hq s r S hS a_rot
                  e_rot _ (fun _ _ => rfl) he_rot a_swap e_swap _ (fun _ => rfl) he_swap _
                  (centerLiftPoly mIn + (t : ℤ) • v_in) u e_sm
                  (BGV.phase_encrypt t _ a_in v_in mIn)
                  (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
                  (BGV.abs_encrypt_phase_le mIn hv') hsm' hdec row col
            exact fun h => (decide_eq_true_eq.mp (Set.mem_singleton_iff.mp h)) hok
        ).trans_eq (by simp [hn0])

/-- Sub-Gaussian tail specialization of `succProbability_shamirTotalSumBgvDecodeErrorGame_le`. -/
theorem succProbability_shamirTotalSumBgvDecodeErrorGame_le_of_subgaussian
    {m t q k n ℓ b B_e B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime] {Ω_rot Ω_swap Ω_v Ω_sm : Type*}
    [Finite Ω_rot] [Finite Ω_swap] [Finite Ω_v] [Finite Ω_sm] [MeasurableSpace Ω_rot]
    [MeasurableSingletonClass Ω_rot] [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v] [MeasurableSpace Ω_sm]
    [MeasurableSingletonClass Ω_sm] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (val_rot : Ω_rot → ℤ)
    (σ_rot : ℝ≥0) (μ_swap : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ)
    (σ_swap : ℝ≥0) (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_rot : 1 < m ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot j p).toMeasure)
    (hsub_swap : ℓ ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : ∀ i ∈ S, ∀ idx,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, idx)).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (Nat.factorial n ^ 2 *
          (2 ^ m * (t / 2 + t * B_v) + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    (shamirTotalSumBgvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw
      (fun j => (Probability.PMF.pi (μ_rot j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_rot (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_swap).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_swap (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      u).succProbability ≤
      (if m ≤ 1 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
      (if ℓ = 0 then 0 else Real.toNNReal (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       Real.toNNReal (((S.card * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_shamirTotalSumBgvDecodeErrorGame_le hm hkn hnq hcop ζ hprim hq S hS
    sLaw _ _ _ _ u hdec
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot j) val_rot σ_rot B_e (hsub_rot h j))
    (fun h => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le μ_swap val_swap σ_swap B_e (hsub_swap h))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ_sm val_sm σ_sm B_sm hsub_sm)

/-- Unconditional exact `= 1` true-target failure for `shamirTotalSumBgvDecodeErrorGame` under
the `⌊q / t⌋ • 1` input-noise shift (nontrivial hypotheses guarded on `Nat.Coprime t q →`). -/
theorem succProbability_shamirTotalSumBgvDecodeErrorGame_shift_eq_one
    {m t q k n ℓ b B_e B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime]
    (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : Nat.Coprime t q → q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : Nat.Coprime t q → k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hrot_supp : Nat.Coprime t q → 1 < m ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (rotErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hswap_supp : Nat.Coprime t q → ℓ ≠ 0 → ∀ e ∈ swapErrLaw.support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : Nat.Coprime t q → ∀ v ∈ vLaw.support, ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : Nat.Coprime t q → ∀ e ∈ smudgLaw.support, ∀ i ∈ S, ∀ idx,
      |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : Nat.Coprime t q → 2 * (Nat.factorial n ^ 2 *
          (2 ^ m * (t / 2 + t * B_v + q % t) +
            (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    (shamirTotalSumBgvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw rotErrLaw swapErrLaw
      (vLaw.map fun v => v + ((q / t : ℕ) : ℤ) • 1) smudgLaw u).succProbability = 1 := by
  by_cases hcop_tq : Nat.Coprime t q
  · refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
    rw [shamirTotalSumBgvDecodeErrorGame, ite_eq_left hcop_tq]
    refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
      PMF.toOuterMeasure_bind_le _ _ {false} (error := 0) fun r =>
        (toOuterMeasure_totalSumKeys_enc_le (δ_rot := 0) (δ_swap := 0) (δ_v := 0) (δ_sm := 0) t b s
          rotErrLaw swapErrLaw _ smudgLaw
          (fun v => ∀ idx, |(v - ((q / t : ℕ) : ℤ) • 1).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
          (fun ⟨hm', _, hℓ'⟩ j =>
            toOuterMeasure_bad_le_zero_of_supp (hrot_supp hcop_tq ⟨hm', hℓ'⟩ j))
          (fun ⟨_, hℓ'⟩ => toOuterMeasure_bad_le_zero_of_supp (hswap_supp hcop_tq hℓ'))
          (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) vLaw _ (hv_supp hcop_tq))
          (toOuterMeasure_bad_le_zero_of_supp (hsm_supp hcop_tq))
          fun a_rot e_rot a_swap e_swap a_in v_in e_sm he_rot he_swap hv' hsm' => by
            let mIn := (batchEquiv hm ζ hprim).symm u
            let vEff : Negacyclic ℤ (2 ^ m) :=
              centerLiftPoly mIn + (t : ℤ) • (v_in - ((q / t : ℕ) : ℤ) • 1) -
                ((q % t : ℕ) : ℤ) • 1
            obtain ⟨hph, hmod, hv_eff⟩ := BGV.phase_encrypt_add_shift (q := q) (∑ i, s i) a_in
              (v_in - ((q / t : ℕ) : ℤ) • 1) 1 hv' Negacyclic.abs_one_coeffs_le mIn
            have hmu := bgv_castPoly_shift_mu hm hprim u vEff hmod
            have hok : batchEquiv hm ζ hprim
                (shamirBgvDecrypt t hcop S _ fun i =>
                  shamirPartial n (t : ℤ) _ (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) =
                fun _ _ => (∑ rw, ∑ c, u rw c) - (q : ZMod t) * (2 ^ m : ZMod t) :=
              funext fun row => funext fun col => by
                simpa only [totalSum_bgv_shift_sum hm u] using
                  batchEquiv_shamir_totalSum_bgvDecrypt hm hkn hnq hcop ζ hprim (hq hcop_tq) s r S
                    (hS hcop_tq) a_rot e_rot _ (fun _ _ => rfl) he_rot a_swap e_swap _
                    (fun _ => rfl) he_swap _ vEff (u - fun _ _ => (q : ZMod t)) e_sm
                    (by simpa only [sub_add_cancel] using hph) hmu hv_eff hsm' (hdec hcop_tq)
                    row col
            simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
            exact fun h => totalSum_bgv_shift_ne hm hprim hcop_tq u (hok.symm.trans h)
        ).trans (by simp)).trans (by simp)
  · exact succProbability_shamirTotalSumBgvDecodeErrorGame_of_not_coprime hm hkn hnq hcop b ζ
      hprim hcop_tq _ _ _ _ _ _ _

/-- Shamir `(k + 1)`-of-`n` threshold CKKS `RLWE.totalSumsCt` approximate decoding-error game
(rotation-only, no `swapKey`). -/
@[expose] noncomputable def shamirTotalSumsCkksDecodeErrorGame {m q k n ℓ : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (b : ℕ) (Δ ε : ℝ) (S : Finset (Fin n))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ) : Game :=
  open scoped Classical in do
  let s ← sLaw
  let r ← PMF.uniformOfFintype (Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
  let rotKeys ← collectiveTotalSumsRotKeysLaw 1 b
    (fun j => Nat.powMod 5 (2 ^ j.val) (2 * 2 ^ m)) (fun j => odd_powMod_five m (2 ^ j.val))
    s rotErrLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e_in ← errLaw
  let e_sm ← smudgLaw
  let ctOut := totalSumsCt b ℓ rotKeys (CKKS.encrypt (∑ i, s i) a_in v_in e_in)
  let shares := shamirShare hkn hnq r (∑ i, s i)
  pure (decide (∃ j : Fin (2 ^ m / 2),
    ε < ‖ckksShamirDecrypt (pow_ne_zero m two_ne_zero) Δ S ctOut
      (fun i => shamirPartial n 1 ctOut (shares i) (e_sm i)) j -
      ∑ rw : Fin (2 ^ m / 2), z rw‖))

/-- Tail union bound for `shamirTotalSumsCkksDecodeErrorGame` (smudging charged only on `i ∈ S`;
nontrivial hypotheses guarded on `m ≠ 0 →`, collapsing to `0` at `m = 0`). -/
theorem succProbability_shamirTotalSumsCkksDecodeErrorGame_le {m q k n ℓ b B_e B_v B_sm : ℕ}
    [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    {Δ ε_m ε : ℝ} (hΔ : m ≠ 0 → 0 < Δ) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : m ≠ 0 → k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hm_in : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hbudget : m ≠ 0 → (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      (2 ^ m : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ ≤ ε)
    (hnowrap : m ≠ 0 → ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        (Δ * ‖∑ rw : Fin (2 ^ m / 2), z rw‖ +
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ))) +
      ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℝ) < (q : ℝ) / 2)
    {δ_rot δ_v δ_sm : ℝ≥0}
    (hrot : 1 < m ∧ ℓ ≠ 0 → ∀ j,
      (rotErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_rot)
    (hv : m ≠ 0 → errLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : m ≠ 0 → smudgLaw.toOuterMeasure
      {e | ¬ ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirTotalSumsCkksDecodeErrorGame hkn hnq b Δ ε S sLaw rotErrLaw errLaw smudgLaw v_in z
      ).succProbability ≤
      if m = 0 then 0 else
        (if m ≤ 1 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) + (δ_v + δ_sm) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    simp only [↓reduceIte]
    unfold shamirTotalSumsCkksDecodeErrorGame
    refine Game.succProbability_bind_le_of_support sLaw _ fun _ _ =>
      Game.succProbability_bind_le_of_support _ _ fun _ _ =>
        Game.succProbability_bind_le_of_support _ _ fun _ _ =>
          Game.succProbability_bind_le_of_support _ _ fun _ _ =>
            Game.succProbability_bind_le_of_support _ _ fun _ _ =>
              Game.succProbability_bind_le_of_support _ _ fun _ _ => by
                have hno : ∀ (P : Fin (2 ^ 0 / 2) → Prop), ¬ ∃ j, P j :=
                  fun _ ⟨j, _⟩ => j.elim0
                dsimp only
                rw [decide_eq_false (hno _)]
                exact le_of_eq Game.succProbability_pure_false
  · simp only [hm0, ↓reduceIte]
    have hn0 : n ≠ 0 := by omega
    unfold shamirTotalSumsCkksDecodeErrorGame
    refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
      Game.succProbability_bind_le_of_support _ _ fun r _ =>
        Game.succProbability_le_of_toOuterMeasure_true_le <|
          (toOuterMeasure_totalSumsRot_enc_le b s rotErrLaw errLaw smudgLaw _ _ {true} _
            (fun ⟨hm', _, hℓ'⟩ => hrot ⟨hm', hℓ'⟩) (hv hm0) (hsm hm0)
            fun a_rot e_rot a_in e_in e_sm he_rot he' hsm' => by
              have hnot : ¬ ∃ j : Fin (2 ^ m / 2),
                  let ctOut := totalSumsCt b ℓ
                    (fun j' => collectiveAutKey (a_rot j') fun i =>
                      collectiveAutKeyShare 1 b (Nat.powMod 5 (2 ^ j'.val) (2 * 2 ^ m))
                        (odd_powMod_five m (2 ^ j'.val)) (a_rot j') (s i)
                        fun l => castPoly (e_rot j' i l))
                    (CKKS.encrypt (∑ i, s i) a_in v_in e_in)
                  ε < ‖ckksShamirDecrypt (pow_ne_zero m two_ne_zero) Δ S ctOut
                    (fun i => shamirPartial n 1 ctOut (shamirShare hkn hnq r (∑ i, s i) i)
                      (e_sm i)) j - ∑ rw, z rw‖ := by
                rintro ⟨j, hj⟩
                have hE := fun j' => by
                  simpa only [show (0 : ℤ) • (1 : Negacyclic ℤ (2 ^ m)) = 0 by simp, add_zero,
                    Nat.cast_zero, zero_div] using
                    ckks_embedInt_add_shift (shift := 0) (hΔ hm0) v_in e_in z hm_in he' j'
                have hbd := shamir_ckksTotalSums_decrypt_error_le hkn hnq (hΔ hm0) hq s r S
                  (hS hm0) a_rot e_rot _ (fun _ _ => rfl) he_rot
                  (CKKS.encrypt (∑ i, s i) a_in v_in e_in) (v_in + e_in) z e_sm
                  (CKKS.phase_encrypt _ _ _ _) hE hsm' (hnowrap hm0) j
                linarith [hbudget hm0]
              simp [hnot]
          ).trans_eq (by simp [hn0])

/-- Sub-Gaussian tail specialization of
`succProbability_shamirTotalSumsCkksDecodeErrorGame_le`. -/
theorem succProbability_shamirTotalSumsCkksDecodeErrorGame_le_of_subgaussian
    {m q k n ℓ b B_e B_v B_sm : ℕ} [Fact q.Prime] {Ω_rot Ω_v Ω_sm : Type*} [Finite Ω_rot]
    [Finite Ω_v] [Finite Ω_sm] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v] [MeasurableSpace Ω_sm]
    [MeasurableSingletonClass Ω_sm] (hkn : k < n) (hnq : n < q) {Δ ε_m ε : ℝ} (hΔ : m ≠ 0 → 0 < Δ)
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b)) (S : Finset (Fin n)) (hS : m ≠ 0 → k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (val_rot : Ω_rot → ℤ)
    (σ_rot : ℝ≥0) (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_rot : 1 < m ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot j p).toMeasure)
    (hsub_v : m ≠ 0 → ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : m ≠ 0 → ∀ i ∈ S, ∀ idx,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, idx)).toMeasure)
    (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hm_in : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hbudget : m ≠ 0 → (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      (2 ^ m : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ ≤ ε)
    (hnowrap : m ≠ 0 → ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        (Δ * ‖∑ rw : Fin (2 ^ m / 2), z rw‖ +
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ))) +
      ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℝ) < (q : ℝ) / 2) :
    (shamirTotalSumsCkksDecodeErrorGame hkn hnq b Δ ε S sLaw
      (fun j => (Probability.PMF.pi (μ_rot j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_rot (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      v_in z).succProbability ≤
      if m = 0 then 0 else
        (if m ≤ 1 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * Real.toNNReal
          (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
        (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
         Real.toNNReal (((S.card * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_shamirTotalSumsCkksDecodeErrorGame_le hkn hnq hΔ hq S hS sLaw _ _ _ v_in z
    hm_in hbudget hnowrap
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot j) val_rot σ_rot B_e (hsub_rot h j))
    (fun hm0 => toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v (hsub_v hm0))
    (fun hm0 => toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ_sm val_sm σ_sm B_sm
      (hsub_sm hm0))

/-- Exact `= 1` true-target failure for `shamirTotalSumsCkksDecodeErrorGame` under the additive
input error shift `(shift : ℤ) • 1`. -/
theorem succProbability_shamirTotalSumsCkksDecodeErrorGame_shift_eq_one
    {m q k n ℓ b B_e B_v B_sm shift : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    {Δ ε_m ε : ℝ} (hΔ : 0 < Δ) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hm_in : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hrot_supp : 1 < m ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (rotErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ e ∈ errLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hnowrap : ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        (Δ * ‖∑ rw : Fin (2 ^ m / 2), (z rw + (shift : ℂ) / (Δ : ℂ))‖ +
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ))) +
      ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℝ) < (q : ℝ) / 2)
    (hmis : ε + (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) (ε_m + (2 ^ m : ℝ) * (B_v : ℝ)) +
      (2 ^ m : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ <
      ((2 ^ m / 2 : ℕ) : ℝ) * (shift : ℝ) / Δ) :
    (shamirTotalSumsCkksDecodeErrorGame hkn hnq b Δ ε S sLaw rotErrLaw
      (errLaw.map fun e => e + (shift : ℤ) • 1) smudgLaw v_in z).succProbability = 1 := by
  classical
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold shamirTotalSumsCkksDecodeErrorGame
  refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
    PMF.toOuterMeasure_bind_le _ _ {false} (error := 0) fun r =>
      (toOuterMeasure_totalSumsRot_enc_le (δ_rot := 0) (δ_v := 0) (δ_sm := 0) b s rotErrLaw _
        smudgLaw (fun e => ∀ idx, |(e - (shift : ℤ) • 1).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
        (fun ⟨hm', _, hℓ'⟩ j => toOuterMeasure_bad_le_zero_of_supp (hrot_supp ⟨hm', hℓ'⟩ j))
        (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) errLaw _ hv_supp)
        (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
        fun a_rot e_rot a_in e_in e_sm he_rot he' hsm' => by
          let j₀ : Fin (2 ^ m / 2) := ⟨0, halfDim_pos hm⟩
          have hE : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (v_in + e_in) j -
              (Δ : ℂ) * (z j + (shift : ℂ) / (Δ : ℂ))‖ ≤ ε_m + (2 ^ m : ℝ) * (B_v : ℝ) :=
            fun j => by
              simpa only [sub_add_cancel, add_assoc] using ckks_embedInt_add_shift
                (B_v := B_v) (shift := shift) hΔ v_in (e_in - (shift : ℤ) • 1) z hm_in he' j
          have hbd := shamir_ckksTotalSums_decrypt_error_le hkn hnq hΔ hq s r S hS a_rot e_rot _
            (fun _ _ => rfl) he_rot (CKKS.encrypt (∑ i, s i) a_in v_in e_in) (v_in + e_in)
            (fun rw => z rw + (shift : ℂ) / (Δ : ℂ)) e_sm (CKKS.phase_encrypt _ _ _ _) hE
            hsm' hnowrap j₀
          have hgt := CKKS.norm_sub_triangle_of_lt hbd (by rwa [ckks_shift_sum_norm hΔ z])
          simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
          exact ⟨j₀, hgt⟩
      ).trans (by simp)).trans (by simp)

/-! ### 4. Independent Concrete Witnesses -/

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem abs_witCoin_le_one (x : Bool) : |witCoin x| ≤ (1 : ℤ) := by
  cases x
  · decide
  · decide

private theorem wit_prime_shamir : Nat.Prime 16777153 := by
  refine Cslib.Pratt.prime_of_certifies (cert :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨7, 3, [2, 3]⟩, ⟨19, 2, [2, 3, 3]⟩,
     ⟨73, 5, [2, 2, 2, 3, 3]⟩,
     ⟨16777153, 5, [2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 19, 73]⟩]) ?_
  decide +kernel

private theorem wit_hprim17 : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (m := 2) (q := 17) (by decide) (ζ := 2)
    (by exact_mod_cast (ZMod.intCast_eq_intCast_iff (2 ^ (2 ^ 2 : ℕ)) (-1) 17).mpr (by decide))

private noncomputable def witCoinMat (n ℓ d : ℕ) : PMF (Fin n → Fin ℓ → Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : (Fin n × Fin ℓ) × Fin d => PMF.uniformOfFintype Bool).map
    fun ω i j => Negacyclic.ofCoeffs fun idx => witCoin (ω ((i, j), idx))

private noncomputable def witCoinPoly (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin d => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun idx => witCoin (ω idx)

private noncomputable def witCoinFam (n d : ℕ) : PMF (Fin n → Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin n × Fin d => PMF.uniformOfFintype Bool).map
    fun ω i => Negacyclic.ofCoeffs fun idx => witCoin (ω (i, idx))

private theorem wit_coin_sub :
    HasSubgaussianMGF (fun x => (witCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure :=
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem wit_coinPoly_supp {d : ℕ} :
    ∀ p ∈ (witCoinPoly d).support, ∀ idx, |p.coeffs idx| ≤ ((1 : ℕ) : ℤ) := fun _ hp idx => by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω idx)

private theorem wit_coinFam_supp {n d : ℕ} :
    ∀ e ∈ (witCoinFam n d).support, ∀ i idx, |(e i).coeffs idx| ≤ ((1 : ℕ) : ℤ) :=
  fun _ he i idx => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω (i, idx))

private theorem wit_coinMat_supp {n ℓ d : ℕ} :
    ∀ e ∈ (witCoinMat n ℓ d).support, ∀ i j idx, |(e i j).coeffs idx| ≤ ((1 : ℕ) : ℤ) :=
  fun _ he i j idx => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω ((i, j), idx))

private theorem wit_embed_zero {m : ℕ} (j : Fin (2 ^ m / 2)) :
    ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) 0 j - ((2 ^ 18 : ℝ) : ℂ) * 0‖ ≤ 0 := by simp

private theorem wit_embed_two {m : ℕ} (j : Fin (2 ^ m / 2)) :
    ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) ((2 ^ 19 : ℕ) • (1 : Negacyclic ℤ (2 ^ m))) j -
      ((2 ^ 18 : ℝ) : ℂ) * 2‖ ≤ 0 := by
  have h1 : ((2 ^ 19 : ℕ) • (1 : Negacyclic ℤ (2 ^ m))) =
      ((2 ^ 19 : ℕ) : Negacyclic ℤ (2 ^ m)) := by simp
  rw [h1, map_natCast, Pi.natCast_apply,
    show ((2 ^ 19 : ℕ) : ℂ) - ((2 ^ 18 : ℝ) : ℂ) * 2 = 0 by
      push_cast
      ring,
    norm_zero]

private theorem wit_lt_one_of_eq {x : ℝ≥0} {a b c d : ℕ} (h : x ≤
    Real.toNNReal ((a : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
    Real.toNNReal ((b : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
    (Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
     Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))))
    (hsum : 2 * (a + b + c + d) < 262144) : x < 1 := by
  have he : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 262144 :=
    (Real.exp_le_half_pow 18 (by norm_num)).trans (by norm_num)
  refine lt_of_le_of_lt h ?_
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hr (y : ℕ) (x : ℝ) (hx : 0 ≤ x) : (Real.toNNReal ((y : ℝ) * x) : ℝ) = (y : ℝ) * x :=
    Real.coe_toNNReal _ (mul_nonneg y.cast_nonneg hx)
  have h2e : 0 ≤ 2 * Real.exp (-((6 : ℝ) ^ 2) / (2 * (1 : ℝ) ^ 2)) := by positivity
  rw [hr a _ h2e, hr b _ h2e, hr c _ h2e, hr d _ h2e]
  cast_nlinarith

private theorem wit_delta_sum_ne :
    ∑ r : Fin 2, ∑ c : Fin (2 ^ 2 / 2),
      (if r.val = 0 ∧ c.val = 0 then (1 : ZMod 17) else 0) ≠ 0 := by decide

-- W1a: Additive `n = 2, m = 2, d = 4, t = 17, ζ = 2, q = 2 ^ 32, b = 4, ℓ = 8` (`< 1`, `σ = 1`,
-- `B = 5`, fair `±1` coins; nonzero target `∑ u = 4` / `∑ z = 4 > ε = 1`) across BFV, BGV, CKKS.
private example :
    ∃ (ht : Fact (Nat.Prime 17)), let _ := ht
    let sL := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod (2 ^ 32)) 4)
    let u : Fin 2 → Fin 2 → ZMod 17 := fun _ _ => 1
    let vC : Negacyclic ℤ 4 := (2 ^ 19 : ℕ) • 1
    (totalSumBfvDecodeErrorGame (m := 2) (t := 17) (q := 2 ^ 32) (ℓ := 8) (n := 2) (by decide) 4 2
      wit_hprim17 sL (fun _ => witCoinMat 2 8 4) (witCoinMat 2 8 4) (witCoinPoly 4)
      (witCoinFam 2 4) u).succProbability < 1 ∧
    (totalSumBgvDecodeErrorGame (m := 2) (t := 17) (q := 2 ^ 32) (ℓ := 8) (n := 2) (by decide) 4 2
      wit_hprim17 sL (fun _ => witCoinMat 2 8 4) (witCoinMat 2 8 4) (witCoinPoly 4)
      (witCoinFam 2 4) u).succProbability < 1 ∧
    (totalSumsCkksDecodeErrorGame (m := 2) (q := 2 ^ 32) (ℓ := 8) (n := 2) 4 (2 ^ 18 : ℝ) 1 sL
      (fun _ => witCoinMat 2 8 4) (witCoinPoly 4) (witCoinFam 2 4) vC
      (fun _ => 2)).succProbability < 1 := by
  have ht : Fact (Nat.Prime 17) := ⟨by decide⟩
  let sL := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod (2 ^ 32)) 4)
  let c := PMF.uniformOfFintype Bool
  have hbfv := succProbability_totalSumBfvDecodeErrorGame_le_of_subgaussian (m := 2) (t := 17)
    (q := 2 ^ 32) (ℓ := 8) (n := 2) (b := 4) (B_e := 5) (B_v := 5) (B_sm := 5) (by decide) 2
    wit_hprim17 (fun _ => by norm_num) sL (fun _ _ => c) witCoin 1 (fun _ => c) witCoin 1
    (fun _ => c) witCoin 1 (fun _ => c) witCoin 1 (fun _ _ _ => wit_coin_sub)
    (fun _ _ => wit_coin_sub) (fun _ => wit_coin_sub) (fun _ => wit_coin_sub) (fun _ _ => 1)
    (by norm_num)
  have hbgv := succProbability_totalSumBgvDecodeErrorGame_le_of_subgaussian (m := 2) (t := 17)
    (q := 2 ^ 32) (ℓ := 8) (n := 2) (b := 4) (B_e := 5) (B_v := 5) (B_sm := 5) (by decide) 2
    wit_hprim17 (by decide) (fun _ => by norm_num) sL (fun _ _ => c) witCoin 1 (fun _ => c)
    witCoin 1 (fun _ => c) witCoin 1 (fun _ => c) witCoin 1 (fun _ _ _ => wit_coin_sub)
    (fun _ _ => wit_coin_sub) (fun _ => wit_coin_sub) (fun _ => wit_coin_sub) (fun _ _ => 1)
    (by norm_num)
  have hckks := succProbability_totalSumsCkksDecodeErrorGame_le_of_subgaussian (m := 2)
    (q := 2 ^ 32) (ℓ := 8) (n := 2) (b := 4) (B_e := 5) (B_v := 5) (B_sm := 5) (Δ := (2 ^ 18 : ℝ))
    (ε_m := 0) (ε := 1) (by decide) (by norm_num) (fun _ _ => by norm_num) sL (fun _ _ => c)
    witCoin 1 (fun _ => c) witCoin 1 (fun _ => c) witCoin 1 (fun _ _ _ => wit_coin_sub)
    (fun _ => wit_coin_sub) (fun _ => wit_coin_sub) ((2 ^ 19 : ℕ) • 1) (fun _ => 2) wit_embed_two
    (by norm_num [ckksTotalSumsErr]) (by norm_num [ckksTotalSumsErr, Fin.sum_univ_two])
  have hn1 : ¬ (2 ≤ 1 ∨ 2 = 0 ∨ 8 = 0) := by decide
  have hn2 : ¬ (2 = 0 ∨ 8 = 0) := by decide
  exact ⟨ht,
    wit_lt_one_of_eq (a := 64) (b := 64) (c := 4) (d := 8) (hbfv.trans_eq (by
      simp only [hn2, ↓reduceIte]
      norm_num)) (by decide),
    wit_lt_one_of_eq (a := 64) (b := 64) (c := 4) (d := 8) (hbgv.trans_eq (by
      simp only [hn2, ↓reduceIte]
      norm_num)) (by decide),
    wit_lt_one_of_eq (a := 64) (b := 0) (c := 4) (d := 8) (hckks.trans_eq (by
      simp only [hn1, ↓reduceIte]
      norm_num)) (by decide)⟩

-- W1b: Additive exact `= 1` true-target input-noise-shift failure (`B = 1`, CKKS `shift = 2 ^ 19`).
private example :
    ∃ (ht : Fact (Nat.Prime 17)), let _ := ht
    let q := 2 ^ 32
    let sLaw := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) 4)
    let u : Fin 2 → Fin 2 → ZMod 17 := fun _ _ => 1
    let δu : Fin 2 → Fin 2 → ZMod 17 := fun r c => if r.val = 0 ∧ c.val = 0 then 1 else 0
    let bfvShift := (BFV.delta q 17 : ℤ) • BFV.plainLift
      ((batchEquiv (m := 2) (by decide) 2 wit_hprim17).symm δu)
    (totalSumBfvDecodeErrorGame (m := 2) (t := 17) (q := q) (ℓ := 8) (n := 2) (by decide) 4 2
      wit_hprim17 sLaw (fun _ => witCoinMat 2 8 4) (witCoinMat 2 8 4)
      ((witCoinPoly 4).map (· + bfvShift)) (witCoinFam 2 4) u).succProbability = 1 ∧
    (totalSumBgvDecodeErrorGame (m := 2) (t := 17) (q := q) (ℓ := 8) (n := 2) (by decide) 4 2
      wit_hprim17 sLaw (fun _ => witCoinMat 2 8 4) (witCoinMat 2 8 4)
      ((witCoinPoly 4).map fun v => v + ((q / 17 : ℕ) : ℤ) • 1) (witCoinFam 2 4) u
      ).succProbability = 1 ∧
    (totalSumsCkksDecodeErrorGame (m := 2) (q := q) (ℓ := 8) (n := 2) 4 (2 ^ 18 : ℝ) 1 sLaw
      (fun _ => witCoinMat 2 8 4) ((witCoinPoly 4).map fun e => e + ((2 ^ 19 : ℕ) : ℤ) • 1)
      (witCoinFam 2 4) 0 0).succProbability = 1 := by
  have ht : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ⟨ht,
    succProbability_totalSumBfvDecodeErrorGame_shift_eq_one (B_e := 1) (B_v := 1) (B_sm := 1)
      (by decide) 2 wit_hprim17 (fun _ => by norm_num) _ _ _ _ _ _ _ wit_delta_sum_ne
      (fun _ _ => wit_coinMat_supp) (fun _ => wit_coinMat_supp) wit_coinPoly_supp wit_coinFam_supp
      (by norm_num),
    succProbability_totalSumBgvDecodeErrorGame_shift_eq_one (B_e := 1) (B_v := 1) (B_sm := 1)
      (by decide) 2 wit_hprim17 (fun _ => by norm_num) _ _ _ _ _ _
      (fun _ _ => wit_coinMat_supp) (fun _ => wit_coinMat_supp) wit_coinPoly_supp wit_coinFam_supp
      (by norm_num),
    succProbability_totalSumsCkksDecodeErrorGame_shift_eq_one (B_e := 1) (B_v := 1) (B_sm := 1)
      (shift := 2 ^ 19) (Δ := (2 ^ 18 : ℝ)) (ε_m := 0) (ε := 1) (by decide) (by norm_num)
      (fun _ _ => by norm_num) _ _ _ _ 0 0 wit_embed_zero (fun _ _ => wit_coinMat_supp)
      wit_coinPoly_supp wit_coinFam_supp (by norm_num [ckksTotalSumsErr])
      (by norm_num [ckksTotalSumsErr])⟩

-- W1c: Shamir `2`-of-`2` (`k = 1, n = 2, S = Finset.univ`, prime `q = 16777153`, `m = 2, d = 4,
-- t = 17, ζ = 2, b = 4, ℓ = 6`, `< 1`, `σ = 1`, `B = 5`, nonzero targets `∑ u = ∑ z = 4`).
private example :
    ∃ (hq : Fact (Nat.Prime 16777153)) (ht : Fact (Nat.Prime 17)),
    let _ := hq
    let _ := ht
    let hkn : 1 < 2 := by decide
    let hnq : 2 < 16777153 := by norm_num
    let hcop : Nat.Coprime (Nat.factorial 2) 17 := by decide
    let sL := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 16777153) 4)
    let u : Fin 2 → Fin 2 → ZMod 17 := fun _ _ => 1
    let vC : Negacyclic ℤ 4 := (2 ^ 19 : ℕ) • 1
    (shamirTotalSumBfvDecodeErrorGame (m := 2) (t := 17) (q := 16777153) (ℓ := 6) (by decide)
      hkn hnq hcop 4 2 wit_hprim17 Finset.univ sL (fun _ => witCoinMat 2 6 4) (witCoinMat 2 6 4)
      (witCoinPoly 4) (witCoinFam 2 4) u).succProbability < 1 ∧
    (shamirTotalSumBgvDecodeErrorGame (m := 2) (t := 17) (q := 16777153) (ℓ := 6) (by decide)
      hkn hnq hcop 4 2 wit_hprim17 Finset.univ sL (fun _ => witCoinMat 2 6 4) (witCoinMat 2 6 4)
      (witCoinPoly 4) (witCoinFam 2 4) u).succProbability < 1 ∧
    (shamirTotalSumsCkksDecodeErrorGame (m := 2) (q := 16777153) (ℓ := 6) hkn hnq 4 (2 ^ 18 : ℝ) 1
      Finset.univ sL (fun _ => witCoinMat 2 6 4) (witCoinPoly 4) (witCoinFam 2 4) vC
      (fun _ => 2)).succProbability < 1 := by
  have hq : Fact (Nat.Prime 16777153) := ⟨wit_prime_shamir⟩
  have ht : Fact (Nat.Prime 17) := ⟨by decide⟩
  let sL := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 16777153) 4)
  let c := PMF.uniformOfFintype Bool
  have hbfv := succProbability_shamirTotalSumBfvDecodeErrorGame_le_of_subgaussian (m := 2) (t := 17)
    (q := 16777153) (k := 1) (n := 2) (ℓ := 6) (b := 4) (B_e := 5) (B_v := 5) (B_sm := 5)
    (by decide) (by decide) (by norm_num) (by decide) 2 wit_hprim17 (by norm_num) Finset.univ
    (by decide) sL (fun _ _ => c) witCoin 1 (fun _ => c) witCoin 1 (fun _ => c) witCoin 1
    (fun _ => c) witCoin 1 (fun _ _ _ => wit_coin_sub) (fun _ _ => wit_coin_sub)
    (fun _ => wit_coin_sub) (fun _ _ _ => wit_coin_sub) (fun _ _ => 1) (by norm_num [Nat.factorial])
  have hbgv := succProbability_shamirTotalSumBgvDecodeErrorGame_le_of_subgaussian (m := 2) (t := 17)
    (q := 16777153) (k := 1) (n := 2) (ℓ := 6) (b := 4) (B_e := 5) (B_v := 5) (B_sm := 5)
    (by decide) (by decide) (by norm_num) (by decide) 2 wit_hprim17 (by norm_num)
    Finset.univ (by decide) sL (fun _ _ => c) witCoin 1 (fun _ => c) witCoin 1 (fun _ => c)
    witCoin 1 (fun _ => c) witCoin 1 (fun _ _ _ => wit_coin_sub) (fun _ _ => wit_coin_sub)
    (fun _ => wit_coin_sub) (fun _ _ _ => wit_coin_sub) (fun _ _ => 1) (by norm_num [Nat.factorial])
  have hckks := succProbability_shamirTotalSumsCkksDecodeErrorGame_le_of_subgaussian (m := 2)
    (q := 16777153) (k := 1) (n := 2) (ℓ := 6) (b := 4) (B_e := 5) (B_v := 5) (B_sm := 5)
    (Δ := (2 ^ 18 : ℝ)) (ε_m := 0) (ε := 1) (by decide) (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) Finset.univ (fun _ => by decide) sL (fun _ _ => c) witCoin 1 (fun _ => c)
    witCoin 1 (fun _ => c) witCoin 1 (fun _ _ _ => wit_coin_sub) (fun _ _ => wit_coin_sub)
    (fun _ _ _ _ => wit_coin_sub) ((2 ^ 19 : ℕ) • 1) (fun _ => 2) wit_embed_two
    (fun _ => by norm_num [ckksTotalSumsErr])
    (fun _ => by norm_num [ckksTotalSumsErr, Nat.factorial, Fin.sum_univ_two])
  have hn1 : ¬ (2 ≤ 1 ∨ 6 = 0) := by decide
  have hn2 : ¬ (6 = 0) := by decide
  exact ⟨hq, ht,
    wit_lt_one_of_eq (a := 48) (b := 48) (c := 4) (d := 8) (hbfv.trans_eq (by
      simp only [hn2, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
      norm_num)) (by decide),
    wit_lt_one_of_eq (a := 48) (b := 48) (c := 4) (d := 8) (hbgv.trans_eq (by
      simp only [hn2, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
      norm_num)) (by decide),
    wit_lt_one_of_eq (a := 48) (b := 0) (c := 4) (d := 8) (hckks.trans_eq (by
      simp only [show (2 : ℕ) ≠ 0 by decide, hn1, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
      norm_num)) (by decide)⟩

-- W1d: Shamir exact `= 1` true-target input-noise-shift failure (`B = 1`, CKKS `shift = 2 ^ 19`).
private example :
    ∃ (hq : Fact (Nat.Prime 16777153)) (ht : Fact (Nat.Prime 17)),
    let _ := hq
    let _ := ht
    let hkn : 1 < 2 := by decide
    let hnq : 2 < 16777153 := by norm_num
    let hcop : Nat.Coprime (Nat.factorial 2) 17 := by decide
    let sLaw := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 16777153) 4)
    let u : Fin 2 → Fin 2 → ZMod 17 := fun _ _ => 1
    let δu : Fin 2 → Fin 2 → ZMod 17 := fun r c => if r.val = 0 ∧ c.val = 0 then 1 else 0
    let bfvShift := (BFV.delta 16777153 17 : ℤ) • BFV.plainLift
      ((batchEquiv (m := 2) (by decide) 2 wit_hprim17).symm δu)
    (shamirTotalSumBfvDecodeErrorGame (m := 2) (t := 17) (q := 16777153) (ℓ := 6) (by decide)
      hkn hnq hcop 4 2 wit_hprim17 Finset.univ sLaw (fun _ => witCoinMat 2 6 4) (witCoinMat 2 6 4)
      ((witCoinPoly 4).map (· + bfvShift)) (witCoinFam 2 4) u).succProbability = 1 ∧
    (shamirTotalSumBgvDecodeErrorGame (m := 2) (t := 17) (q := 16777153) (ℓ := 6) (by decide)
      hkn hnq hcop 4 2 wit_hprim17 Finset.univ sLaw (fun _ => witCoinMat 2 6 4) (witCoinMat 2 6 4)
      ((witCoinPoly 4).map fun v => v + ((16777153 / 17 : ℕ) : ℤ) • 1) (witCoinFam 2 4) u
      ).succProbability = 1 ∧
    (shamirTotalSumsCkksDecodeErrorGame (m := 2) (q := 16777153) (ℓ := 6) hkn hnq 4 (2 ^ 18 : ℝ) 1
      Finset.univ sLaw (fun _ => witCoinMat 2 6 4)
      ((witCoinPoly 4).map fun e => e + ((2 ^ 19 : ℕ) : ℤ) • 1) (witCoinFam 2 4) 0 0
      ).succProbability = 1 := by
  have hq : Fact (Nat.Prime 16777153) := ⟨wit_prime_shamir⟩
  have ht : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ⟨hq, ht, succProbability_shamirTotalSumBfvDecodeErrorGame_shift_eq_one (B_e := 1) (B_v := 1)
      (B_sm := 1) (by decide) (by decide) (by norm_num) (by decide) 2 wit_hprim17 (by norm_num)
      Finset.univ (by decide) _ _ _ _ _ _ _ wit_delta_sum_ne (fun _ _ => wit_coinMat_supp)
      (fun _ => wit_coinMat_supp) wit_coinPoly_supp (fun e he i _ => wit_coinFam_supp e he i)
      (by norm_num [Nat.factorial]),
    succProbability_shamirTotalSumBgvDecodeErrorGame_shift_eq_one (B_e := 1) (B_v := 1) (B_sm := 1)
      (by decide) (by decide) (by norm_num) (by decide) 2 wit_hprim17 (fun _ => by norm_num)
      Finset.univ (fun _ => by decide) _ _ _ _ _ _ (fun _ _ _ => wit_coinMat_supp)
      (fun _ _ => wit_coinMat_supp) (fun _ => wit_coinPoly_supp)
      (fun _ e he i _ => wit_coinFam_supp e he i) (fun _ => by norm_num [Nat.factorial]),
    succProbability_shamirTotalSumsCkksDecodeErrorGame_shift_eq_one (B_e := 1) (B_v := 1)
      (B_sm := 1) (shift := 2 ^ 19) (Δ := (2 ^ 18 : ℝ)) (ε_m := 0) (ε := 1) (by decide)
      (by decide) (by norm_num) (by norm_num) (fun _ => by norm_num) Finset.univ (by decide)
      _ _ _ _ 0 0 wit_embed_zero (fun _ _ => wit_coinMat_supp) wit_coinPoly_supp
      (fun e he i _ => wit_coinFam_supp e he i) (by norm_num [ckksTotalSumsErr, Nat.factorial])
      (by norm_num [ckksTotalSumsErr])⟩

-- W2: Boundaries: additive `n = 0` (`b = ℓ = 0`), rotation-free `m = 1` CKKS (`b = ℓ = 0`), and
-- non-coprime BGV rejection (`t = 17, q = 17 * 2 ^ 10` additive and prime `q = t = 17` Shamir).
private example :
    ∃ (ht : Fact (Nat.Prime 17)), let _ := ht
    let s0 : PMF (Fin 0 → Negacyclic (ZMod 65536) 4) := PMF.pure Fin.elim0
    let s2 : PMF (Fin 2 → Negacyclic (ZMod 65536) 2) := PMF.pure 0
    ¬ Nat.Coprime 17 (17 * 2 ^ 10) ∧ ¬ Nat.Coprime 17 17 ∧
    (totalSumBfvDecodeErrorGame (m := 2) (t := 17) (q := 65536) (ℓ := 0) (n := 0) (by decide) 0 2
      wit_hprim17 s0 (fun _ => PMF.pure Fin.elim0) (PMF.pure Fin.elim0) (PMF.pure 0)
      (PMF.pure Fin.elim0) (fun _ _ => 1)).succProbability ≤ 0 ∧
    (totalSumsCkksDecodeErrorGame (m := 1) (q := 65536) (ℓ := 0) (n := 2) 0 (1 : ℝ) 0
      s2 Fin.elim0 (PMF.pure 0) (PMF.pure 0) 0 0).succProbability ≤ 0 ∧
    (totalSumBgvDecodeErrorGame (m := 2) (t := 17) (q := 17 * 2 ^ 10) (ℓ := 0) (n := 0)
      (by decide) 0 2 wit_hprim17 (PMF.pure Fin.elim0) (fun _ => PMF.pure Fin.elim0)
      (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure Fin.elim0) (fun _ _ => 0)).succProbability = 1 ∧
    (shamirTotalSumBgvDecodeErrorGame (m := 2) (t := 17) (q := 17) (k := 1) (n := 2) (ℓ := 0)
      (by decide) (by decide) (by decide) (by decide) 0 2 wit_hprim17 Finset.univ (PMF.pure 0)
      (fun _ => PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (fun _ _ => 0)).succProbability = 1 := by
  have ht : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hz {α : Type} (p : α) {P : α → Prop} (hp : P p) :
      (PMF.pure p).toOuterMeasure {x | ¬ P x} ≤ (0 : ℝ≥0) :=
    toOuterMeasure_bad_le_zero_of_supp fun x hx => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hp
  refine ⟨ht, by decide, by decide, ?_, ?_,
    succProbability_totalSumBgvDecodeErrorGame_of_not_coprime (by decide) 0 2 wit_hprim17
      (by decide) _ _ _ _ _ _,
    succProbability_shamirTotalSumBgvDecodeErrorGame_of_not_coprime (by decide) (by decide)
      (by decide) (by decide) 0 2 wit_hprim17 (by decide) _ _ _ _ _ _ _⟩
  · simpa only [or_true, true_or, ↓reduceIte, add_zero] using
      succProbability_totalSumBfvDecodeErrorGame_le (B_e := 0) (B_v := 0) (B_sm := 0)
        (δ_rot := 1) (δ_swap := 1) (δ_v := 0) (δ_sm := 1) (by decide) 2 wit_hprim17
        (fun h => absurd rfl h) _ _ _ _ _ _ (by norm_num)
        (fun ⟨_, hn, _⟩ => absurd rfl hn) (fun ⟨hn, _⟩ => absurd rfl hn)
        (hz 0 fun _ => by simp) (fun hn => absurd rfl hn)
  · simpa only [le_refl, true_or, ↓reduceIte, add_zero, show (2 : ℕ) ≠ 0 by decide] using
      succProbability_totalSumsCkksDecodeErrorGame_le (m := 1) (q := 65536) (ℓ := 0) (n := 2)
        (b := 0) (B_e := 0) (B_v := 0) (B_sm := 0) (δ_rot := 1) (δ_v := 0) (δ_sm := 0)
        (Δ := (1 : ℝ)) (ε_m := 0) (ε := 0) (by decide) (by norm_num)
        (fun _ h => absurd h (by decide)) _ _ _ _ 0 0 (fun _ => by simp)
        (by norm_num [ckksTotalSumsErr]) (by norm_num [ckksTotalSumsErr])
        (fun ⟨h, _, _⟩ => absurd h (by decide)) (hz 0 fun _ => by simp)
        (fun _ => hz 0 fun _ _ => by simp)

end Cslib.Crypto.RLWE.ThresholdFHE
