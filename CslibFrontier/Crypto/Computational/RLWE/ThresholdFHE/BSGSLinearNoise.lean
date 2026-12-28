/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BSGSLinear
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CollectiveAutKeyNoise
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Additive Threshold Packed BSGS Linear Transforms

Companion to `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BSGSLinear`, formalizing bundled
shift-`0`-skipping collective BSGS key laws, reusable outer-measure peeling and input-shift helper
lemmas, probabilistic decoding-error games, tail union bounds, independent sub-Gaussian
specializations, and exact `= 1` true-target additive input-noise-shift failure theorems for
1-round additive `n`-of-`n` threshold RLWE baby-step / giant-step diagonal linear transforms across
BFV, BGV, and CKKS (Shamir `(k + 1)`-of-`n` companions live in
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirBSGSLinearNoise`). Background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [Hoeffding1963],
[Vershynin2018].

## Scope

* Passive (honest-but-curious) model over `Negacyclic (ZMod q) (2 ^ m)` with independent `PMF` laws
  and no PPT witnesses. Distributed key-generation transcripts, active corruptions, adaptive
  committee selection, swapped-row `fullLinear`, and runtime certificates are outside scope.
* **Shift-`0`-skipping keys**: `collectiveBsgsKeysLaw` samples only active baby keys
  (`Fin (n₁ - 1)` at `5 ^ (j.val + 1)`) and active giant keys (`Fin (n₂ - 1)` at
  `5 ^ ((i.val + 1) * n₁)`) via `collectiveAutKeyLaw`, filling slot `0` with `⟨fun _ => ⟨0, 0⟩⟩`
  so inactive slot `0` is neither guarded nor charged.
* **BGV coprimality (`Nat.Coprime t q`)**: following `CollectiveEvalKeyNoise`,
  `bsgsDiagBgvDecodeErrorGame` fails closed (`PMF.pure true`, `succProbability = 1`) whenever
  `¬ Nat.Coprime t q`. The tail bounds assume `hcop_tq`, `_of_not_coprime` proves exact rejection,
  and `_shift_eq_one` guards active hypotheses on `Nat.Coprime t q →`.
* **Guards and empty factors**: no game short-circuits to `PMF.pure false`. Rotation tails are
  guarded by `1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 →` / `1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 →`, with an extra `0 < n₂` /
  `0 < n₁` guard in CKKS (where `m = 0` allows `n₁ = 0 ∨ n₂ = 0`, `bsgsDiag = 0`, and
  input/smudging tails are likewise guarded on `0 < n₁ ∧ 0 < n₂`, as are `hΔ` in CKKS `_le` and
  `_le_of_subgaussian`). Smudging tails in `*_le` are guarded on `n ≠ 0 →`.
* **Modulus and total-division convention**: additive BFV/BGV main theorems derive `NeZero q` from
  `hdec` (when active); the games, BGV `_of_not_coprime` / `_shift_eq_one`, and CKKS theorems take
  `[NeZero q]` (allowing `m = 0` / `n₁ = 0` on CKKS). No positivity guard is placed on `σ_* : ℝ≥0`:
  `2 * Real.exp (-(B + 1)² / 0) = 2 * 1 = 2`, a valid trivial bound. Secret shares `sLaw` carry no
  norm bound.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.CollectiveBsgsKeys`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveBsgsKeysLaw`
* `Cslib.Crypto.RLWE.ThresholdFHE.bsgsDiagBfvDecodeErrorGame`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bsgsDiagBgvDecodeErrorGame`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bsgsDiagCkksDecodeErrorGame`

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_collectiveBsgsKeys_enc_le`
* `Cslib.Crypto.RLWE.ThresholdFHE.bsgs_bgv_shift_ne`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bsgs_ckks_msg_shift_bd`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bsgs_ckks_mulVec_shift`
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagBfvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagBfvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagBfvDecodeErrorGame_shift_eq_one`
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagBgvDecodeErrorGame_of_not_coprime`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagBgvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagBgvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagBgvDecodeErrorGame_shift_eq_one`
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagCkksDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagCkksDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bsgsDiagCkksDecodeErrorGame_shift_eq_one`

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
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  JASA 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018], Cambridge Univ. Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching Cslib.Probability
open ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Shift-`0`-Skipping Collective BSGS Key Bundle and Helpers -/

/-- Bundled collective rotation keys for `SlotBatching.bsgsDiag`: `n₁` baby-step keys and `n₂`
giant-step keys over `Negacyclic (ZMod q) (2 ^ m)` (slot `0` unused by `rotStep`). -/
structure CollectiveBsgsKeys (m q ℓ n₁ n₂ : ℕ) where
  /-- Baby-step Galois rotation keys (`5 ^ j` for `1 ≤ j < n₁`; slot `0` unused). -/
  babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ
  /-- Giant-step Galois rotation keys (`5 ^ (i * n₁)` for `1 ≤ i < n₂`; slot `0` unused). -/
  giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ

/-- Shift-`0`-skipping sampling law for `CollectiveBsgsKeys`: independently samples active baby
keys (`Fin (n₁ - 1)` at `5 ^ (j.val + 1)`) and active giant keys (`Fin (n₂ - 1)` at
`5 ^ ((i.val + 1) * n₁)`) via `collectiveAutKeyLaw`, filling index `0` with `⟨fun _ => ⟨0, 0⟩⟩`. -/
@[expose] noncomputable def collectiveBsgsKeysLaw {m q ℓ n n₁ n₂ : ℕ} [NeZero q]
    (η b : ℕ) (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) :
    PMF (CollectiveBsgsKeys m q ℓ n₁ n₂) := do
  let babyAct ← Probability.PMF.pi fun j : Fin (n₁ - 1) =>
    collectiveAutKeyLaw η b (5 ^ (j.val + 1)) (Odd.pow odd_five) s (babyErrLaw j)
  let giantAct ← Probability.PMF.pi fun i : Fin (n₂ - 1) =>
    collectiveAutKeyLaw η b (5 ^ ((i.val + 1) * n₁)) (Odd.pow odd_five) s (giantErrLaw i)
  pure ⟨fun j => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else babyAct ⟨j.val - 1, by omega⟩,
    fun i => if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else giantAct ⟨i.val - 1, by omega⟩⟩

private theorem bsgsKey_unpack {d q ℓ n K B_e : ℕ} (η b : ℕ) (step : ℕ → ℕ)
    (s : Fin n → Negacyclic (ZMod q) d) (act : Fin (K - 1) → KeySwitchKey d q ℓ)
    (hact : ∀ r : Fin (K - 1),
      IsCollectiveAutKey η b (5 ^ step (r.val + 1)) (Odd.pow odd_five) B_e s (act r)) :
    ∃ (a : Fin K → Fin ℓ → Negacyclic (ZMod q) d) (shares : Fin K → Fin n → KeySwitchKey d q ℓ)
      (e : Fin n → Fin K → Fin ℓ → Negacyclic ℤ d),
      (fun j : Fin K => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else act ⟨j.val - 1, by omega⟩) =
        (fun j => collectiveAutKey (a j) (shares j)) ∧ (∀ j : Fin K, j.val ≠ 0 → ∀ i : Fin n,
        shares j i = collectiveAutKeyShare η b (5 ^ step j.val) (Odd.pow odd_five)
          (a j) (s i) (fun l => castPoly (e i j l))) ∧
      ∀ i j, j.val ≠ 0 → ∀ l idx, |(e i j l).coeffs idx| ≤ (B_e : ℤ) := by
  choose aA eA hEq heA using hact
  let a : Fin K → Fin ℓ → Negacyclic (ZMod q) d :=
    fun j => if h : j.val = 0 then 0 else aA ⟨j.val - 1, by omega⟩
  let e : Fin n → Fin K → Fin ℓ → Negacyclic ℤ d :=
    fun i j => if h : j.val = 0 then 0 else eA ⟨j.val - 1, by omega⟩ i
  let shares : Fin K → Fin n → KeySwitchKey d q ℓ :=
    fun j i => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩
      else collectiveAutKeyShare η b (5 ^ step j.val) (Odd.pow odd_five)
        (a j) (s i) (fun l => castPoly (e i j l))
  refine ⟨a, shares, e, funext fun j => ?_, fun j hj i => by simp [shares, hj],
    fun i j hj l idx => ?_⟩
  · by_cases h : j.val = 0
    · simp only [h, ↓reduceDIte, shares, collectiveAutKey]
      exact congrArg KeySwitchKey.mk (funext fun l => by simp [a, h])
    · simp only [h, ↓reduceDIte, shares, a, e]
      have hsub : (⟨j.val - 1, by omega⟩ : Fin (K - 1)).val + 1 = j.val := by
        dsimp only
        omega
      simpa only [hsub] using hEq ⟨j.val - 1, by omega⟩
  · simpa only [e, hj, ↓reduceDIte] using heA ⟨j.val - 1, by omega⟩ i l idx

/-- Peels a `collectiveBsgsKeysLaw` sample, uniform mask, input noise, and smudging noise,
charging `0` for any inactive rotation family (`nᵢ ≤ 1 ∨ n = 0 ∨ ℓ = 0`). -/
theorem toOuterMeasure_collectiveBsgsKeys_enc_le {m q ℓ n n₁ n₂ B_e : ℕ} [NeZero q]
    (η b : ℕ) (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (goodV : Negacyclic ℤ (2 ^ m) → Prop) (goodSm : (Fin n → Negacyclic ℤ (2 ^ m)) → Prop)
    (ev : Set Bool) (out : CollectiveBsgsKeys m q ℓ n₁ n₂ → Negacyclic (ZMod q) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → (Fin n → Negacyclic ℤ (2 ^ m)) → Bool)
    {δ_baby δ_giant δ_v δ_sm : ℝ≥0}
    (hbaby : n ≠ 0 ∧ ℓ ≠ 0 → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_baby)
    (hgiant : n ≠ 0 ∧ ℓ ≠ 0 → ∀ j,
      (giantErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_giant)
    (hv : vLaw.toOuterMeasure {v | ¬ goodV v} ≤ δ_v)
    (hsm : smudgLaw.toOuterMeasure {e | ¬ goodSm e} ≤ δ_sm)
    (hclean : ∀ (aB : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
      (bSh : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
      (eB : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
      (aG : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
      (gSh : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
      (eG : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m)) a_in v_in e_sm,
      (∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
        bSh j i = collectiveAutKeyShare η b (5 ^ j.val) (Odd.pow odd_five)
          (aB j) (s i) (fun l => castPoly (eB i j l))) →
      (∀ i j, j.val ≠ 0 → ∀ l idx, |(eB i j l).coeffs idx| ≤ (B_e : ℤ)) →
      (∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
        gSh j i = collectiveAutKeyShare η b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
          (aG j) (s i) (fun l => castPoly (eG i j l))) →
      (∀ i j, j.val ≠ 0 → ∀ l idx, |(eG i j l).coeffs idx| ≤ (B_e : ℤ)) → goodV v_in → goodSm e_sm →
      out ⟨fun j => collectiveAutKey (aB j) (bSh j),
           fun j => collectiveAutKey (aG j) (gSh j)⟩ a_in v_in e_sm ∉ ev) :
    ((collectiveBsgsKeysLaw η b s babyErrLaw giantErrLaw).bind fun keys =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        vLaw.bind fun v => smudgLaw.map fun e_sm => out keys a v e_sm).toOuterMeasure ev ≤
      ((if n₁ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby) +
        (if n₂ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant) +
        (δ_v + δ_sm) : ℝ≥0) := by
  dsimp only [collectiveBsgsKeysLaw]
  let cont := fun keys : CollectiveBsgsKeys m q ℓ n₁ n₂ =>
    (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
      vLaw.bind fun v => smudgLaw.map fun e_sm => out keys a v e_sm
  have hrew : ((Probability.PMF.pi fun j : Fin (n₁ - 1) =>
        collectiveAutKeyLaw η b (5 ^ (j.val + 1)) (Odd.pow odd_five) s (babyErrLaw j)).bind
      fun bAct => (Probability.PMF.pi fun i : Fin (n₂ - 1) =>
        collectiveAutKeyLaw η b (5 ^ ((i.val + 1) * n₁)) (Odd.pow odd_five) s (giantErrLaw i)).bind
        fun gAct => PMF.pure ⟨fun j => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩
            else bAct ⟨j.val - 1, by omega⟩, fun i => if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩
            else gAct ⟨i.val - 1, by omega⟩⟩).bind cont =
      (Probability.PMF.pi fun j : Fin (n₁ - 1) =>
        collectiveAutKeyLaw η b (5 ^ (j.val + 1)) (Odd.pow odd_five) s (babyErrLaw j)).bind
      fun bAct => (Probability.PMF.pi fun i : Fin (n₂ - 1) =>
        collectiveAutKeyLaw η b (5 ^ ((i.val + 1) * n₁)) (Odd.pow odd_five) s (giantErrLaw i)).bind
        fun gAct => cont ⟨fun j => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩
            else bAct ⟨j.val - 1, by omega⟩, fun i => if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩
            else gAct ⟨i.val - 1, by omega⟩⟩ := by simp only [PMF.bind_bind, PMF.pure_bind]
  refine (congrArg (fun p => p.toOuterMeasure ev) hrew).trans_le ?_
  refine (toOuterMeasure_pi_collectiveAutKeyLaw_bind_le η b
    (fun j : Fin (n₁ - 1) => 5 ^ (j.val + 1)) (fun _ => Odd.pow odd_five) s babyErrLaw ev _
    (δ := fun _ => δ_baby) (fun ⟨hn, hℓ, _⟩ j => hbaby ⟨hn, hℓ⟩ j)
    fun bAct hbAct => toOuterMeasure_pi_collectiveAutKeyLaw_bind_le η b
      (fun i : Fin (n₂ - 1) => 5 ^ ((i.val + 1) * n₁)) (fun _ => Odd.pow odd_five) s giantErrLaw
      ev _ (δ := fun _ => δ_giant) (fun ⟨hn, hℓ, _⟩ i => hgiant ⟨hn, hℓ⟩ i)
      fun gAct hgAct => by
        obtain ⟨aB, bSh, eB, hBeq, hBsh, heB⟩ := bsgsKey_unpack η b id s bAct hbAct
        obtain ⟨aG, gSh, eG, hGeq, hGsh, heG⟩ := bsgsKey_unpack η b (· * n₁) s gAct hgAct
        refine PMF.toOuterMeasure_bind_le _ _ _ (error := ((δ_v + δ_sm : ℝ≥0) : ℝ≥0∞)) fun a_in =>
          toOuterMeasure_bind_tail_le vLaw _ goodV ev hv fun v_in hv' =>
            (toOuterMeasure_bind_tail_le smudgLaw (fun e_sm => PMF.pure (out _ a_in v_in e_sm))
              goodSm ev (err := 0) hsm fun e_sm hsm' => by
                rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by
                  simpa only [hBeq, hGeq] using
                    hclean aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm')]
                exact le_rfl
              ).trans_eq (by rw [add_zero])).trans_eq ?_
  have hS (K : ℕ) (δ : ℝ≥0) :
      (if n = 0 ∨ ℓ = 0 ∨ 2 ^ m = 0 then (0 : ℝ≥0) else ∑ _ : Fin (K - 1), δ) =
        if K ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((K - 1 : ℕ) : ℝ≥0) * δ := by
    by_cases hK : K ≤ 1
    · simp [hK, show K - 1 = 0 by omega]
    · by_cases h0 : n = 0 ∨ ℓ = 0 <;> simp [hK, h0]
  rw [hS n₁ δ_baby, hS n₂ δ_giant]
  push_cast
  ring

private theorem bsgs_sm_tail_guard {d n B_sm : ℕ} (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    {δ_sm : ℝ≥0}
    (hsm : n ≠ 0 →
      smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤
      ((if n = 0 then 0 else δ_sm : ℝ≥0) : ℝ≥0∞) := by
  by_cases hn0 : n = 0
  · subst hn0
    simpa only [↓reduceIte] using
      toOuterMeasure_bad_le_zero_of_supp (p := smudgLaw) fun _ _ i => i.elim0
  · simpa only [hn0, ↓reduceIte] using hsm hn0

/-- Under `Nat.Coprime t q`, subtracting `q` across all slots shifts the matrix image. -/
theorem bsgs_bgv_shift_ne {m t q : ℕ} (hcop_tq : Nat.Coprime t q)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hM : ∃ row col, (M row).mulVec (fun _ => (1 : ZMod t)) col ≠ 0) : (fun row => (M row).mulVec
        (((u - fun _ _ => (q : ZMod t)) : Fin 2 → Fin (2 ^ m / 2) → ZMod t) row)) ≠
      (fun row => (M row).mulVec (u row)) := by
  obtain ⟨row, col, hne⟩ := hM
  have hunit : IsUnit (q : ZMod t) := by
    simpa only [ZMod.coe_unitOfCoprime] using (ZMod.unitOfCoprime q hcop_tq.symm).isUnit
  intro heq
  have h := congrFun (congrFun heq row) col
  have hsc : (fun _ : Fin (2 ^ m / 2) => (q : ZMod t)) = (q : ZMod t) • (fun _ => (1 : ZMod t)) :=
    funext fun _ => by simp
  change ((M row).mulVec (u row - fun _ => (q : ZMod t))) col = ((M row).mulVec (u row)) col at h
  rw [Matrix.mulVec_sub, Pi.sub_apply, hsc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    sub_eq_self] at h
  exact hne (hunit.mul_right_eq_zero.mp h)

/-- Triangle bound on the canonical embedding norm of `msg + (shift : ℤ) • 1`. -/
theorem bsgs_ckks_msg_shift_bd {m shift : ℕ} {B_msg : ℝ} (msg : Negacyclic ℤ (2 ^ m))
    (hmsg : ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ B_msg)
    (j : Fin (2 ^ m / 2)) : ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (msg + (shift : ℤ) • 1) j‖ ≤
      B_msg + (shift : ℝ) := by
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, map_add, Pi.add_apply, map_natCast, Pi.natCast_apply]
  exact (norm_add_le _ _).trans (add_le_add (hmsg j) (by simp))

/-- Norm of the CKKS matrix-image shift induced by adding `(shift : ℤ) • 1` to `msg`. -/
theorem bsgs_ckks_mulVec_shift {m shift : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (msg : Negacyclic ℤ (2 ^ m))
    (r : Fin (2 ^ m / 2)) :
    ‖M.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) (msg + (shift : ℤ) • 1) j /
        (Δ : ℂ)) r -
      M.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j / (Δ : ℂ)) r‖ =
      (shift : ℝ) / Δ * ‖M.mulVec (fun _ => (1 : ℂ)) r‖ := by
  have hfun : (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) (msg + (shift : ℤ) • 1) j /
      (Δ : ℂ)) = (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j / (Δ : ℂ)) +
      ((shift : ℂ) / (Δ : ℂ)) • (fun _ => (1 : ℂ)) := funext fun j => by
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, map_add, Pi.add_apply, map_natCast,
      Pi.natCast_apply, add_div]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [hfun, Matrix.mulVec_add, Pi.add_apply, add_sub_cancel_left, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_of_nonneg hΔ.le]

/-! ### 2. Additive `n`-of-`n` Threshold BSGS Decoding-Error Games -/

/-- Additive `n`-of-`n` threshold BFV `SlotBatching.bsgsDiag` decoding-error game against target
`fun row => (M row).mulVec (u row)`. -/
@[expose] noncomputable def bsgsDiagBfvDecodeErrorGame {m t q ℓ n n₁ n₂ : ℕ} [NeZero q]
    [Fact t.Prime] (hm : 1 ≤ m) (b : ℕ) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sLaw
  let keys ← collectiveBsgsKeysLaw 1 b s babyErrLaw giantErrLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v_in ← vLaw
  let e_sm ← smudgLaw
  let ctOut := bsgsDiag b ℓ n₁ n₂ keys.babyKeys keys.giantKeys diagPt
    (BFV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
  pure (decide (batchEquiv hm ζ hprim
    (bfvDecrypt t Finset.univ ctOut fun i => bfvPartial ctOut (s i) (e_sm i)) ≠
      fun row => (M row).mulVec (u row)))

/-- Tail union bound for `bsgsDiagBfvDecodeErrorGame` (derives `NeZero q` from `hdec`). -/
theorem succProbability_bsgsDiagBfvDecodeErrorGame_le {m t q ℓ n n₁ n₂ b B_e B_d B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) + n * B_sm) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q)
    {δ_baby δ_giant δ_v δ_sm : ℝ≥0}
    (hbaby : 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_baby)
    (hgiant : 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j,
      (giantErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_giant)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : n ≠ 0 →
      smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bsgsDiagBfvDecodeErrorGame hm b ζ hprim sLaw babyErrLaw giantErrLaw vLaw smudgLaw M diagPt
      u).succProbability ≤ (if n₁ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby) +
        (if n₂ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant) +
        (δ_v + if n = 0 then 0 else δ_sm) := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  unfold bsgsDiagBfvDecodeErrorGame
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_collectiveBsgsKeys_enc_le 1 b s babyErrLaw giantErrLaw vLaw smudgLaw _ _
        {true} _ (fun ⟨h2, h3⟩ j => hbaby ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt), h2,
          h3⟩ j) (fun ⟨h2, h3⟩ j => hgiant ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt),
          h2, h3⟩ j) hv (bsgs_sm_tail_guard smudgLaw hsm)
        fun aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm' => by
          have hok : batchEquiv hm ζ hprim (bfvDecrypt t Finset.univ _ fun i =>
              bfvPartial _ (s i) (e_sm i)) = fun row => (M row).mulVec (u row) :=
            funext fun row => funext fun col =>
              batchEquiv_threshold_bsgsDiag_bfvDecrypt hm ζ hprim hn b ℓ B_e B_d B_v B_sm hq s
                aB bSh eB hBsh heB aG gSh eG hGsh heG M diagPt hdiag_mod hdiag_bd _ u v_in e_sm
                (BFV.phase_encrypt t _ a_in v_in _) hv' hsm' hdec row col
          exact fun h => (decide_eq_true_eq.mp (Set.mem_singleton_iff.mp h)) hok

/-- Sub-Gaussian tail specialization of `succProbability_bsgsDiagBfvDecodeErrorGame_le`. -/
theorem succProbability_bsgsDiagBfvDecodeErrorGame_le_of_subgaussian
    {m t q ℓ n n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact t.Prime] {Ω_b Ω_g Ω_v Ω_sm : Type*}
    [Finite Ω_b] [Finite Ω_g] [Finite Ω_v] [Finite Ω_sm]
    [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [MeasurableSpace Ω_g] [MeasurableSingletonClass Ω_g]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_b : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_g : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_g) (val_g : Ω_g → ℤ) (σ_g : ℝ≥0)
    (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_b : 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b j p).toMeasure)
    (hsub_g : 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_g x : ℝ)) (σ_g ^ 2) (μ_g j p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : n ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) + n * B_sm) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bsgsDiagBfvDecodeErrorGame hm b ζ hprim sLaw
      (fun j => (Probability.PMF.pi (μ_b j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_b (ω ((i, l), idx)))
      (fun j => (Probability.PMF.pi (μ_g j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_g (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      M diagPt u).succProbability ≤
      (if n₁ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))) +
      (if n₂ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_g : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       if n = 0 then 0 else Real.toNNReal (((n * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_bsgsDiagBfvDecodeErrorGame_le hm ζ hprim hn hq sLaw _ _ _ _ M diagPt hdiag_mod
    hdiag_bd u hdec
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_b j) val_b σ_b B_e (hsub_b h j))
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_g j) val_g σ_g B_e (hsub_g h j))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun hn0 => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le μ_sm val_sm σ_sm B_sm (hsub_sm hn0))

/-- Exact `= 1` true-target failure for `bsgsDiagBfvDecodeErrorGame` under a plaintext-step shift
`δu` with nonzero image `fun row => (M row).mulVec (δu row)`. -/
theorem succProbability_bsgsDiagBfvDecodeErrorGame_shift_eq_one
    {m t q ℓ n n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u δu : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (hδu : (fun row => (M row).mulVec (δu row)) ≠ 0)
    (hbaby_supp : 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (babyErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hgiant_supp : 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (giantErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * (B_v + q % t) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) + n * B_sm) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) :=
      (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm δu)
    (bsgsDiagBfvDecodeErrorGame hm b ζ hprim sLaw babyErrLaw giantErrLaw
      (vLaw.map fun v => v + shift) smudgLaw M diagPt u).succProbability = 1 := by
  intro _ shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold bsgsDiagBfvDecodeErrorGame
  refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
    (toOuterMeasure_collectiveBsgsKeys_enc_le (δ_baby := 0) (δ_giant := 0) (δ_v := 0) (δ_sm := 0)
      1 b s babyErrLaw giantErrLaw _ smudgLaw
      (fun v => ∀ idx, |(v - shift).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
      (fun ⟨h2, h3⟩ j => toOuterMeasure_bad_le_zero_of_supp
        (hbaby_supp ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt), h2, h3⟩ j))
      (fun ⟨h2, h3⟩ j => toOuterMeasure_bad_le_zero_of_supp
        (hgiant_supp ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt), h2, h3⟩ j))
      (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) vLaw shift hv_supp)
      (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
      fun aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm' => by
        obtain ⟨hph, hv_eff⟩ := batchEquiv_bfv_shift_phase_eq hm hprim (∑ i, s i) a_in v_in u δu
          hv'
        have hok : batchEquiv hm ζ hprim (bfvDecrypt t Finset.univ _ fun i =>
            bfvPartial _ (s i) (e_sm i)) = fun row => (M row).mulVec ((u + δu) row) :=
          funext fun row => funext fun col =>
            batchEquiv_threshold_bsgsDiag_bfvDecrypt hm ζ hprim hn b ℓ B_e B_d (B_v + q % t) B_sm
              hq s aB bSh eB hBsh heB aG gSh eG hGsh heG M diagPt hdiag_mod hdiag_bd _ (u + δu) _
              e_sm hph hv_eff hsm' hdec row col
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
        exact fun h => hδu (funext fun row => by
          have hr := congrFun (hok.symm.trans h) row
          simp only [Pi.add_apply, Matrix.mulVec_add, add_eq_left] at hr
          exact hr)
    ).trans (by simp)).trans (by simp)

/-- Additive `n`-of-`n` threshold BGV `SlotBatching.bsgsDiag` decoding-error game: fails closed
with `PMF.pure true` whenever `¬ Nat.Coprime t q`. -/
@[expose] noncomputable def bsgsDiagBgvDecodeErrorGame {m t q ℓ n n₁ n₂ : ℕ} [NeZero q]
    [Fact t.Prime] (hm : 1 ≤ m) (b : ℕ) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := if Nat.Coprime t q then do
    let s ← sLaw
    let keys ← collectiveBsgsKeysLaw t b s babyErrLaw giantErrLaw
    let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
    let v_in ← vLaw
    let e_sm ← smudgLaw
    let ctOut := bsgsDiag b ℓ n₁ n₂ keys.babyKeys keys.giantKeys diagPt
      (BGV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
    pure (decide (batchEquiv hm ζ hprim
      (bgvDecrypt t Finset.univ ctOut fun i => bgvPartial t ctOut (s i) (e_sm i)) ≠
        fun row => (M row).mulVec (u row)))
  else PMF.pure true

/-- When `¬ Nat.Coprime t q`, `bsgsDiagBgvDecodeErrorGame` fails closed with probability `1`. -/
theorem succProbability_bsgsDiagBgvDecodeErrorGame_of_not_coprime {m t q ℓ n n₁ n₂ : ℕ} [NeZero q]
    [Fact t.Prime] (hm : 1 ≤ m) (b : ℕ) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hncop : ¬ Nat.Coprime t q)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    (bsgsDiagBgvDecodeErrorGame hm b ζ hprim sLaw babyErrLaw giantErrLaw vLaw smudgLaw M diagPt
      u).succProbability = 1 := by
  rw [bsgsDiagBgvDecodeErrorGame, ite_eq_right hncop, Game.succProbability_pure_true]

/-- Tail union bound for `bsgsDiagBgvDecodeErrorGame` under `Nat.Coprime t q`. -/
theorem succProbability_bsgsDiagBgvDecodeErrorGame_le {m t q ℓ n n₁ n₂ b B_e B_d B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hcop_tq : Nat.Coprime t q)
    (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_v) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t +
        n * t * B_sm) < q)
    {δ_baby δ_giant δ_v δ_sm : ℝ≥0}
    (hbaby : 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_baby)
    (hgiant : 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j,
      (giantErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_giant)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : n ≠ 0 →
      smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bsgsDiagBgvDecodeErrorGame hm b ζ hprim sLaw babyErrLaw giantErrLaw vLaw smudgLaw M diagPt
      u).succProbability ≤ (if n₁ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby) +
        (if n₂ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant) +
        (δ_v + if n = 0 then 0 else δ_sm) := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  dsimp only [bsgsDiagBgvDecodeErrorGame]
  rw [ite_eq_left hcop_tq]
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_collectiveBsgsKeys_enc_le t b s babyErrLaw giantErrLaw vLaw smudgLaw _ _
        {true} _ (fun ⟨h2, h3⟩ j => hbaby ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt), h2,
          h3⟩ j) (fun ⟨h2, h3⟩ j => hgiant ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt),
          h2, h3⟩ j) hv (bsgs_sm_tail_guard smudgLaw hsm)
        fun aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm' => by
          let mIn := (batchEquiv hm ζ hprim).symm u
          have hok : batchEquiv hm ζ hprim (bgvDecrypt t Finset.univ _ fun i =>
              bgvPartial t _ (s i) (e_sm i)) = fun row => (M row).mulVec (u row) :=
            funext fun row => funext fun col =>
              batchEquiv_threshold_bsgsDiag_bgvDecrypt hm ζ hprim hn b ℓ B_e B_d _ B_sm hq s
                aB bSh eB hBsh heB aG gSh eG hGsh heG M diagPt hdiag_mod hdiag_bd _
                (centerLiftPoly mIn + (t : ℤ) • v_in) u e_sm
                (BGV.phase_encrypt t _ a_in v_in mIn)
                (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
                (BGV.abs_encrypt_phase_le mIn hv') hsm' hdec row col
          exact fun h => (decide_eq_true_eq.mp (Set.mem_singleton_iff.mp h)) hok

/-- Sub-Gaussian tail specialization of `succProbability_bsgsDiagBgvDecodeErrorGame_le`. -/
theorem succProbability_bsgsDiagBgvDecodeErrorGame_le_of_subgaussian
    {m t q ℓ n n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact t.Prime] {Ω_b Ω_g Ω_v Ω_sm : Type*}
    [Finite Ω_b] [Finite Ω_g] [Finite Ω_v] [Finite Ω_sm]
    [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [MeasurableSpace Ω_g] [MeasurableSingletonClass Ω_g]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hcop_tq : Nat.Coprime t q)
    (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_b : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_g : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_g) (val_g : Ω_g → ℤ) (σ_g : ℝ≥0)
    (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_b : 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b j p).toMeasure)
    (hsub_g : 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_g x : ℝ)) (σ_g ^ 2) (μ_g j p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : n ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_v) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t +
        n * t * B_sm) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bsgsDiagBgvDecodeErrorGame hm b ζ hprim sLaw
      (fun j => (Probability.PMF.pi (μ_b j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_b (ω ((i, l), idx)))
      (fun j => (Probability.PMF.pi (μ_g j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_g (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      M diagPt u).succProbability ≤
      (if n₁ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))) +
      (if n₂ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_g : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       if n = 0 then 0 else Real.toNNReal (((n * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_bsgsDiagBgvDecodeErrorGame_le hm ζ hprim hn hcop_tq hq sLaw _ _ _ _ M diagPt
    hdiag_mod hdiag_bd u hdec
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_b j) val_b σ_b B_e (hsub_b h j))
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_g j) val_g σ_g B_e (hsub_g h j))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun hn0 => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le μ_sm val_sm σ_sm B_sm (hsub_sm hn0))

/-- Unconditional exact `= 1` true-target failure for `bsgsDiagBgvDecodeErrorGame` under the
`⌊q / t⌋ • 1` input-noise shift (active hypotheses guarded on `Nat.Coprime t q →`). -/
theorem succProbability_bsgsDiagBgvDecodeErrorGame_shift_eq_one
    {m t q ℓ n n₁ n₂ b B_e B_d B_v B_sm : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : Nat.Coprime t q → n₂ * n₁ = 2 ^ m / 2)
    (hq : Nat.Coprime t q → n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : Nat.Coprime t q → ∀ i j,
      castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : Nat.Coprime t q → ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hM : Nat.Coprime t q → ∃ row col, (M row).mulVec (fun _ => (1 : ZMod t)) col ≠ 0)
    (hbaby_supp : Nat.Coprime t q → 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (babyErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hgiant_supp : Nat.Coprime t q → 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (giantErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : Nat.Coprime t q → ∀ v ∈ vLaw.support, ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : Nat.Coprime t q → ∀ e ∈ smudgLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : Nat.Coprime t q → 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_v + q % t) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t +
        n * t * B_sm) < q) : (bsgsDiagBgvDecodeErrorGame hm b ζ hprim sLaw babyErrLaw giantErrLaw
      (vLaw.map fun v => v + ((q / t : ℕ) : ℤ) • 1) smudgLaw M diagPt u).succProbability = 1 := by
  by_cases hcop_tq : Nat.Coprime t q
  · refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
    dsimp only [bsgsDiagBgvDecodeErrorGame]
    rw [ite_eq_left hcop_tq]
    refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
      (toOuterMeasure_collectiveBsgsKeys_enc_le (δ_baby := 0) (δ_giant := 0) (δ_v := 0) (δ_sm := 0)
        t b s babyErrLaw giantErrLaw _ smudgLaw
        (fun v => ∀ idx, |(v - ((q / t : ℕ) : ℤ) • 1).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
        (fun ⟨h2, h3⟩ j => toOuterMeasure_bad_le_zero_of_supp
          (hbaby_supp hcop_tq ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt), h2, h3⟩ j))
        (fun ⟨h2, h3⟩ j => toOuterMeasure_bad_le_zero_of_supp
          (hgiant_supp hcop_tq ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt), h2, h3⟩ j))
        (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) vLaw _ (hv_supp hcop_tq))
        (toOuterMeasure_bad_le_zero_of_supp (hsm_supp hcop_tq))
        fun aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm' => by
          let mIn := (batchEquiv hm ζ hprim).symm u
          let vEff : Negacyclic ℤ (2 ^ m) :=
            centerLiftPoly mIn + (t : ℤ) • (v_in - ((q / t : ℕ) : ℤ) • 1) - ((q % t : ℕ) : ℤ) • 1
          obtain ⟨hph, hmod, hv_eff⟩ := BGV.phase_encrypt_add_shift (q := q) (∑ i, s i) a_in
            (v_in - ((q / t : ℕ) : ℤ) • 1) 1 hv' Negacyclic.abs_one_coeffs_le mIn
          have hmu := batchEquiv_bgv_shift_mu hm hprim u vEff hmod
          have hok : batchEquiv hm ζ hprim (bgvDecrypt t Finset.univ _ fun i =>
              bgvPartial t _ (s i) (e_sm i)) =
              fun row => (M row).mulVec (((u - fun _ _ => (q : ZMod t)) :
                Fin 2 → Fin (2 ^ m / 2) → ZMod t) row) :=
            funext fun row => funext fun col =>
              batchEquiv_threshold_bsgsDiag_bgvDecrypt hm ζ hprim (hn hcop_tq) b ℓ B_e B_d _ B_sm
                (hq hcop_tq) s aB bSh eB hBsh heB aG gSh eG hGsh heG M diagPt
                (hdiag_mod hcop_tq) (hdiag_bd hcop_tq) _ vEff (u - fun _ _ => (q : ZMod t)) e_sm
                (by simpa only [sub_add_cancel] using hph) hmu hv_eff hsm' (hdec hcop_tq) row col
          simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
          exact fun h => bsgs_bgv_shift_ne hcop_tq M u (hM hcop_tq) (hok.symm.trans h)
      ).trans (by simp)).trans (by simp)
  · exact succProbability_bsgsDiagBgvDecodeErrorGame_of_not_coprime hm b ζ hprim hcop_tq
      _ _ _ _ _ _ _ _

/-- Additive `n`-of-`n` threshold CKKS `SlotBatching.bsgsDiag` approximate decoding-error game. -/
@[expose] noncomputable def bsgsDiagCkksDecodeErrorGame {m q ℓ n n₁ n₂ : ℕ} [NeZero q] (b : ℕ)
    (Δ ε : ℝ)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (msg : Negacyclic ℤ (2 ^ m)) : Game :=
  let _ := Classical.propDecidable
  do
    let s ← sLaw
    let keys ← collectiveBsgsKeysLaw 1 b s babyErrLaw giantErrLaw
    let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
    let err_in ← errLaw
    let e_sm ← smudgLaw
    let ctOut := bsgsDiag b ℓ n₁ n₂ keys.babyKeys keys.giantKeys preDiag
      (CKKS.encrypt (∑ i, s i) a_in msg err_in)
    pure (decide (∃ r : Fin (2 ^ m / 2),
      ε < ‖ckksDecrypt (pow_ne_zero m two_ne_zero) Δ Finset.univ ctOut
          (fun i => partialScaled 1 ctOut (s i) (e_sm i)) r -
        M_target.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j / (Δ : ℂ)) r‖))

/-- Tail union bound for `bsgsDiagCkksDecodeErrorGame` (allows `m = 0` / `n₁ = 0 ∨ n₂ = 0`). -/
theorem succProbability_bsgsDiagCkksDecodeErrorGame_le {m q ℓ n n₁ n₂ b B_e B_v B_sm : ℕ}
    [NeZero q] (hn : n₂ * n₁ = 2 ^ m / 2) {Δ ε_diag B_msg ε : ℝ} (hΔ : 0 < n₁ → 0 < n₂ → 0 < Δ)
    (hq : n ≠ 0 → 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (msg : Negacyclic ℤ (2 ^ m))
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r - M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hbudget : ∀ r : Fin (2 ^ m / 2),
      (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg
        ((2 ^ m : ℝ) * (B_v : ℝ)) r + ((2 ^ m : ℕ) : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ ≤ ε)
    (hnowrap : ∀ j : Fin (2 ^ m / 2), (∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
        CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg
          ((2 ^ m : ℝ) * (B_v : ℝ)) j + (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    {δ_baby δ_giant δ_v δ_sm : ℝ≥0}
    (hbaby : 0 < n₂ ∧ 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_baby)
    (hgiant : 0 < n₁ ∧ 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j,
      (giantErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_giant)
    (hv : 0 < n₁ ∧ 0 < n₂ → errLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : 0 < n₁ ∧ 0 < n₂ ∧ n ≠ 0 →
      smudgLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (bsgsDiagCkksDecodeErrorGame b Δ ε sLaw babyErrLaw giantErrLaw errLaw smudgLaw preDiag
      M_target msg).succProbability ≤
      (if n₂ = 0 ∨ n₁ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby) +
        (if n₁ = 0 ∨ n₂ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant) +
        ((if n₁ = 0 ∨ n₂ = 0 then 0 else δ_v) + if n₁ = 0 ∨ n₂ = 0 ∨ n = 0 then 0 else δ_sm) := by
  by_cases hm0 : m = 0
  · subst hm0
    unfold bsgsDiagCkksDecodeErrorGame
    refine le_trans (Game.succProbability_bind_le_of_support sLaw _ fun _ _ =>
      Game.succProbability_bind_le_of_support _ _ fun _ _ =>
        Game.succProbability_bind_le_of_support _ _ fun _ _ =>
          Game.succProbability_bind_le_of_support _ _ fun _ _ =>
            Game.succProbability_bind_le_of_support _ _ fun _ _ => by
              have hno : ∀ (P : Fin (2 ^ 0 / 2) → Prop), ¬ ∃ j, P j := fun _ ⟨j, _⟩ => j.elim0
              dsimp only
              exact (congrArg Game.succProbability (congrArg (fun b : Bool => (pure b : Game))
                  (@decide_eq_false _ (Classical.propDecidable _) (hno _)))).trans_le
                (le_of_eq Game.succProbability_pure_false)) zero_le
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have ⟨hn₁, hn₂⟩ : 0 < n₁ ∧ 0 < n₂ := ⟨Nat.pos_of_mul_pos_left (hn ▸ halfDim_pos hm),
        Nat.pos_of_mul_pos_right (hn ▸ halfDim_pos hm)⟩
    have hsm_e := bsgs_sm_tail_guard smudgLaw fun hn0 => hsm ⟨hn₁, hn₂, hn0⟩
    unfold bsgsDiagCkksDecodeErrorGame
    refine (Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
      Game.succProbability_le_of_toOuterMeasure_true_le <|
        toOuterMeasure_collectiveBsgsKeys_enc_le 1 b s babyErrLaw giantErrLaw errLaw smudgLaw _ _
          {true} _
          (fun ⟨h2, h3⟩ j => hbaby ⟨hn₂, Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt),
            h2, h3⟩ j)
          (fun ⟨h2, h3⟩ j => hgiant ⟨hn₁, Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt),
            h2, h3⟩ j) (hv ⟨hn₁, hn₂⟩) hsm_e
          fun aB bSh eB aG gSh eG a_in err_in e_sm hBsh heB hGsh heG he' hsm' => by
            let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aB j) (bSh j))
              (fun j => collectiveAutKey (aG j) (gSh j)) preDiag
              (CKKS.encrypt (∑ i, s i) a_in msg err_in)
            have hnot : ¬ ∃ r : Fin (2 ^ m / 2), ε < ‖ckksDecrypt (pow_ne_zero m two_ne_zero) Δ
                Finset.univ ctOut (fun i => partialScaled 1 ctOut (s i) (e_sm i)) r -
                M_target.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j /
                  (Δ : ℂ)) r‖ := by
              rintro ⟨r, hr⟩
              have hBerr (j : Fin (2 ^ m / 2)) :
                  ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) err_in j‖ ≤
                    (2 ^ m : ℝ) * (B_v : ℝ) := by
                simpa only [Nat.cast_pow, Nat.cast_ofNat] using
                  CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) err_in
                    (fun idx => by exact_mod_cast he' idx) j
              have hle := threshold_bsgsDiag_ckksDecrypt_error_le hn (hΔ hn₁ hn₂) b ℓ B_e B_sm
                (fun hn0 hr' => hq hn0 hn₁ hn₂ hr') s aB bSh eB hBsh heB aG gSh eG hGsh heG
                preDiag M_target happrox (CKKS.encrypt (∑ i, s i) a_in msg err_in) msg err_in e_sm
                (CKKS.phase_encrypt _ _ _ _) hmsg hBerr hsm' hnowrap r
              linarith [hle.trans (hbudget r)]
            exact fun h => hnot
              (@of_decide_eq_true _ (Classical.propDecidable _) (Set.mem_singleton_iff.mp h))
          ).trans_eq (by simp [hn₁.ne', hn₂.ne'])

/-- Sub-Gaussian tail specialization of `succProbability_bsgsDiagCkksDecodeErrorGame_le`. -/
theorem succProbability_bsgsDiagCkksDecodeErrorGame_le_of_subgaussian
    {m q ℓ n n₁ n₂ b B_e B_v B_sm : ℕ} [NeZero q] {Ω_b Ω_g Ω_v Ω_sm : Type*}
    [Finite Ω_b] [Finite Ω_g] [Finite Ω_v] [Finite Ω_sm]
    [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [MeasurableSpace Ω_g] [MeasurableSingletonClass Ω_g]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hn : n₂ * n₁ = 2 ^ m / 2) {Δ ε_diag B_msg ε : ℝ} (hΔ : 0 < n₁ → 0 < n₂ → 0 < Δ)
    (hq : n ≠ 0 → 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_b : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_g : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_g) (val_g : Ω_g → ℤ) (σ_g : ℝ≥0)
    (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_b : 0 < n₂ ∧ 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b j p).toMeasure)
    (hsub_g : 0 < n₁ ∧ 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j p,
      HasSubgaussianMGF (fun x => (val_g x : ℝ)) (σ_g ^ 2) (μ_g j p).toMeasure)
    (hsub_v : 0 < n₁ ∧ 0 < n₂ → ∀ p,
      HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : 0 < n₁ ∧ 0 < n₂ ∧ n ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (msg : Negacyclic ℤ (2 ^ m))
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r - M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hbudget : ∀ r : Fin (2 ^ m / 2),
      (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg
        ((2 ^ m : ℝ) * (B_v : ℝ)) r + ((2 ^ m : ℕ) : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ ≤ ε)
    (hnowrap : ∀ j : Fin (2 ^ m / 2), (∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
        CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg
          ((2 ^ m : ℝ) * (B_v : ℝ)) j + (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2) :
    (bsgsDiagCkksDecodeErrorGame b Δ ε sLaw
      (fun j => (Probability.PMF.pi (μ_b j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_b (ω ((i, l), idx)))
      (fun j => (Probability.PMF.pi (μ_g j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_g (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      preDiag M_target msg).succProbability ≤
      (if n₂ = 0 ∨ n₁ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))) +
      (if n₁ = 0 ∨ n₂ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_g : ℝ) ^ 2))))) +
      ((if n₁ = 0 ∨ n₂ = 0 then 0 else Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2))))) +
       if n₁ = 0 ∨ n₂ = 0 ∨ n = 0 then 0 else Real.toNNReal (((n * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_bsgsDiagCkksDecodeErrorGame_le hn hΔ hq sLaw _ _ _ _ preDiag M_target msg
    happrox hmsg hbudget hnowrap
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_b j) val_b σ_b B_e (hsub_b h j))
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_g j) val_g σ_g B_e (hsub_g h j))
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v (hsub_v h))
    (fun h => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le μ_sm val_sm σ_sm B_sm (hsub_sm h))

/-- Exact `= 1` true-target failure for `bsgsDiagCkksDecodeErrorGame` under the additive input
error shift `(shift : ℤ) • 1`. -/
theorem succProbability_bsgsDiagCkksDecodeErrorGame_shift_eq_one
    {m q ℓ n n₁ n₂ b B_e B_v B_sm shift : ℕ} [NeZero q]
    (hn : n₂ * n₁ = 2 ^ m / 2) {Δ ε_diag B_msg ε : ℝ} (hΔ : 0 < Δ)
    (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (msg : Negacyclic ℤ (2 ^ m))
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r - M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hbaby_supp : 1 < n₁ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (babyErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hgiant_supp : 1 < n₂ ∧ n ≠ 0 ∧ ℓ ≠ 0 → ∀ j, ∀ e ∈ (giantErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ e ∈ errLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hnowrap : ∀ j : Fin (2 ^ m / 2),
      (∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * (B_msg + (shift : ℝ)) +
        CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag (B_msg + (shift : ℝ))
          ((2 ^ m : ℝ) * (B_v : ℝ)) j + (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hmis : ∃ r₀ : Fin (2 ^ m / 2),
      ε + (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag (B_msg + (shift : ℝ))
        ((2 ^ m : ℝ) * (B_v : ℝ)) r₀ + ((2 ^ m : ℕ) : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ <
        (shift : ℝ) / Δ * ‖M_target.mulVec (fun _ => (1 : ℂ)) r₀‖) :
    (bsgsDiagCkksDecodeErrorGame b Δ ε sLaw babyErrLaw giantErrLaw
      (errLaw.map fun e => e + (shift : ℤ) • 1) smudgLaw preDiag M_target msg).succProbability =
      1 := by
  classical
  obtain ⟨r₀, hmis₀⟩ := hmis
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold bsgsDiagCkksDecodeErrorGame
  refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
    (toOuterMeasure_collectiveBsgsKeys_enc_le (δ_baby := 0) (δ_giant := 0) (δ_v := 0) (δ_sm := 0)
      1 b s babyErrLaw giantErrLaw _ smudgLaw
      (fun e => ∀ idx, |(e - (shift : ℤ) • 1).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
      (fun ⟨h2, h3⟩ j => toOuterMeasure_bad_le_zero_of_supp
        (hbaby_supp ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt), h2, h3⟩ j))
      (fun ⟨h2, h3⟩ j => toOuterMeasure_bad_le_zero_of_supp
        (hgiant_supp ⟨Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt), h2, h3⟩ j))
      (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) errLaw _ hv_supp)
      (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
      fun aB bSh eB aG gSh eG a_in e_in e_sm hBsh heB hGsh heG he' hsm' => by
        let e0 := e_in - (shift : ℤ) • 1
        have hph : (CKKS.encrypt (∑ i, s i) a_in msg e_in).phase (∑ i, s i) =
            castPoly ((msg + (shift : ℤ) • 1) + e0) := by
          rw [CKKS.phase_encrypt]
          exact congrArg castPoly (by
            dsimp only [e0]
            abel)
        have hBerr (j : Fin (2 ^ m / 2)) :
            ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e0 j‖ ≤ (2 ^ m : ℝ) * (B_v : ℝ) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using
            CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) e0
              (fun idx => by exact_mod_cast he' idx) j
        have hbd := threshold_bsgsDiag_ckksDecrypt_error_le hn hΔ b ℓ B_e B_sm hq s aB bSh eB
          hBsh heB aG gSh eG hGsh heG preDiag M_target happrox _ (msg + (shift : ℤ) • 1) e0 e_sm
          hph (bsgs_ckks_msg_shift_bd msg hmsg) hBerr hsm' hnowrap r₀
        have hgt := CKKS.norm_sub_triangle_of_lt hbd (by
          rwa [bsgs_ckks_mulVec_shift hΔ M_target msg r₀])
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
        exact ⟨r₀, hgt⟩).trans (by simp)).trans (by simp)

/-! ### 3. Concrete Non-Vacuity, Boundary, and Non-Coprime Rejection Witnesses -/

private theorem witHprim1 : IsPrimitiveRoot (4 : ZMod 17) (2 * 2 ^ 1) :=
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem abs_witCoin_le_one (x : Bool) : |witCoin x| ≤ (1 : ℤ) := by
  cases x <;> decide

private noncomputable def witCoinMat (n ℓ d : ℕ) : PMF (Fin n → Fin ℓ → Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : (Fin n × Fin ℓ) × Fin d => PMF.uniformOfFintype Bool).map
    fun ω i j => Negacyclic.ofCoeffs fun idx => witCoin (ω ((i, j), idx))

private noncomputable def witCoinPoly (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin d => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun idx => witCoin (ω idx)

private noncomputable def witCoinFam (n d : ℕ) : PMF (Fin n → Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin n × Fin d => PMF.uniformOfFintype Bool).map
    fun ω i => Negacyclic.ofCoeffs fun idx => witCoin (ω (i, idx))

private theorem witCoinSub : HasSubgaussianMGF (fun x => (witCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure := Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem witCoinPolySupp {d : ℕ} :
    ∀ p ∈ (witCoinPoly d).support, ∀ idx, |p.coeffs idx| ≤ ((1 : ℕ) : ℤ) := fun _ hp idx => by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω idx)

private theorem witCoinFamSupp {n d : ℕ} :
    ∀ e ∈ (witCoinFam n d).support, ∀ i idx, |(e i).coeffs idx| ≤ ((1 : ℕ) : ℤ) :=
  fun _ he i idx => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω (i, idx))

private theorem witCoinMatSupp {n ℓ d : ℕ} :
    ∀ e ∈ (witCoinMat n ℓ d).support, ∀ i j idx, |(e i j).coeffs idx| ≤ ((1 : ℕ) : ℤ) :=
  fun _ he i j idx => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω ((i, j), idx))

private def witDiag : Fin 2 → Fin 2 → Negacyclic ℤ 8 :=
  fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

private def witMat : Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 17) := fun _ r c =>
    let e := (finProdFinEquiv (m := 2) (n := 2)).symm (c - r)
    if (e.1 = 0 ∧ e.2 = 1) ∨ (e.1 = 1 ∧ e.2 = 0) then 1 else 0

private def witCKKSMat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r c =>
    let e := (finProdFinEquiv (m := 2) (n := 2)).symm (c - r)
    if (e.1 = 0 ∧ e.2 = 1) ∨ (e.1 = 1 ∧ e.2 = 0) then 1 else 0

private theorem witDiagBd (i j : Fin 2) (idx : Fin 8) : |(witDiag i j).coeffs idx| ≤ (1 : ℤ) := by
  fin_cases i <;> fin_cases j <;> simp [witDiag, Negacyclic.coeffs_one] <;> split_ifs <;> norm_num

private theorem witDiagMod (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)) (i j : Fin 2) :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    castPoly (q := 17) (witDiag i j) = diagPoly (m := 3) (by decide) 3 hprim 2 i.val j.val
      witMat := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine (batchEquiv (m := 3) (by decide) 3 hprim).injective ?_
  ext row col
  simp only [diagPoly, RingEquiv.apply_symm_apply, witMat]
  have hsub : rotCol j.val col - rotCol (2 ^ 3 / 2 - (i.val * 2) % (2 ^ 3 / 2)) col =
      finProdFinEquiv (m := 2) (n := 2) (i, j) := by
    fin_cases i <;> fin_cases j <;> fin_cases col <;>
      apply Fin.ext <;> simp only [Fin.val_sub, rotCol_val, finProdFinEquiv, Equiv.coe_fn_mk] <;>
      decide
  rw [hsub, Equiv.symm_apply_apply]
  fin_cases i <;> fin_cases j <;> simp [witDiag]

private theorem witCKKSApprox (i j : Fin 2) (r : Fin 4) :
    ‖CKKS.embedInt (pow_ne_zero 3 two_ne_zero) (witDiag i j) r -
      witCKKSMat (r - ⟨i.val * 2, Nat.mul_lt_mul_of_pos_right i.isLt two_pos⟩)
        (r + ⟨j.val, lt_of_lt_of_le j.isLt (by decide)⟩)‖ ≤ 0 := by
  have hsub : (r + ⟨j.val, lt_of_lt_of_le j.isLt (by decide)⟩) -
      (r - ⟨i.val * 2, Nat.mul_lt_mul_of_pos_right i.isLt two_pos⟩) =
      finProdFinEquiv (m := 2) (n := 2) (i, j) := by
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      apply Fin.ext <;> simp only [Fin.val_sub, Fin.val_add, finProdFinEquiv, Equiv.coe_fn_mk]
  rw [witCKKSMat, Matrix.of_apply, hsub, Equiv.symm_apply_apply]
  fin_cases i <;> fin_cases j <;> simp [witDiag]

private theorem witCKKSRowLe (r : Fin 4) : (∑ c : Fin 4, ‖witCKKSMat r c‖) ≤ 2 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, if j.val = 0 then (0 : ℝ)
      else ‖witCKKSMat r (r + finCongr rfl (finProdFinEquiv (i, j)))‖) ≤ 1 := by
  have h1 : ∀ c : Fin 4, ‖witCKKSMat r c‖ =
      if (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (0, 1) ∨
         (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (1, 0) then 1 else 0 := fun c => by
    simp only [witCKKSMat, Matrix.of_apply, Prod.ext_iff]
    split_ifs <;> norm_num
  constructor
  · simp_rw [h1]
    exact le_of_eq (by exact_mod_cast (show (∑ c : Fin 4,
        if (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (0, 1) ∨
           (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (1, 0) then (1 : ℕ) else 0) = 2 by
        fin_cases r <;> decide))
  · simp_rw [h1, finCongr_refl, Equiv.refl_apply, add_sub_cancel_left, Equiv.symm_apply_apply]
    norm_num [Fin.sum_univ_two]

private theorem witCKKSErrLe (ℓ n B_e : ℕ) (B_msg B_err : ℝ) (hB : 0 ≤ B_err) (r : Fin 4) :
    CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * B_e)
      witCKKSMat 0 B_msg B_err r ≤ 2 * B_err + 2 * (8 * (ℓ : ℝ) * 8 * ((n * B_e : ℕ) : ℝ)) := by
  obtain ⟨hrow, hbaby⟩ := witCKKSRowLe r
  simp only [CKKS.bsgsDiagApproxErrBound, zero_mul, mul_zero, add_zero, zero_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
  norm_num
  have h1 : (∑ c : Fin 4, ‖witCKKSMat r c‖) * B_err ≤ 2 * B_err :=
    mul_le_mul_of_nonneg_right hrow hB
  have h2 := mul_le_mul_of_nonneg_right (add_le_add hbaby (le_refl (1 : ℝ)))
    (show (0 : ℝ) ≤ 8 * (ℓ : ℝ) * 8 * ((n * B_e : ℕ) : ℝ) by positivity)
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, zero_add,
    finCongr_refl, Equiv.refl_apply, Nat.cast_mul] at h2 ⊢
  rw [show (1 + 1 : ℝ) = 2 by norm_num] at h2
  exact add_le_add h1 h2

private theorem witCKKSMsgBd (j : Fin 4) :
    ‖CKKS.embedInt (pow_ne_zero 3 two_ne_zero) ((2 ^ 19 : ℕ) • (1 : Negacyclic ℤ 8)) j‖ ≤
      (2 ^ 19 : ℝ) := by
  rw [nsmul_eq_mul, mul_one, map_natCast, Pi.natCast_apply, Complex.norm_natCast]
  norm_num

private theorem witCKKSMulVecOne (r : Fin 4) : ‖witCKKSMat.mulVec (fun _ => (1 : ℂ)) r‖ = 2 := by
  have heq : witCKKSMat.mulVec (fun _ => (1 : ℂ)) r = 2 := by
    have hnat : ∀ r : Fin 4, (∑ c : Fin 4,
        if (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (0, 1) ∨
           (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (1, 0) then (1 : ℕ) else 0) = 2 := by
      intro r'
      fin_cases r' <;> decide
    have h := congrArg (Nat.cast (R := ℂ)) (hnat r)
    simpa only [Matrix.mulVec, dotProduct, mul_one, witCKKSMat, Matrix.of_apply, Prod.ext_iff,
      Nat.cast_sum, apply_ite (Nat.cast (R := ℂ)), Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat] using h
  rw [heq]
  norm_num

private theorem witCkksBudget {ℓ n B_e B_v card : ℕ} {B_msg : ℝ}
    (h : 2 * (8 * (B_v : ℝ)) + 128 * (ℓ : ℝ) * ((n * B_e : ℕ) : ℝ) +
      8 * ((card * B_v : ℕ) : ℝ) ≤ 2 ^ 18) (r : Fin 4) :
    (CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * B_e) witCKKSMat 0
      B_msg ((2 ^ 3 : ℝ) * (B_v : ℝ)) r + ((2 ^ 3 : ℕ) : ℝ) * ((card : ℝ) * (B_v : ℝ))) /
      (2 ^ 18 : ℝ) ≤ 1 := by
  have he := witCKKSErrLe ℓ n B_e B_msg ((2 ^ 3 : ℝ) * (B_v : ℝ)) (by positivity) r
  refine (div_le_iff₀ (by norm_num)).mpr ?_
  rw [Nat.cast_mul] at h
  norm_num at he h ⊢
  linarith

private theorem witCkksNowrap {ℓ n B_e B_v card : ℕ} {B_msg fac q : ℝ} (hfac : 0 ≤ fac)
    (hB : 0 ≤ B_msg)
    (h : fac * (2 * B_msg + 2 * (8 * (B_v : ℝ)) + 128 * (ℓ : ℝ) * ((n * B_e : ℕ) : ℝ) +
      ((card * B_v : ℕ) : ℝ)) < q / 2) (j : Fin (2 ^ 3 / 2)) :
    fac * ((∑ c : Fin (2 ^ 3 / 2), ‖witCKKSMat j c‖) * B_msg +
      CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * B_e) witCKKSMat 0
        B_msg ((2 ^ 3 : ℝ) * (B_v : ℝ)) j) + fac * ((card : ℝ) * (B_v : ℝ)) < q / 2 := by
  have h1 : (∑ c : Fin (2 ^ 3 / 2), ‖witCKKSMat j c‖) * B_msg ≤ 2 * B_msg :=
    mul_le_mul_of_nonneg_right (witCKKSRowLe j).1 hB
  have he := witCKKSErrLe ℓ n B_e B_msg ((2 ^ 3 : ℝ) * (B_v : ℝ)) (by positivity) j
  have hsum : (∑ c : Fin (2 ^ 3 / 2), ‖witCKKSMat j c‖) * B_msg +
      CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * B_e) witCKKSMat 0
        B_msg ((2 ^ 3 : ℝ) * (B_v : ℝ)) j + (card : ℝ) * (B_v : ℝ) ≤
      2 * B_msg + 2 * (8 * (B_v : ℝ)) + 128 * (ℓ : ℝ) * ((n * B_e : ℕ) : ℝ) +
        ((card * B_v : ℕ) : ℝ) := by
    simp only [Nat.cast_mul] at he ⊢
    ring_nf at he ⊢
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hfac
  simp only [Nat.cast_mul] at h hmul
  rw [mul_add] at hmul
  exact hmul.trans_lt h

private theorem witCkksShift {ℓ n B_e B_v card : ℕ} {B_msg : ℝ}
    (h : 1 + (2 * (8 * (B_v : ℝ)) + 128 * (ℓ : ℝ) * ((n * B_e : ℕ) : ℝ) +
      8 * ((card * B_v : ℕ) : ℝ)) / (2 ^ 18 : ℝ) < ((2 ^ 20 : ℕ) : ℝ) / (2 ^ 18 : ℝ) * 2) :
    ∃ r₀ : Fin 4, 1 + (CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * B_e)
      witCKKSMat 0 B_msg ((2 ^ 3 : ℝ) * (B_v : ℝ)) r₀ +
        ((2 ^ 3 : ℕ) : ℝ) * ((card : ℝ) * (B_v : ℝ))) / (2 ^ 18 : ℝ) <
      ((2 ^ 20 : ℕ) : ℝ) / (2 ^ 18 : ℝ) * ‖witCKKSMat.mulVec (fun _ => (1 : ℂ)) r₀‖ := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  have he := witCKKSErrLe ℓ n B_e B_msg ((2 ^ 3 : ℝ) * (B_v : ℝ)) (by positivity) ⟨0, by decide⟩
  rw [witCKKSMulVecOne]
  have hnum : CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * B_e) witCKKSMat
      0 B_msg ((2 ^ 3 : ℝ) * (B_v : ℝ)) ⟨0, by decide⟩ +
        ((2 ^ 3 : ℕ) : ℝ) * ((card : ℝ) * (B_v : ℝ)) ≤
      2 * (8 * (B_v : ℝ)) + 128 * (ℓ : ℝ) * ((n * B_e : ℕ) : ℝ) +
        8 * ((card * B_v : ℕ) : ℝ) := by
    simp only [Nat.cast_mul] at he ⊢
    ring_nf at he ⊢
    linarith
  have hd := div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 2 ^ 18)
  linarith

private theorem witMatMulVecOne : ∃ row col, (witMat row).mulVec (fun _ => (1 : ZMod 17)) col ≠ 0 :=
  ⟨0, 0, by decide⟩

-- W1a: Additive `n = 2, m = 3, d = 8, n₁ = n₂ = 2, t = 17, ζ = 3, q = 2 ^ 28, b = 1, ℓ = 28`
-- (`< 1`, `σ = 1, B = 5`, fair `±1` coins; active baby and giant rotations, nonzero targets).
private example : ∃ (ht : Fact (Nat.Prime 17)) (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)),
    let _ := ht
    let sL := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod (2 ^ 28)) 8)
    let u : Fin 2 → Fin 4 → ZMod 17 := fun _ _ => 1
    let msg : Negacyclic ℤ 8 := (2 ^ 19 : ℕ) • 1
    (bsgsDiagBfvDecodeErrorGame (m := 3) (t := 17) (q := 2 ^ 28) (ℓ := 28) (n := 2) (n₁ := 2)
      (n₂ := 2) (by decide) 1 3 hprim sL (fun _ => witCoinMat 2 28 8)
      (fun _ => witCoinMat 2 28 8) (witCoinPoly 8) (witCoinFam 2 8) witMat witDiag u
      ).succProbability < 1 ∧
    (bsgsDiagBgvDecodeErrorGame (m := 3) (t := 17) (q := 2 ^ 28) (ℓ := 28) (n := 2) (n₁ := 2)
      (n₂ := 2) (by decide) 1 3 hprim sL (fun _ => witCoinMat 2 28 8)
      (fun _ => witCoinMat 2 28 8) (witCoinPoly 8) (witCoinFam 2 8) witMat witDiag u
      ).succProbability < 1 ∧
    (bsgsDiagCkksDecodeErrorGame (m := 3) (q := 2 ^ 28) (ℓ := 28) (n := 2) (n₁ := 2) (n₂ := 2)
      1 (2 ^ 18) 1 sL (fun _ => witCoinMat 2 28 8) (fun _ => witCoinMat 2 28 8) (witCoinPoly 8)
      (witCoinFam 2 8) witDiag witCKKSMat msg).succProbability < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) := by
    refine negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) ?_
    rw [show (3 : ZMod 17) ^ 2 ^ 3 = ((3 ^ 8 : ℕ) : ZMod 17) by norm_num]
    rw [show (-1 : ZMod 17) = ((16 : ℕ) : ZMod 17) from
      neg_eq_iff_add_eq_zero.mpr (by exact_mod_cast ZMod.natCast_self 17)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by decide)
  refine ⟨inferInstance, hprim, ?_⟩
  intro _ sL u msg
  let c := PMF.uniformOfFintype Bool
  have hs : HasSubgaussianMGF (fun x => (witCoin x : ℝ)) ((1 : ℝ≥0) ^ 2) c.toMeasure := witCoinSub
  have hB0 := succProbability_bsgsDiagBfvDecodeErrorGame_le_of_subgaussian (m := 3) (t := 17)
    (q := 2 ^ 28) (ℓ := 28) (n := 2) (n₁ := 2) (n₂ := 2) (b := 1) (B_e := 5) (B_d := 1)
    (B_v := 5) (B_sm := 5) (by decide) 3 hprim rfl (fun _ _ => by norm_num) sL
    (fun _ _ => c) witCoin 1 (fun _ _ => c) witCoin 1 (fun _ => c) witCoin 1 (fun _ => c) witCoin 1
    (fun _ _ _ => hs) (fun _ _ _ => hs) (fun _ => hs) (fun _ _ => hs)
    witMat witDiag (witDiagMod hprim) witDiagBd u (by norm_num [bsgsKsFactor])
  have hG0 := succProbability_bsgsDiagBgvDecodeErrorGame_le_of_subgaussian (m := 3) (t := 17)
    (q := 2 ^ 28) (ℓ := 28) (n := 2) (n₁ := 2) (n₂ := 2) (b := 1) (B_e := 5) (B_d := 1)
    (B_v := 5) (B_sm := 5) (by decide) 3 hprim rfl (by decide) (fun _ _ => by norm_num) sL
    (fun _ _ => c) witCoin 1 (fun _ _ => c) witCoin 1 (fun _ => c) witCoin 1 (fun _ => c) witCoin 1
    (fun _ _ _ => hs) (fun _ _ _ => hs) (fun _ => hs) (fun _ _ => hs)
    witMat witDiag (witDiagMod hprim) witDiagBd u (by norm_num [bsgsKsFactor])
  have hC0 := succProbability_bsgsDiagCkksDecodeErrorGame_le_of_subgaussian (m := 3) (q := 2 ^ 28)
    (ℓ := 28) (n := 2) (n₁ := 2) (n₂ := 2) (b := 1) (B_e := 5) (B_v := 5) (B_sm := 5) rfl
    (Δ := 2 ^ 18) (ε_diag := 0) (B_msg := 2 ^ 19) (ε := 1) (fun _ _ => by norm_num)
    (fun _ _ _ _ => by norm_num) sL (fun _ _ => c) witCoin 1 (fun _ _ => c) witCoin 1
    (fun _ => c) witCoin 1 (fun _ => c) witCoin 1 (fun _ _ _ => hs) (fun _ _ _ => hs)
    (fun _ _ => hs) (fun _ _ => hs) witDiag witCKKSMat msg witCKKSApprox witCKKSMsgBd
    (witCkksBudget (ℓ := 28) (n := 2) (B_e := 5) (B_v := 5) (card := 2) (by norm_num))
    (fun j => by
      simpa only [one_mul] using
        witCkksNowrap (ℓ := 28) (n := 2) (B_e := 5) (B_v := 5) (card := 2) (B_msg := 2 ^ 19)
          (fac := 1) (q := ((2 ^ 28 : ℕ) : ℝ)) (by norm_num) (by norm_num) (by norm_num) j)
  have hS {x : ℝ≥0} (hx : x ≤ Real.toNNReal (448 * (2 * Real.exp (-(6 : ℝ) ^ 2 / 2))) +
      Real.toNNReal (448 * (2 * Real.exp (-(6 : ℝ) ^ 2 / 2))) +
      (Real.toNNReal (8 * (2 * Real.exp (-(6 : ℝ) ^ 2 / 2))) +
       Real.toNNReal (16 * (2 * Real.exp (-(6 : ℝ) ^ 2 / 2))))) : x < 1 := by
    have he : Real.exp (-(6 : ℝ) ^ 2 / 2) ≤ 1 / 262144 :=
      (Real.exp_le_half_pow 18 (by norm_num)).trans (by norm_num)
    have h2e : 0 ≤ 2 * Real.exp (-(6 : ℝ) ^ 2 / 2) := by positivity
    refine lt_of_le_of_lt hx ?_
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hr (k : ℝ) (hk : 0 ≤ k) :
        (Real.toNNReal (k * (2 * Real.exp (-(6 : ℝ) ^ 2 / 2))) : ℝ) =
          k * (2 * Real.exp (-(6 : ℝ) ^ 2 / 2)) := Real.coe_toNNReal _ (mul_nonneg hk h2e)
    rw [hr 448 (by norm_num), hr 8 (by norm_num), hr 16 (by norm_num)]
    linarith
  exact ⟨hS (hB0.trans_eq (by norm_num)), hS (hG0.trans_eq (by norm_num)),
    hS (hC0.trans_eq (by norm_num))⟩

-- W1b: Additive `n = 2` true-target input-noise-shift `= 1` witnesses across BFV, BGV, and CKKS.
private example : ∃ (ht : Fact (Nat.Prime 17)) (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)),
    let _ := ht
    let sL := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod (2 ^ 28)) 8)
    let u : Fin 2 → Fin 4 → ZMod 17 := fun _ _ => 1
    let msg : Negacyclic ℤ 8 := (2 ^ 19 : ℕ) • 1
    let shiftB : Negacyclic ℤ 8 := (BFV.delta (2 ^ 28) 17 : ℤ) • BFV.plainLift
        ((batchEquiv (m := 3) (by decide) 3 hprim).symm u)
    (bsgsDiagBfvDecodeErrorGame (m := 3) (t := 17) (q := 2 ^ 28) (ℓ := 28) (n := 2) (n₁ := 2)
      (n₂ := 2) (by decide) 1 3 hprim sL (fun _ => witCoinMat 2 28 8)
      (fun _ => witCoinMat 2 28 8) ((witCoinPoly 8).map fun v => v + shiftB) (witCoinFam 2 8)
      witMat witDiag u).succProbability = 1 ∧
    (bsgsDiagBgvDecodeErrorGame (m := 3) (t := 17) (q := 2 ^ 28) (ℓ := 28) (n := 2) (n₁ := 2)
      (n₂ := 2) (by decide) 1 3 hprim sL (fun _ => witCoinMat 2 28 8)
      (fun _ => witCoinMat 2 28 8) ((witCoinPoly 8).map fun v => v + ((2 ^ 28 / 17 : ℕ) : ℤ) • 1)
      (witCoinFam 2 8) witMat witDiag u).succProbability = 1 ∧
    (bsgsDiagCkksDecodeErrorGame (m := 3) (q := 2 ^ 28) (ℓ := 28) (n := 2) (n₁ := 2) (n₂ := 2)
      1 (2 ^ 18) 1 sL (fun _ => witCoinMat 2 28 8) (fun _ => witCoinMat 2 28 8)
      ((witCoinPoly 8).map fun e => e + ((2 ^ 20 : ℕ) : ℤ) • 1) (witCoinFam 2 8)
      witDiag witCKKSMat msg).succProbability = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) := by
    refine negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) ?_
    rw [show (3 : ZMod 17) ^ 2 ^ 3 = ((3 ^ 8 : ℕ) : ZMod 17) by norm_num]
    rw [show (-1 : ZMod 17) = ((16 : ℕ) : ZMod 17) from
      neg_eq_iff_add_eq_zero.mpr (by exact_mod_cast ZMod.natCast_self 17)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by decide)
  refine ⟨inferInstance, hprim, ?_⟩
  intro _ sL u msg shiftB
  refine ⟨succProbability_bsgsDiagBfvDecodeErrorGame_shift_eq_one (m := 3) (t := 17) (q := 2 ^ 28)
      (ℓ := 28) (n := 2) (n₁ := 2) (n₂ := 2) (b := 1) (B_e := 1) (B_d := 1) (B_v := 1) (B_sm := 1)
      (by decide) 3 hprim rfl (fun _ _ => by norm_num) sL _ _ _ _ witMat witDiag
      (witDiagMod hprim) witDiagBd u u
      (let ⟨r, c, hrc⟩ := witMatMulVecOne
       fun h => hrc (congrFun (congrFun h r) c)) (fun _ _ => witCoinMatSupp)
      (fun _ _ => witCoinMatSupp) witCoinPolySupp witCoinFamSupp (by norm_num [bsgsKsFactor]),
    succProbability_bsgsDiagBgvDecodeErrorGame_shift_eq_one (m := 3) (t := 17) (q := 2 ^ 28)
      (ℓ := 28) (n := 2) (n₁ := 2) (n₂ := 2) (b := 1) (B_e := 1) (B_d := 1) (B_v := 1) (B_sm := 1)
      (by decide) 3 hprim (fun _ => rfl) (fun _ _ _ => by norm_num) sL _ _ _ _ witMat witDiag
      (fun _ => witDiagMod hprim) (fun _ => witDiagBd) u (fun _ => witMatMulVecOne)
      (fun _ _ _ => witCoinMatSupp) (fun _ _ _ => witCoinMatSupp) (fun _ => witCoinPolySupp)
      (fun _ => witCoinFamSupp) (fun _ => by norm_num [bsgsKsFactor]),
    succProbability_bsgsDiagCkksDecodeErrorGame_shift_eq_one (m := 3) (q := 2 ^ 28) (ℓ := 28)
      (n := 2) (n₁ := 2) (n₂ := 2) (b := 1) (B_e := 1) (B_v := 1) (B_sm := 1)
      (shift := 2 ^ 20) rfl (Δ := 2 ^ 18) (ε_diag := 0) (B_msg := 2 ^ 19) (ε := 1) (by norm_num)
      (fun _ _ => by norm_num) sL _ _ _ _ witDiag witCKKSMat msg witCKKSApprox witCKKSMsgBd
      (fun _ _ => witCoinMatSupp) (fun _ _ => witCoinMatSupp) witCoinPolySupp witCoinFamSupp
      (fun j => by
        simpa only [one_mul] using
          witCkksNowrap (ℓ := 28) (n := 2) (B_e := 1) (B_v := 1) (card := 2)
            (B_msg := 2 ^ 19 + ((2 ^ 20 : ℕ) : ℝ)) (fac := 1) (q := ((2 ^ 28 : ℕ) : ℝ))
            (by norm_num) (by norm_num) (by norm_num) j)
      (witCkksShift (ℓ := 28) (n := 2) (B_e := 1) (B_v := 1) (card := 2) (by norm_num))⟩

-- W2: Boundary and non-coprime rejection witnesses — `n = 0`, rotation-free `n₁ = n₂ = 1`
-- (`ℓ = b = 0`), empty `n₁ = 0` CKKS (`m = 0`), and non-coprime BGV rejection `= 1` (`t = q = 17`),
-- passing live `δ_* = 1` for every guarded-off tail.
private example : ∃ (ht : Fact (Nat.Prime 17)) (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)),
    let _ := ht
    let z8 := PMF.pure (0 : Negacyclic ℤ 8)
    let z2 := PMF.pure (0 : Negacyclic ℤ 2)
    (bsgsDiagBfvDecodeErrorGame (m := 3) (t := 17) (q := 2 ^ 28) (ℓ := 28) (n := 0) (n₁ := 2)
      (n₂ := 2) (by decide) 1 3 hprim (PMF.pure 0) (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) z8 (PMF.pure 0) witMat witDiag 0).succProbability = 0 ∧
    (bsgsDiagBfvDecodeErrorGame (m := 1) (t := 17) (q := 2048) (ℓ := 0) (n := 2) (n₁ := 1)
      (n₂ := 1) (by decide) 0 4 witHprim1 (PMF.pure 0) (fun j => j.elim0) (fun i => i.elim0)
      z2 (PMF.pure 0) (fun _ => 0) (fun _ _ => 0) 0).succProbability = 0 ∧
    (bsgsDiagCkksDecodeErrorGame (m := 0) (q := 1) (ℓ := 0) (n := 2) (n₁ := 0) (n₂ := 2)
      0 1 0 (PMF.pure 0) (fun j => j.elim0) (fun _ => PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (fun _ j => j.elim0) 0 0).succProbability = 0 ∧
    (bsgsDiagBgvDecodeErrorGame (m := 3) (t := 17) (q := 17) (ℓ := 1) (n := 2) (n₁ := 2)
      (n₂ := 2) (by decide) 1 3 hprim (PMF.pure 0) (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) z8 (PMF.pure 0) witMat witDiag 0).succProbability = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) := by
    refine negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) ?_
    rw [show (3 : ZMod 17) ^ 2 ^ 3 = ((3 ^ 8 : ℕ) : ZMod 17) by norm_num]
    rw [show (-1 : ZMod 17) = ((16 : ℕ) : ZMod 17) from
      neg_eq_iff_add_eq_zero.mpr (by exact_mod_cast ZMod.natCast_self 17)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by decide)
  refine ⟨inferInstance, hprim, ?_⟩
  intro _ z8 z2
  refine ⟨nonpos_iff_eq_zero.mp ?_, nonpos_iff_eq_zero.mp ?_, nonpos_iff_eq_zero.mp ?_,
    succProbability_bsgsDiagBgvDecodeErrorGame_of_not_coprime (by decide) 1 3 hprim
      (by decide) _ _ _ _ _ _ _ _⟩
  · simpa using succProbability_bsgsDiagBfvDecodeErrorGame_le (B_e := 0) (B_d := 1) (B_v := 0)
      (B_sm := 0) (δ_baby := 1) (δ_giant := 1) (δ_v := 0) (δ_sm := 1) (by decide) 3 hprim rfl
      (fun h => (h rfl).elim) _ _ _ _ _ witMat witDiag (witDiagMod hprim) witDiagBd 0
      (by norm_num [bsgsKsFactor]) (fun ⟨_, h, _⟩ => (h rfl).elim) (fun ⟨_, h, _⟩ => (h rfl).elim)
      (toOuterMeasure_bad_le_zero_of_supp fun x hx idx => by simp_all [z8]) (fun h => (h rfl).elim)
  · simpa using succProbability_bsgsDiagBfvDecodeErrorGame_le (m := 1) (n := 2) (n₁ := 1) (n₂ := 1)
      (ℓ := 0) (B_e := 0) (B_d := 0) (B_v := 0) (B_sm := 0) (δ_baby := 1) (δ_giant := 1) (δ_v := 0)
      (δ_sm := 0) (by decide) 4 witHprim1 rfl
      (fun _ h => by omega) _ _ _ _ _ (fun _ => 0) (fun _ _ => 0)
      (fun _ _ => by
        simp only [diagPoly, castPoly, map_zero]
        change (0 : Negacyclic (ZMod 17) 2) = (batchEquiv (by decide) 4 witHprim1).symm 0
        exact (map_zero _).symm) (fun _ _ _ => by simp) 0
      (by norm_num [bsgsKsFactor]) (fun ⟨h, _⟩ => by omega) (fun ⟨h, _⟩ => by omega)
      (toOuterMeasure_bad_le_zero_of_supp fun x hx idx => by simp_all [z2])
      (fun _ => toOuterMeasure_bad_le_zero_of_supp fun x hx i idx => by simp_all)
  · simpa using succProbability_bsgsDiagCkksDecodeErrorGame_le (B_e := 0) (B_v := 0) (B_sm := 0)
      (δ_baby := 1) (δ_giant := 1) (δ_v := 1) (δ_sm := 1) (ε_diag := 0) (B_msg := 0) (ε := 0) rfl
      (fun h _ => by omega) (fun _ h => by omega) _ _ _ _ _ (fun _ j => j.elim0) 0 0
      (fun _ j => j.elim0) (fun r => r.elim0) (fun r => r.elim0) (fun r => r.elim0)
      (fun ⟨h, _⟩ => by omega) (fun ⟨h, _⟩ => by omega) (fun ⟨h, _⟩ => by omega)
      (fun ⟨h, _⟩ => by omega)

end Cslib.Crypto.RLWE.ThresholdFHE
