/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Probability.PMF.EventBind

/-!
# Collective-RKG Key Law and Outer-Measure Tail-Peeling Bridges

Packages the seven randomness and error `PMF` laws of 1-round collective public-key generation
(`ThresholdFHE.collectivePK`) and 2-round collective relinearization-key generation
(`ThresholdFHE.rkgRound1Share` and `ThresholdFHE.rkgRound2Share`), defines the resulting key
distribution `collectiveRkgKeyLaw`, and proves reusable outer-measure tail-peeling bridges shared
by collective-RKG BGV and BFV noise analyses (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018]):

1. **Bundled laws and key sampler (`CollectiveRkgNoiseLaws`, `collectiveRkgKeyLaw`)**: packages
   `ePkLaw`, `uLaw`, `e₀Law`, `e₁Law`, `rLaw`, `e₂Law`, and `e₃Law` and samples the collective
   relinearization key at noise scale `η` (`η = t` for BGV, `η = 1` for BFV).
2. **Tail-peeling bridges (`toOuterMeasure_collectiveRkgKeyLaw_bind_le`,
   `toOuterMeasure_rkgCond_bind_le`)**: peels `sLaw` and all seven collective-RKG error laws under
   arbitrary `Prop` guard `needRlk`, handling `n = 0 ∨ ℓ = 0 ∨ d = 0` (zero key tails) and `B_s = 0`
   (dropping `δ_u, δ_e₀, δ_e₁, δ_e₂`), and delivering an `IsKSK` witness bounded by
   `rkgNoiseBound`.

## Scope

* Provides probabilistic tail-peeling infrastructure only (no computational RLWE security, active
  corruption, or asymptotic runtime claim).
* `ThresholdFHE.isKSK_rkg` requires per-share integer bounds `|(s i).coeffs idx| ≤ B_s` when RKG
  is active, so callers using `toOuterMeasure_rkgCond_bind_le` do not model uniform `ZMod q`
  additive secret shares.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.CollectiveRkgNoiseLaws`: named bundle of the seven collective
  public-key and 2-round RKG randomness/error `PMF` laws.
* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveRkgKeyLaw`: `PMF` sampling a collective relinearization
  key from 1-round `collectivePK` and 2-round `rkgRound1Share` / `rkgRound2Share`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveRkgKeyLaw_zero`:
  simplification of `collectiveRkgKeyLaw` when `n = 0`.
* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_collectiveRkgKeyLaw_bind_le`:
  reusable outer-measure tail-peel bridge for `collectiveRkgKeyLaw`.
* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_rkgCond_bind_le`:
  conditional `sLaw` + `collectiveRkgKeyLaw` outer-measure tail-peel bridge parameterized by
  `needRlk`.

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
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Probability
open scoped NNReal ENNReal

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

/-- With zero parties (`n = 0`), `collectiveRkgKeyLaw` deterministically produces the zero key. -/
@[simp] theorem collectiveRkgKeyLaw_zero {d q ℓ : ℕ} [NeZero q] (η b : ℕ)
    (s : Fin 0 → Negacyclic ℤ d) (rkgLaws : CollectiveRkgNoiseLaws d ℓ 0) :
    collectiveRkgKeyLaw (q := q) η b s rkgLaws =
      (PMF.pure ⟨fun _ => ⟨0, 0⟩⟩ : PMF (KeySwitchKey d q ℓ)) := by
  simp [collectiveRkgKeyLaw, sumKeySwitchKeys]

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

/-- Conditional `sLaw` + `collectiveRkgKeyLaw` outer-measure tail-peel bridge guarded by an
arbitrary `Prop` condition `needRlk`. Drops all RKG tails when `¬ (needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0)`
and drops `δ_u, δ_e₀, δ_e₁, δ_e₂` when `B_s = 0`, delivering both the `IsKSK` witness and the
guarded per-share secret bound to `hcont`. -/
theorem toOuterMeasure_rkgCond_bind_le
    {d q ℓ n B_s B_pk B_u B_e1 B_r B_e2 : ℕ} [NeZero q] {β : Type*}
    (needRlk : Prop) [Decidable needRlk] (η b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (cont : (Fin n → Negacyclic ℤ d) → KeySwitchKey d q ℓ → PMF β) (ev : Set β)
    (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ err_tail : ℝ≥0)
    (hs : needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hcont : ∀ s rlk,
      (n = 0 → rlk = ⟨fun _ => ⟨0, 0⟩⟩) →
      (needRlk → ∃ err : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly (∑ i, s i)) (castPoly (∑ i, s i) ^ 2) rlk (fun j => (η : ℤ) • err j) ∧
        ∀ j idx, |(err j).coeffs idx| ≤
          (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2 : ℤ)) →
      (needRlk → n ≠ 0 ∧ ℓ ≠ 0 → ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)) →
      (cont s rlk).toOuterMeasure ev ≤ err_tail) :
    (sLaw.bind fun s =>
      (if needRlk then collectiveRkgKeyLaw η b s rkgLaws
       else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind (cont s)).toOuterMeasure ev ≤
      ((if needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 ∧ B_s ≠ 0 then δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        err_tail : ℝ≥0) := by
  by_cases hn : n = 0
  · subst hn
    simp only [collectiveRkgKeyLaw_zero, ne_eq, not_true_eq_false, false_and, and_false,
      ↓reduceIte, zero_add]
    exact PMF.toOuterMeasure_bind_le sLaw _ _ fun s => by
      rw [ite_self, PMF.pure_bind]
      exact hcont s _ (fun _ => rfl)
        (fun _ => ⟨0, fun j => by simp [Ciphertext.phase], fun _ _ => by simp⟩)
        (fun _ h => absurd rfl h.1)
  · by_cases hd : d = 0
    · subst hd
      simp only [ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
      exact PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
        PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
          hcont s rlk (fun h => absurd h hn)
            (fun _ => ⟨0, fun _ => Negacyclic.ext (funext fun idx => idx.elim0),
              fun _ idx => idx.elim0⟩)
            (fun _ _ _ idx => idx.elim0)
    · by_cases hmul : needRlk
      · by_cases hℓ : ℓ = 0
        · subst hℓ
          simp only [hmul, ↓reduceIte, ne_eq, not_true_eq_false, and_false, false_and, zero_add]
          exact PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
            (toOuterMeasure_collectiveRkgKeyLaw_bind_le η b s rkgLaws (cont s) ev
              δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ err_tail
              (fun h => absurd rfl h) (fun h => absurd rfl h.2.1) (fun h => absurd rfl h.2.1)
              (fun h => absurd rfl h.2.1) (fun h => absurd rfl h.2.1) (fun h => absurd rfl h.2.1)
              (fun h => absurd rfl h.2.1) (fun h => absurd rfl h.2.1)
              fun rlk hex => hcont s rlk (fun h => absurd h hn) (fun _ => hex)
                (fun _ h => absurd rfl h.2)).trans_eq (by simp)
        · refine (toOuterMeasure_bind_tail_le sLaw _ _ ev (hs ⟨hmul, hn, hℓ, hd⟩) fun s hs' => by
            simp only [hmul, ↓reduceIte]
            exact toOuterMeasure_collectiveRkgKeyLaw_bind_le η b s rkgLaws (cont s) ev
              δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ err_tail (fun _ => hs')
              (fun _ => hepk ⟨hmul, hn, hℓ, hd⟩) (fun ⟨_, _, _, hb⟩ => hu ⟨hmul, hn, hℓ, hd, hb⟩)
              (fun ⟨_, _, _, hb⟩ => he₀ ⟨hmul, hn, hℓ, hd, hb⟩)
              (fun ⟨_, _, _, hb⟩ => he₁ ⟨hmul, hn, hℓ, hd, hb⟩)
              (fun _ => hr ⟨hmul, hn, hℓ, hd⟩) (fun ⟨_, _, _, hb⟩ => he₂ ⟨hmul, hn, hℓ, hd, hb⟩)
              (fun _ => he₃ ⟨hmul, hn, hℓ, hd⟩)
              fun rlk hex => hcont s rlk (fun h => absurd h hn) (fun _ => hex)
                (fun _ _ => hs')).trans_eq ?_
          congr 1
          by_cases hb : B_s = 0 <;>
            simp only [hmul, hn, hℓ, hd, hb, ne_eq, not_true_eq_false, not_false_eq_true,
              or_self, or_true, true_and, and_false, ↓reduceIte, add_zero] <;> ac_rfl
      · simp only [hmul, false_and, ↓reduceIte, zero_add, PMF.pure_bind]
        exact PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
          hcont s _ (fun h => absurd h hn) (fun h => absurd h hmul) (fun h => absurd h hmul)

end Cslib.Crypto.RLWE.ThresholdFHE
