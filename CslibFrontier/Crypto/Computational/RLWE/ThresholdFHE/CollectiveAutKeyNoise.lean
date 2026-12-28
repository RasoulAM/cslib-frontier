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
import CslibFrontier.Probability.Product.Event

/-!
# Shared Sampling Laws and Tail Peelers for Collective Automorphism Keys

Low-fan-out shared module factoring the 1-round collective Galois automorphism key sampling law,
its bounded-error predicate, and its single-key and finite-product tail peelers out of sibling
threshold FHE noise modules (background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018]):

* `collectiveAutKeyLaw`: draws a common uniform mask `a` and per-party errors `e ← errLaw`, then
  aggregates `collectiveAutKeyShare` via `collectiveAutKey`.
* `IsCollectiveAutKey`: witness predicate asserting that a key arises from `collectiveAutKey` over
  honest shares with `ℓ_∞` error bound `B_e`.
* `toOuterMeasure_collectiveAutKeyLaw_bad_le`: single-key failure-event bound charging `0` when
  `n = 0 ∨ ℓ = 0 ∨ d = 0`.
* `toOuterMeasure_pi_collectiveAutKeyLaw_bind_le`: universe-polymorphic finite-product union bound
  over arbitrary `[Fintype ι]` families with per-index tail bounds `δ : ι → ℝ≥0` (charging `0` when
  `n = 0 ∨ ℓ = 0 ∨ d = 0`).

## Scope

* Passive (honest-but-curious) `PMF` sampling over `Negacyclic (ZMod q) d` with no PPT witness,
  no modulus-coverage assumption, and no norm bound on secret shares `s`.
* Used by `ThresholdFHE.TotalSumsNoise`, `ThresholdFHE.CollectiveEvalKeyNoise`, and
  `ThresholdFHE.BSGSLinearNoise`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyLaw`
* `Cslib.Crypto.RLWE.ThresholdFHE.IsCollectiveAutKey`

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_collectiveAutKeyLaw_bad_le`
* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_pi_collectiveAutKeyLaw_bind_le`

## References

Background references only.

* [G. Asharov et al., *Multiparty Computation with Low Communication, Computation and Interaction
  via Threshold FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, 2012.
* [D. Boneh et al., *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open scoped ENNReal NNReal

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

/-- Witness predicate stating that `key` is aggregated from honest `collectiveAutKeyShare` shares
under noise scale `η`, base `2 ^ b`, odd exponent `k`, and per-party `ℓ_∞` error bound `B_e`. -/
@[expose] def IsCollectiveAutKey {d q ℓ n : ℕ} (η b k : ℕ) (hk : Odd k) (B_e : ℕ)
    (s : Fin n → Negacyclic (ZMod q) d) (key : KeySwitchKey d q ℓ) : Prop :=
  ∃ (a : Fin ℓ → Negacyclic (ZMod q) d) (e : Fin n → Fin ℓ → Negacyclic ℤ d),
    key = collectiveAutKey a (fun i =>
      collectiveAutKeyShare η b k hk a (s i) fun j => castPoly (e i j)) ∧
    ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)

/-- Bounds the probability that `collectiveAutKeyLaw` fails to satisfy `IsCollectiveAutKey`,
charging `0` whenever `n = 0 ∨ ℓ = 0 ∨ d = 0`. -/
theorem toOuterMeasure_collectiveAutKeyLaw_bad_le {d q ℓ n B_e : ℕ} [NeZero q]
    (η b k : ℕ) (hk : Odd k) (s : Fin n → Negacyclic (ZMod q) d)
    (errLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) {δ : ℝ≥0}
    (herr : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ) :
    (collectiveAutKeyLaw η b k hk s errLaw).toOuterMeasure
      {key | ¬ IsCollectiveAutKey η b k hk B_e s key} ≤
      (if n = 0 ∨ ℓ = 0 ∨ d = 0 then 0 else δ : ℝ≥0) := by
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  by_cases h0 : n = 0 ∨ ℓ = 0 ∨ d = 0
  · refine (PMF.toOuterMeasure_bind_le errLaw _ _ (error := 0) fun e => ?_).trans_eq (by simp [h0])
    have hok : IsCollectiveAutKey η b k hk B_e s (collectiveAutKey a fun i =>
        collectiveAutKeyShare η b k hk a (s i) fun j => castPoly (e i j)) :=
      ⟨a, e, rfl, fun i j idx => by
        rcases h0 with rfl | rfl | rfl
        · exact i.elim0
        · exact j.elim0
        · exact idx.elim0⟩
    change (PMF.pure _).toOuterMeasure {key | ¬ IsCollectiveAutKey η b k hk B_e s key} ≤ 0
    rw [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, ite_eq_right (not_not.mpr hok)]
  · push Not at h0
    refine (toOuterMeasure_bind_tail_le errLaw _
      (fun e => ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)) _ (err := 0) (herr h0)
      fun e he => ?_).trans_eq (by simp [h0.1, h0.2.1, h0.2.2])
    have hmem : collectiveAutKey a (fun i =>
        collectiveAutKeyShare η b k hk a (s i) fun j => castPoly (e i j)) ∉
        {key | ¬ IsCollectiveAutKey η b k hk B_e s key} := not_not.mpr ⟨a, e, rfl, he⟩
    change (PMF.pure _).toOuterMeasure {key | ¬ IsCollectiveAutKey η b k hk B_e s key} ≤
      ((0 : ℝ≥0) : ℝ≥0∞)
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hmem]
    rfl

/-- Finite-product union bound peeling an independent `[Fintype ι]` family of `collectiveAutKeyLaw`
samples with per-index error tails `δ : ι → ℝ≥0`, charging `0` whenever `n = 0 ∨ ℓ = 0 ∨ d = 0`. -/
theorem toOuterMeasure_pi_collectiveAutKeyLaw_bind_le {ι β : Type*} [Fintype ι]
    {d q ℓ n B_e : ℕ} [NeZero q] (η b : ℕ) (kRot : ι → ℕ) (hkRot : ∀ r, Odd (kRot r))
    (s : Fin n → Negacyclic (ZMod q) d)
    (rotErrLaw : ι → PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (ev : Set β)
    (cont : (ι → KeySwitchKey d q ℓ) → PMF β) {δ : ι → ℝ≥0} {errRest : ℝ≥0}
    (hrot : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e : ℤ)} ≤ δ r)
    (hgood : ∀ rotKeys, (∀ r, IsCollectiveAutKey η b (kRot r) (hkRot r) B_e s (rotKeys r)) →
      (cont rotKeys).toOuterMeasure ev ≤ errRest) :
    ((Probability.PMF.pi fun r : ι =>
        collectiveAutKeyLaw η b (kRot r) (hkRot r) s (rotErrLaw r)).bind cont).toOuterMeasure ev ≤
      ((if n = 0 ∨ ℓ = 0 ∨ d = 0 then 0 else ∑ r : ι, δ r) + errRest : ℝ≥0) := by
  refine toOuterMeasure_bind_tail_le _ cont
    (fun rks => ∀ r, IsCollectiveAutKey η b (kRot r) (hkRot r) B_e s (rks r)) ev ?_ hgood
  refine (MeasureTheory.OuterMeasure.mono _ (fun _ h => not_forall.mp h)).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ fun r =>
      {key | ¬ IsCollectiveAutKey η b (kRot r) (hkRot r) B_e s key}).trans ?_)
  refine (Finset.sum_le_sum fun r _ => toOuterMeasure_collectiveAutKeyLaw_bad_le η b (kRot r)
    (hkRot r) s (rotErrLaw r) fun h => hrot h r).trans_eq ?_
  by_cases h0 : n = 0 ∨ ℓ = 0 ∨ d = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    let f : ℝ≥0 →+ ℝ≥0∞ :=
      { toFun := fun x => (x : ℝ≥0∞)
        map_zero' := ENNReal.coe_zero
        map_add' := ENNReal.coe_add }
    exact (map_sum f δ Finset.univ).symm

end Cslib.Crypto.RLWE.ThresholdFHE
