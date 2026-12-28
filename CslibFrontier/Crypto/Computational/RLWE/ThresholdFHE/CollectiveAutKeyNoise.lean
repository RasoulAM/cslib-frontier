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
import Mathlib.Tactic.Ring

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
* `CollectiveBsgsKeys`, `collectiveBsgsKeysLaw`, `toOuterMeasure_collectiveBsgsKeys_enc_le`:
  shift-`0`-skipping baby-step / giant-step collective rotation-key bundle, sampling law, and
  outer-measure peeler reused by both additive and Shamir BSGS linear noise modules.

## Scope

* Passive (honest-but-curious) `PMF` sampling over `Negacyclic (ZMod q) d` with no PPT witness,
  no modulus-coverage assumption, and no norm bound on secret shares `s`.
* Used by `ThresholdFHE.TotalSumsNoise`, `ThresholdFHE.CollectiveEvalKeyNoise`,
  `ThresholdFHE.BSGSLinearNoise`, and `ThresholdFHE.ShamirBSGSLinearNoise`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyLaw`
* `Cslib.Crypto.RLWE.ThresholdFHE.IsCollectiveAutKey`
* `Cslib.Crypto.RLWE.ThresholdFHE.CollectiveBsgsKeys`
* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveBsgsKeysLaw`

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_collectiveAutKeyLaw_bad_le`
* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_pi_collectiveAutKeyLaw_bind_le`
* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_collectiveBsgsKeys_enc_le`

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

end Cslib.Crypto.RLWE.ThresholdFHE
