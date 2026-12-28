/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.HoistedLinear
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Decoding-Error Games for Hoisted BSGS Linear Transforms

Extends `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/HoistedLinear.lean` with
probabilistic decoding-error games, sub-Gaussian tail bounds, and exact `= 1` noise-shift failure
for both single-hoisted (`hoistedBsgsDiag`) and double-hoisted hybrid
(`doubleHoistedHybridBsgsDiag`) BSGS linear transforms over the `2 × (2 ^ m / 2)` CRT slot
encoding (`batchEquiv`) for BGV and BFV (background:
[BossuatMouchetTroncosoPastorizaHubaux2021], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012], [HaleviShoup2018], [Hoeffding1963], [SmartVercauteren2014],
[Vershynin2018]):

1. **Shared hoisted key-generation law** (`hoistedBsgsKeyLaw`,
   `toOuterMeasure_hoistedBsgsKeyLaw_bind_le`): samples only the active inverse-Galois baby-step
   keys (`j.val ≠ 0`) and giant-step keys (`i.val * n₁ ≠ 0`) via `Probability.PMF.pi` and
   `RLWE.kskLaw` over modulus `Q_ks` with plaintext scaling `c` and special-modulus scaling `P`
   (skipping key sampling when `n₁ = 0 ∨ n₂ = 0`, and filling shift-`0` slots deterministically).
2. **Single-hoisted decoding-error games** (`bgvHoistedLinearFailureGame`,
   `bfvHoistedLinearFailureGame`): general tail union bounds (`*_le`), independent sub-Gaussian
   specializations (`*_le_of_subgaussian`), and exact `= 1` noise-shift failure theorems
   (`*_shift_eq_one`).
3. **Double-hoisted hybrid decoding-error games** (`bgvDoubleHoistedLinearFailureGame`,
   `bfvDoubleHoistedLinearFailureGame`): general tail union bounds (`*_le`) charging the integer
   secret `ℓ₁` tail only when `P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0`, independent
   sub-Gaussian specializations (`*_le_of_subgaussian`), and exact `= 1` noise-shift failure
   theorems (`*_shift_eq_one`).

## Scope

* All four games reuse `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean`
  (`toOuterMeasure_pi_scaledKskLaw_bind_le`) and
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean` (`toOuterMeasure_polyOfCoeffLaw_le`)
  through `hoistedBsgsKeyLaw` and `toOuterMeasure_hoistedBsgsKeyLaw_bind_le`, with zero
  `PMF.pure false` short-circuits inside any game definition.
* `hoistedBsgsKeyLaw` samples the integer secret `s : Negacyclic ℤ (2 ^ m)` externally (cast to
  `ZMod q` or `ZMod Q` and `ZMod Q_ks`), allowing the same law to serve all four games and exposing
  the `ModDown` secret `ℓ₁` norm tail directly for double-hoisted hybrid transforms.
* All inactive-regime hypotheses are guarded: `n₁ = 0 ∨ n₂ = 0` skips all key tails in
  `toOuterMeasure_hoistedBsgsKeyLaw_bind_le`; `Fin (n₁ - 1)` and `Fin (n₂ - 1)` omit shift-`0`
  keys; `1 < n₁ ∨ 1 < n₂` guards `hq` in single-hoisted theorems; `doubleHoistedModDownCount n₁ n₂
  ≠ 0` guards `hq` and `P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0` guards `hcop` (BGV only) and
  the secret `ℓ₁` tail `hs` / `hsub_s` in double-hoisted theorems.
* **Total-division convention:** all `*_le_of_subgaussian` theorems accept `σ_* : ℝ≥0` with no
  positivity side condition; at `σ = 0`, Lean's division-by-zero convention evaluates
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial upper bound.
* Computational RLWE/KDM security, RNS-decomposed `ModUp`, CKKS approximate slots, and asymptotic
  runtime claims are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.hoistedBsgsKeyLaw`: shared product distribution over active
  inverse-Galois baby-step and giant-step key-switching keys.
* `Cslib.Crypto.RLWE.SlotBatching.bgvHoistedLinearFailureGame`: decoding-error game for packed
  BGV `hoistedBsgsDiag`.
* `Cslib.Crypto.RLWE.SlotBatching.bfvHoistedLinearFailureGame`: decoding-error game for packed
  BFV `hoistedBsgsDiag`.
* `Cslib.Crypto.RLWE.SlotBatching.bgvDoubleHoistedLinearFailureGame`: decoding-error game for
  packed BGV `doubleHoistedHybridBsgsDiag`.
* `Cslib.Crypto.RLWE.SlotBatching.bfvDoubleHoistedLinearFailureGame`: decoding-error game for
  packed BFV `doubleHoistedHybridBsgsDiag`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.toOuterMeasure_hoistedBsgsKeyLaw_bind_le`: generic
  active-index tail union bound for `hoistedBsgsKeyLaw`.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvHoistedLinearFailureGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvHoistedLinearFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvHoistedLinearFailureGame_shift_eq_one`:
  general, sub-Gaussian, and exact `= 1` noise-shift failure theorems for single-hoisted BGV.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvHoistedLinearFailureGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvHoistedLinearFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvHoistedLinearFailureGame_shift_eq_one`:
  general, sub-Gaussian, and exact `= 1` noise-shift failure theorems for single-hoisted BFV.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvDoubleHoistedLinearFailureGame_le`,
  `succProbability_bgvDoubleHoistedLinearFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvDoubleHoistedLinearFailureGame_shift_eq_one`:
  general, sub-Gaussian, and exact `= 1` noise-shift failure theorems for double-hoisted BGV.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvDoubleHoistedLinearFailureGame_le`,
  `succProbability_bfvDoubleHoistedLinearFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvDoubleHoistedLinearFailureGame_shift_eq_one`:
  general, sub-Gaussian, and exact `= 1` noise-shift failure theorems for double-hoisted BFV.

## References

Background references only.

* [J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, and J.-P. Hubaux, *Efficient Bootstrapping for
  Approximate Homomorphic Encryption with Non-sparse
  Keys*][BossuatMouchetTroncosoPastorizaHubaux2021], EUROCRYPT 2021, Part I, LNCS 12696,
  pp. 587–617, Springer, 2021.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], CRYPTO 2018, Part I, LNCS 10991, pp. 93–120, Springer, 2018.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, Springer, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Hoisted BSGS Key Law and Decoding-Error Games -/

/-- Shared product distribution over the active inverse-Galois baby-step keys (`j.val ≠ 0`) and
giant-step keys (`i.val * n₁ ≠ 0`) over modulus `Q_ks` with error scaling `c` and target scaling
`P`. When `n₁ = 0 ∨ n₂ = 0`, returns deterministic zero keys without drawing error samples;
shift-`0` slots are always filled deterministically with `⟨fun _ => ⟨0, 0⟩⟩`. -/
@[expose] noncomputable def hoistedBsgsKeyLaw {m Q_ks : ℕ} [NeZero Q_ks] (c b ℓ P n₁ n₂ : ℕ)
    (s : Negacyclic ℤ (2 ^ m))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF ((Fin n₁ → KeySwitchKey (2 ^ m) Q_ks ℓ) × (Fin n₂ → KeySwitchKey (2 ^ m) Q_ks ℓ)) :=
  if n₁ = 0 ∨ n₂ = 0 then
    PMF.pure (fun _ => ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩)
  else do
    let babyAct ← Probability.PMF.pi fun j : Fin (n₁ - 1) =>
      kskLaw ℓ b ((babyErrLaw j).map fun e => castPoly (q := Q_ks) ((c : ℤ) • e))
        (castPoly (galoisAutomorph (invPowModFive m (j.val + 1))
          (odd_invPowModFive m (j.val + 1)) s))
        ((P : ZMod Q_ks) • castPoly s)
    let giantAct ← Probability.PMF.pi fun i : Fin (n₂ - 1) =>
      kskLaw ℓ b ((giantErrLaw i).map fun e => castPoly (q := Q_ks) ((c : ℤ) • e))
        (castPoly s)
        ((P : ZMod Q_ks) • galoisAutomorph (5 ^ ((i.val + 1) * n₁)) (Odd.pow odd_five) (castPoly s))
    pure
      (fun j : Fin n₁ =>
        if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else babyAct ⟨j.val - 1, by omega⟩,
       fun i : Fin n₂ =>
        if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else giantAct ⟨i.val - 1, by omega⟩)

/-- Decoding-error game for packed BGV single-hoisted BSGS (`hoistedBsgsDiag`). -/
@[expose] noncomputable def bgvHoistedLinearFailureGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ n₁ n₂ : ℕ)
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v ← inErrLaw
  let ⟨babyKeys, giantKeys⟩ ← hoistedBsgsKeyLaw t b ℓ 1 n₁ n₂ s babyErrLaw giantErrLaw
  let ct := BGV.encrypt t (castPoly s) a v ((batchEquiv hm ζ hprim).symm u)
  let out := hoistedBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t (castPoly s) out) ≠ expected))

/-- Decoding-error game for packed BFV single-hoisted BSGS (`hoistedBsgsDiag`). -/
@[expose] noncomputable def bfvHoistedLinearFailureGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ n₁ n₂ : ℕ)
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v ← inErrLaw
  let ⟨babyKeys, giantKeys⟩ ← hoistedBsgsKeyLaw 1 b ℓ 1 n₁ n₂ s babyErrLaw giantErrLaw
  let ct := BFV.encrypt t (castPoly s) a v ((batchEquiv hm ζ hprim).symm u)
  let out := hoistedBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  pure (decide (batchEquiv hm ζ hprim (BFV.decrypt t (castPoly s) out) ≠ expected))

/-- Decoding-error game for packed BGV double-hoisted hybrid BSGS
(`doubleHoistedHybridBsgsDiag`) over `ZMod (Q * P)`. -/
@[expose] noncomputable def bgvDoubleHoistedLinearFailureGame {m t Q P : ℕ}
    [Fact t.Prime] [NeZero Q] [NeZero P]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ n₁ n₂ : ℕ)
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod Q) (2 ^ m))
  let v ← inErrLaw
  let ⟨babyKeys, giantKeys⟩ ← hoistedBsgsKeyLaw t b ℓ P n₁ n₂ s babyErrLaw giantErrLaw
  let ct := BGV.encrypt t (castPoly s) a v ((batchEquiv hm ζ hprim).symm u)
  let out := doubleHoistedHybridBsgsDiag t b ℓ P n₁ n₂ babyKeys giantKeys diagPt ct
  pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t (castPoly s) out) ≠ expected))

/-- Decoding-error game for packed BFV double-hoisted hybrid BSGS
(`doubleHoistedHybridBsgsDiag`) over `ZMod (Q * P)`. -/
@[expose] noncomputable def bfvDoubleHoistedLinearFailureGame {m t Q P : ℕ}
    [Fact t.Prime] [NeZero Q] [NeZero P]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ n₁ n₂ : ℕ)
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod Q) (2 ^ m))
  let v ← inErrLaw
  let ⟨babyKeys, giantKeys⟩ ← hoistedBsgsKeyLaw 1 b ℓ P n₁ n₂ s babyErrLaw giantErrLaw
  let ct := BFV.encrypt t (castPoly s) a v ((batchEquiv hm ζ hprim).symm u)
  let out := doubleHoistedHybridBsgsDiag 1 b ℓ P n₁ n₂ babyKeys giantKeys diagPt ct
  pure (decide (batchEquiv hm ζ hprim (BFV.decrypt t (castPoly s) out) ≠ expected))

/-! ### 2. Generic Active-Index Key-Law and Game Union Bounds -/

/-- Generic outer-measure union bound for any continuation sampling `(babyKeys, giantKeys)` from
`hoistedBsgsKeyLaw`: charges only the active `Fin (n₁ - 1)` baby-step and `Fin (n₂ - 1)` giant-step
keys, and drops all key tails when `n₁ = 0 ∨ n₂ = 0`. -/
theorem toOuterMeasure_hoistedBsgsKeyLaw_bind_le {β : Type*} {m Q_ks : ℕ} [NeZero Q_ks]
    (c b ℓ P n₁ n₂ B_ksk : ℕ) (s : Negacyclic ℤ (2 ^ m))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (hbaby : 0 < n₁ → 0 < n₂ → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant : 0 < n₁ → 0 < n₂ → ∀ i,
      (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (ev : Set β)
    (cont : (Fin n₁ → KeySwitchKey (2 ^ m) Q_ks ℓ) × (Fin n₂ → KeySwitchKey (2 ^ m) Q_ks ℓ) →
      PMF β)
    {errRest : ℝ≥0}
    (hgood : ∀ bk gk,
      (∃ eb : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m),
        (0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
          IsKSK b (castPoly (galoisAutomorph (invPowModFive m j.val)
            (odd_invPowModFive m j.val) s)) ((P : ZMod Q_ks) • castPoly s)
            (bk j) (fun k => (c : ℤ) • eb j k)) ∧
        (0 < n₂ → ∀ j k r, j.val ≠ 0 → |(eb j k).coeffs r| ≤ (B_ksk : ℤ))) →
      (∃ eg : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m),
        (0 < n₁ → ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
          IsKSK b (castPoly s) ((P : ZMod Q_ks) • galoisAutomorph (5 ^ (i.val * n₁))
            (Odd.pow odd_five) (castPoly s)) (gk i) (fun k => (c : ℤ) • eg i k)) ∧
        (0 < n₁ → ∀ i k r, i.val * n₁ ≠ 0 → |(eg i k).coeffs r| ≤ (B_ksk : ℤ))) →
      (cont (bk, gk)).toOuterMeasure ev ≤ errRest) :
    ((hoistedBsgsKeyLaw c b ℓ P n₁ n₂ s babyErrLaw giantErrLaw).bind cont).toOuterMeasure ev ≤
      ((if 0 < n₁ ∧ 0 < n₂ then
          (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
            (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i)
        else 0) + errRest : ℝ≥0) := by
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · have hn : ¬ (0 < n₁ ∧ 0 < n₂) := by omega
    simp only [hoistedBsgsKeyLaw, h0, ↓reduceIte, PMF.pure_bind, hn, zero_add]
    exact hgood _ _ ⟨fun _ _ => 0, fun h2 _ _ => by rcases h0 with rfl | rfl <;> omega,
      fun _ _ _ _ _ => by simp⟩
      ⟨fun _ _ => 0, fun h1 i hi => by
        rcases h0 with rfl | rfl
        · omega
        · exact i.elim0,
        fun _ _ _ _ _ => by simp⟩
  obtain ⟨hn1, hn2⟩ := not_or.mp h0
  have hn1p := Nat.pos_of_ne_zero hn1
  have hn2p := Nat.pos_of_ne_zero hn2
  simp only [hoistedBsgsKeyLaw, h0, ↓reduceIte, hn1p, hn2p, and_self, add_assoc, pmf_norm]
  refine toOuterMeasure_pi_scaledKskLaw_bind_le (fun _ => b) c B_ksk babyErrLaw _ _ δ_baby
      (hbaby hn1p hn2p) ev _ fun babyAct hb =>
    toOuterMeasure_pi_scaledKskLaw_bind_le (fun _ => b) c B_ksk giantErrLaw _ _ δ_giant
      (hgiant hn1p hn2p) ev _ fun giantAct hg => ?_
  choose ebA heb_ksk heb_bd using hb
  choose egA heg_ksk heg_bd using hg
  refine hgood _ _
    ⟨fun j => if h : j.val = 0 then 0 else ebA ⟨j.val - 1, by omega⟩,
      fun _ j hj => by
        simpa only [hj, ↓reduceDIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] using
          heb_ksk ⟨j.val - 1, by omega⟩,
      fun _ j k r hj => by
        simpa only [hj, ↓reduceDIte] using heb_bd ⟨j.val - 1, by omega⟩ k r⟩
    ⟨fun i => if h : i.val = 0 then 0 else egA ⟨i.val - 1, by omega⟩,
      fun _ i hi => by
        have hi0 : i.val ≠ 0 := Nat.ne_zero_of_mul_ne_zero_left hi
        simpa only [hi0, ↓reduceDIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using
          heg_ksk ⟨i.val - 1, by omega⟩,
      fun _ i k r hi => by
        have hi0 : i.val ≠ 0 := Nat.ne_zero_of_mul_ne_zero_left hi
        simpa only [hi0, ↓reduceDIte] using heg_bd ⟨i.val - 1, by omega⟩ k r⟩

private theorem toOuterMeasure_hoistedGame_le {m t q Q_ks : ℕ} [Fact t.Prime] [NeZero q]
    [NeZero Q_ks] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (c b ℓ P n₁ n₂ B_ksk B_s B_v : ℕ) (useSec : Bool)
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (enc : Negacyclic (ZMod q) (2 ^ m) → Negacyclic (ZMod q) (2 ^ m) → Negacyclic ℤ (2 ^ m) →
      Ciphertext (2 ^ m) q)
    (eval : (Fin n₁ → KeySwitchKey (2 ^ m) Q_ks ℓ) → (Fin n₂ → KeySwitchKey (2 ^ m) Q_ks ℓ) →
      Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q)
    (dec : Negacyclic (ZMod q) (2 ^ m) → Ciphertext (2 ^ m) q → Negacyclic (ZMod t) (2 ^ m))
    (target expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (ev : Set Bool)
    (δ_s δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (hs : useSec = true → sRLWELaw.toOuterMeasure
      {s | ¬ ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_v : ℤ)} ≤ δ_in)
    (hbaby : 0 < n₁ → 0 < n₂ → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant : 0 < n₁ → 0 < n₂ → ∀ i,
      (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (hgood : ∀ (s : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
      (v : Negacyclic ℤ (2 ^ m)) (bk : Fin n₁ → KeySwitchKey (2 ^ m) Q_ks ℓ)
      (gk : Fin n₂ → KeySwitchKey (2 ^ m) Q_ks ℓ)
      (eb : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
      (eg : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m)),
      (useSec = true → ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ)) →
      (∀ r, |v.coeffs r| ≤ (B_v : ℤ)) →
      (0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
        IsKSK b (castPoly (galoisAutomorph (invPowModFive m j.val)
          (odd_invPowModFive m j.val) s)) ((P : ZMod Q_ks) • castPoly s)
          (bk j) (fun k => (c : ℤ) • eb j k)) →
      (0 < n₂ → ∀ j k r, j.val ≠ 0 → |(eb j k).coeffs r| ≤ (B_ksk : ℤ)) →
      (0 < n₁ → ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
        IsKSK b (castPoly s) ((P : ZMod Q_ks) • galoisAutomorph (5 ^ (i.val * n₁))
          (Odd.pow odd_five) (castPoly s)) (gk i) (fun k => (c : ℤ) • eg i k)) →
      (0 < n₁ → ∀ i k r, i.val * n₁ ≠ 0 → |(eg i k).coeffs r| ≤ (B_ksk : ℤ)) →
      batchEquiv hm ζ hprim (dec (castPoly s) (eval bk gk (enc (castPoly s) a v))) = target)
    (hev : decide (target ≠ expected) ∉ ev) :
    (do
      let s ← sRLWELaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let v ← inErrLaw
      let ⟨bk, gk⟩ ← hoistedBsgsKeyLaw c b ℓ P n₁ n₂ s babyErrLaw giantErrLaw
      pure (decide (batchEquiv hm ζ hprim
        (dec (castPoly s) (eval bk gk (enc (castPoly s) a v))) ≠ expected))).toOuterMeasure ev ≤
      (((if useSec then δ_s else 0) + δ_in +
        (if 0 < n₁ ∧ 0 < n₂ then
          (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
            (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i)
        else 0) : ℝ≥0) : ℝ≥0∞) := by
  let rest : ℝ≥0 := δ_in + if 0 < n₁ ∧ 0 < n₂ then
    (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
      (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) else 0
  have hinner (s : Negacyclic ℤ (2 ^ m))
      (hs_s : useSec = true → ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ)) :
      (do
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
        let v ← inErrLaw
        let ⟨bk, gk⟩ ← hoistedBsgsKeyLaw c b ℓ P n₁ n₂ s babyErrLaw giantErrLaw
        pure (decide (batchEquiv hm ζ hprim
          (dec (castPoly s) (eval bk gk (enc (castPoly s) a v))) ≠ expected))).toOuterMeasure ev ≤
        (rest : ℝ≥0∞) := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    rw [show (rest : ℝ≥0∞) = (δ_in : ℝ≥0∞) + ((if 0 < n₁ ∧ 0 < n₂ then
        (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
          (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) else 0 : ℝ≥0) : ℝ≥0∞) by
      rw [← ENNReal.coe_add]]
    refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ {v | ¬ ∀ r, |v.coeffs r| ≤ (B_v : ℤ)} ev _
      fun v _ hv => ?_).trans (add_le_add hin le_rfl)
    simp only [pmf_norm]
    simpa only [add_zero] using toOuterMeasure_hoistedBsgsKeyLaw_bind_le c b ℓ P n₁ n₂ B_ksk s
      babyErrLaw giantErrLaw δ_baby δ_giant hbaby hgiant ev _ (errRest := 0)
      fun bk gk ⟨eb, hbk, hbb⟩ ⟨eg, hgk, hgb⟩ => by
        simp only [pmf_norm]
        rw [PMF.toOuterMeasure_pure_apply, hgood s a v bk gk eb eg hs_s (not_not.mp hv)
          hbk hbb hgk hgb, ite_eq_right hev, ENNReal.coe_zero]
  rw [add_assoc, ENNReal.coe_add]
  have hgoal : (do
      let s ← sRLWELaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let v ← inErrLaw
      let ⟨bk, gk⟩ ← hoistedBsgsKeyLaw c b ℓ P n₁ n₂ s babyErrLaw giantErrLaw
      pure (decide (batchEquiv hm ζ hprim
        (dec (castPoly s) (eval bk gk (enc (castPoly s) a v))) ≠ expected))) =
    sRLWELaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        inErrLaw.bind fun v =>
          (hoistedBsgsKeyLaw c b ℓ P n₁ n₂ s babyErrLaw giantErrLaw).bind fun p =>
            PMF.pure (decide (batchEquiv hm ζ hprim
              (dec (castPoly s) (eval p.1 p.2 (enc (castPoly s) a v))) ≠ expected)) := by
    simp only [pmf_norm]
  rw [hgoal]
  cases hu : useSec
  · simpa only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_zero, zero_add] using
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s => by
        simpa only [pmf_norm] using hinner s (by simp [hu])
  · exact (PMF.toOuterMeasure_bind_le_add sRLWELaw _
      {s | ¬ ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ)} ev (rest : ℝ≥0∞)
      fun s _ hs_s => by
        simpa only [pmf_norm] using hinner s fun _ => not_not.mp hs_s).trans
      (add_le_add (by simpa only [↓reduceIte] using hs hu) le_rfl)

private theorem toOuterMeasure_poly_l1_le {m B_sc : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Fin (2 ^ m) → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ r, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ r).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun r => val (ω r)).toOuterMeasure
        {s | ¬ ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ ((2 ^ m * B_sc : ℕ) : ℤ)} ≤
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sc + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) :=
  (MeasureTheory.OuterMeasure.mono _
    (s₁ := {s : Negacyclic ℤ (2 ^ m) |
      ¬ ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ ((2 ^ m * B_sc : ℕ) : ℤ)})
    (s₂ := {s : Negacyclic ℤ (2 ^ m) | ¬ ∀ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_sc : ℤ)})
    fun s hs hall => hs <| (Finset.sum_le_sum fun r _ => hall r).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul])).trans (toOuterMeasure_polyOfCoeffLaw_le μ val σ B_sc hsub)

private theorem hoisted_pos_of_hn {m n₁ n₂ : ℕ} (hm : 1 ≤ m) (hn : n₂ * n₁ = 2 ^ m / 2) :
    0 < n₁ ∧ 0 < n₂ := by
  have hp : 0 < n₂ * n₁ := hn ▸ halfDim_pos hm
  exact ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne'),
    Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne')⟩

/-! ### 3. Single-Hoisted BGV and BFV Theorems -/

/-- General three-source tail bound for `bgvHoistedLinearFailureGame`, guarding `hq` on
`1 < n₁ ∨ 1 < n₂` and sampling only active `Fin (n₁ - 1)` baby-step and `Fin (n₂ - 1)` giant-step
keys. -/
theorem succProbability_bgvHoistedLinearFailureGame_le {m t q : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_e : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : 1 < n₁ ∨ 1 < n₂ → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_e) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q)
    (δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_e : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant : ∀ i,
      (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (bgvHoistedLinearFailureGame (q := q) hm ζ hprim b ℓ n₁ n₂ sRLWELaw inErrLaw babyErrLaw
        giantErrLaw diagPt u (fun row col => (M row).mulVec (u row) col)).succProbability ≤
      δ_in + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  obtain ⟨hn1p, hn2p⟩ := hoisted_pos_of_hn hm hn
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bgvHoistedLinearFailureGame, pmf_norm, Bool.false_eq_true, ↓reduceIte, zero_add,
    hn1p, hn2p, and_self, add_assoc] using
    toOuterMeasure_hoistedGame_le (q := q) (Q_ks := q) hm ζ hprim t b ℓ 1 n₁ n₂ B_ksk 0 B_e false
      sRLWELaw inErrLaw babyErrLaw giantErrLaw
      (BGV.encrypt t · · · ((batchEquiv hm ζ hprim).symm u))
      (hoistedBsgsDiag b ℓ n₁ n₂ · · diagPt) (BGV.decrypt t)
      (fun row col => (M row).mulVec (u row) col) _ {true} 0 δ_in δ_baby δ_giant
      (by simp) hin (fun _ _ => hbaby) (fun _ _ => hgiant)
      (fun s a v bk gk eb eg _ hv hbk hbb hgk hgb => funext fun row => funext fun col =>
        bgv_batchEquiv_decrypt_hoistedBsgsDiag hm ζ hprim hn
          (fun h => hq (h.elim (fun x => Or.inl x.1) (fun x => Or.inr x.2))) (castPoly s)
          bk eb
          (fun j hj => by
            simpa only [Nat.cast_one, one_smul, castPoly, mapPoly_galoisAutomorph] using
              hbk hn2p j hj)
          (fun j k r hj => hbb hn2p j k r hj) gk eg
          (fun i hi => by simpa only [Nat.cast_one, one_smul] using hgk hn1p i hi)
          (fun i k r hi => hgb hn1p i k r hi) M diagPt hdiag_mod hdiag_bd _ _ u
          (BGV.phase_encrypt t (castPoly s) a v _)
          (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
          (BGV.abs_encrypt_phase_le _ hv) hmargin row col) (by simp)

/-- Sub-Gaussian specialization for `bgvHoistedLinearFailureGame` via
`RLWE.toOuterMeasure_polyOfCoeffLaw_le` (no positivity assumption on `σ_*`). -/
theorem succProbability_bgvHoistedLinearFailureGame_le_of_subgaussian
    {m t q : ℕ} [Fact t.Prime] {Ω_in Ω_baby Ω_giant : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_baby] [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [Finite Ω_giant] [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_e : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : 1 < n₁ ∨ 1 < n₂ → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic ℤ (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_baby : Fin (n₁ - 1) → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (hsub_baby :
      ∀ j r, HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j r).toMeasure)
    (μ_giant : Fin (n₂ - 1) → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (hsub_giant :
      ∀ i r, HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i r).toMeasure)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_e) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bgvHoistedLinearFailureGame (q := q) hm ζ hprim b ℓ n₁ n₂ sRLWELaw
        ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
        (fun j => (Probability.PMF.pi (μ_baby j)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_baby (ω r))
        (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_giant (ω r))
        diagPt u (fun row col => (M row).mulVec (u row) col)).succProbability ≤
      tail B_e σ_in + ((n₁ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_baby) +
        ((n₂ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_giant) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    succProbability_bgvHoistedLinearFailureGame_le hm ζ hprim b ℓ n₁ n₂ B_ksk B_d B_e hn hq
      sRLWELaw _ _ _ M diagPt hdiag_mod hdiag_bd u hmargin _ (fun _ => _) (fun _ => _)
      (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_e hsub_in)
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_baby j) val_baby σ_baby B_ksk (hsub_baby j))
      (fun i => toOuterMeasure_polyOfCoeffLaw_le (μ_giant i) val_giant σ_giant B_ksk (hsub_giant i))

/-- Exact `= 1` decoding-failure probability for `bgvHoistedLinearFailureGame` when shifting
`inErrLaw` by `⌊q / t⌋ • uShift` (`‖uShift‖_∞ ≤ 1`), mapping the input slot vector from `u` to
`u' = u - q • batchEquiv uShift` with `M u' ≠ M u`. -/
theorem succProbability_bgvHoistedLinearFailureGame_shift_eq_one {m t q : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_e : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : 1 < n₁ ∨ 1 < n₂ → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (uShift : Negacyclic ℤ (2 ^ m))
    (huShift : ∀ r, |uShift.coeffs r| ≤ 1)
    (hne : (fun row col => (M row).mulVec (fun c => u row c - (q : ZMod t) *
        batchEquiv hm ζ hprim (castPoly (q := t) uShift) row c) col) ≠
      fun row col => (M row).mulVec (u row) col)
    (hmargin : 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_e + q % t) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_e : ℤ)} ≤ 0)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0)
    (hgiant : ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (bgvHoistedLinearFailureGame (q := q) hm ζ hprim b ℓ n₁ n₂ sRLWELaw
        (inErrLaw.map (· + ((q / t : ℕ) : ℤ) • uShift)) babyErrLaw giantErrLaw
        diagPt u (fun row col => (M row).mulVec (u row) col)).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  obtain ⟨hn1p, hn2p⟩ := hoisted_pos_of_hn hm hn
  let u' := fun row col =>
    u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvHoistedLinearFailureGame, pmf_norm, PMF.bind_map, Function.comp_def,
    Bool.false_eq_true, ↓reduceIte, ite_self, mul_zero, Finset.sum_const_zero, add_zero,
    ENNReal.coe_zero]
    using toOuterMeasure_hoistedGame_le (q := q) (Q_ks := q) hm ζ hprim t b ℓ 1 n₁ n₂ B_ksk 0 B_e
      false sRLWELaw inErrLaw babyErrLaw giantErrLaw
      (fun s a v => BGV.encrypt t s a (v + ((q / t : ℕ) : ℤ) • uShift)
        ((batchEquiv hm ζ hprim).symm u))
      (hoistedBsgsDiag b ℓ n₁ n₂ · · diagPt) (BGV.decrypt t)
      (fun row col => (M row).mulVec (u' row) col)
      (fun row col => (M row).mulVec (u row) col) {false} 0 0 (fun _ => 0) (fun _ => 0)
      (by simp) hin (fun _ _ => hbaby) (fun _ _ => hgiant)
      (fun s a v bk gk eb eg _ hv hbk hbb hgk hgb => funext fun row => funext fun col => by
        obtain ⟨hph, hmod, hbd⟩ := BGV.phase_encrypt_add_shift (castPoly s) a v uShift hv huShift
          ((batchEquiv hm ζ hprim).symm u)
        have hmu : castPoly (q := t) _ = (batchEquiv hm ζ hprim).symm u' :=
          hmod.trans ((batchEquiv hm ζ hprim).injective (by
            ext r c
            simp only [RingEquiv.apply_symm_apply, map_sub, Pi.sub_apply, u']
            rw [Nat.cast_smul_eq_nsmul (ZMod t), map_nsmul, Pi.smul_apply, Pi.smul_apply,
              nsmul_eq_mul]))
        exact bgv_batchEquiv_decrypt_hoistedBsgsDiag hm ζ hprim hn
          (fun h => hq (h.elim (fun x => Or.inl x.1) (fun x => Or.inr x.2))) (castPoly s)
          bk eb
          (fun j hj => by
            simpa only [Nat.cast_one, one_smul, castPoly, mapPoly_galoisAutomorph] using
              hbk hn2p j hj)
          (fun j k r hj => hbb hn2p j k r hj) gk eg
          (fun i hi => by simpa only [Nat.cast_one, one_smul] using hgk hn1p i hi)
          (fun i k r hi => hgb hn1p i k r hi) M diagPt hdiag_mod hdiag_bd _ _ u' hph hmu hbd
          hmargin row col)
      (by
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not]
        exact hne)

/-- General three-source tail bound for `bfvHoistedLinearFailureGame`, guarding `hq` on
`1 < n₁ ∨ 1 < n₂` and sampling only active `Fin (n₁ - 1)` baby-step and `Fin (n₂ - 1)` giant-step
keys. -/
theorem succProbability_bfvHoistedLinearFailureGame_le {m t q : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : 1 < n₁ ∨ 1 < n₂ → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q)
    (δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_v : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant : ∀ i,
      (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (bfvHoistedLinearFailureGame (q := q) hm ζ hprim b ℓ n₁ n₂ sRLWELaw inErrLaw babyErrLaw
        giantErrLaw diagPt u (fun row col => (M row).mulVec (u row) col)).succProbability ≤
      δ_in + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  obtain ⟨hn1p, hn2p⟩ := hoisted_pos_of_hn hm hn
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bfvHoistedLinearFailureGame, pmf_norm, Bool.false_eq_true, ↓reduceIte, zero_add,
    hn1p, hn2p, and_self, add_assoc] using
    toOuterMeasure_hoistedGame_le (q := q) (Q_ks := q) hm ζ hprim 1 b ℓ 1 n₁ n₂ B_ksk 0 B_v false
      sRLWELaw inErrLaw babyErrLaw giantErrLaw
      (BFV.encrypt t · · · ((batchEquiv hm ζ hprim).symm u))
      (hoistedBsgsDiag b ℓ n₁ n₂ · · diagPt) (BFV.decrypt t)
      (fun row col => (M row).mulVec (u row) col) _ {true} 0 δ_in δ_baby δ_giant
      (by simp) hin (fun _ _ => hbaby) (fun _ _ => hgiant)
      (fun s a v bk gk eb eg _ hv hbk hbb hgk hgb => funext fun row => funext fun col =>
        bfv_batchEquiv_decrypt_hoistedBsgsDiag hm ζ hprim hn
          (fun h => hq (h.elim (fun x => Or.inl x.1) (fun x => Or.inr x.2))) (castPoly s)
          bk eb
          (fun j hj => by
            simpa only [Nat.cast_one, one_zsmul, one_smul, castPoly, mapPoly_galoisAutomorph] using
              hbk hn2p j hj)
          (fun j k r hj => hbb hn2p j k r hj) gk eg
          (fun i hi => by simpa only [Nat.cast_one, one_zsmul, one_smul] using hgk hn1p i hi)
          (fun i k r hi => hgb hn1p i k r hi) M diagPt hdiag_mod hdiag_bd _ u v
          (BFV.phase_encrypt t _ a v _) hv hmargin row col) (by simp)

/-- Sub-Gaussian specialization for `bfvHoistedLinearFailureGame` via
`RLWE.toOuterMeasure_polyOfCoeffLaw_le` (no positivity assumption on `σ_*`). -/
theorem succProbability_bfvHoistedLinearFailureGame_le_of_subgaussian
    {m t q : ℕ} [Fact t.Prime] {Ω_in Ω_baby Ω_giant : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_baby] [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [Finite Ω_giant] [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : 1 < n₁ ∨ 1 < n₂ → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic ℤ (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_baby : Fin (n₁ - 1) → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (hsub_baby :
      ∀ j r, HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j r).toMeasure)
    (μ_giant : Fin (n₂ - 1) → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (hsub_giant :
      ∀ i r, HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i r).toMeasure)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bfvHoistedLinearFailureGame (q := q) hm ζ hprim b ℓ n₁ n₂ sRLWELaw
        ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
        (fun j => (Probability.PMF.pi (μ_baby j)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_baby (ω r))
        (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_giant (ω r))
        diagPt u (fun row col => (M row).mulVec (u row) col)).succProbability ≤
      tail B_v σ_in + ((n₁ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_baby) +
        ((n₂ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_giant) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    succProbability_bfvHoistedLinearFailureGame_le hm ζ hprim b ℓ n₁ n₂ B_ksk B_d B_v hn hq
      sRLWELaw _ _ _ M diagPt hdiag_mod hdiag_bd u hmargin _ (fun _ => _) (fun _ => _)
      (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_v hsub_in)
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_baby j) val_baby σ_baby B_ksk (hsub_baby j))
      (fun i => toOuterMeasure_polyOfCoeffLaw_le (μ_giant i) val_giant σ_giant B_ksk (hsub_giant i))

/-- Exact `= 1` decoding-failure probability for `bfvHoistedLinearFailureGame` under the
`BFV.delta`-scaled input error shift `Δ • (plainLift m' - plainLift m)` when `M u' ≠ M u`. -/
theorem succProbability_bfvHoistedLinearFailureGame_shift_eq_one {m t q : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : 1 < n₁ ∨ 1 < n₂ → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hne : (fun row col => (M row).mulVec (u' row) col) ≠
      fun row col => (M row).mulVec (u row) col)
    (hmargin : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_v : ℤ)} ≤ 0)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0)
    (hgiant : ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) •
      (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
        BFV.plainLift ((batchEquiv hm ζ hprim).symm u))
    (bfvHoistedLinearFailureGame (q := q) hm ζ hprim b ℓ n₁ n₂ sRLWELaw (inErrLaw.map (shift + ·))
        babyErrLaw giantErrLaw diagPt u
        (fun row col => (M row).mulVec (u row) col)).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  obtain ⟨hn1p, hn2p⟩ := hoisted_pos_of_hn hm hn
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bfvHoistedLinearFailureGame, pmf_norm, PMF.bind_map, Function.comp_def,
    Bool.false_eq_true, ↓reduceIte, ite_self, mul_zero, Finset.sum_const_zero, add_zero,
    ENNReal.coe_zero]
    using toOuterMeasure_hoistedGame_le (q := q) (Q_ks := q) hm ζ hprim 1 b ℓ 1 n₁ n₂ B_ksk 0 B_v
      false sRLWELaw inErrLaw babyErrLaw giantErrLaw
      (fun s a v => BFV.encrypt t s a ((BFV.delta q t : ℤ) •
        (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
          BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + v) ((batchEquiv hm ζ hprim).symm u))
      (hoistedBsgsDiag b ℓ n₁ n₂ · · diagPt) (BFV.decrypt t)
      (fun row col => (M row).mulVec (u' row) col)
      (fun row col => (M row).mulVec (u row) col) {false} 0 0 (fun _ => 0) (fun _ => 0)
      (by simp) hin (fun _ _ => hbaby) (fun _ _ => hgiant)
      (fun s a v bk gk eb eg _ hv hbk hbb hgk hgb => funext fun row => funext fun col => by
        have henc : BFV.encrypt t (castPoly s) a ((BFV.delta q t : ℤ) •
            (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
              BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + v)
            ((batchEquiv hm ζ hprim).symm u) =
            BFV.encrypt t (castPoly s) a v ((batchEquiv hm ζ hprim).symm u') := by
          simp only [BFV.encrypt]
          congr 3
          rw [smul_sub]
          abel
        rw [henc]
        exact bfv_batchEquiv_decrypt_hoistedBsgsDiag hm ζ hprim hn
          (fun h => hq (h.elim (fun x => Or.inl x.1) (fun x => Or.inr x.2))) (castPoly s)
          bk eb
          (fun j hj => by
            simpa only [Nat.cast_one, one_zsmul, one_smul, castPoly, mapPoly_galoisAutomorph] using
              hbk hn2p j hj)
          (fun j k r hj => hbb hn2p j k r hj) gk eg
          (fun i hi => by simpa only [Nat.cast_one, one_zsmul, one_smul] using hgk hn1p i hi)
          (fun i k r hi => hgb hn1p i k r hi) M diagPt hdiag_mod hdiag_bd _ u' v
          (BFV.phase_encrypt t _ a v _) hv hmargin row col)
      (by simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hne,
        not_false_eq_true])

/-! ### 4. Double-Hoisted Hybrid BGV and BFV Theorems -/

/-- General four-source tail bound for `bgvDoubleHoistedLinearFailureGame`, guarding `hq` on
`doubleHoistedModDownCount n₁ n₂ ≠ 0` and guarding `hcop` and the secret `ℓ₁` tail `hs` on
`P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0`. -/
theorem succProbability_bgvDoubleHoistedLinearFailureGame_le {m t Q P : ℕ}
    [Fact t.Prime] [NeZero P]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_s B_e : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hcop : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 → Nat.Coprime t P)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_e) +
        doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d B_s * t) < Q)
    (δ_s δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (hs : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 →
      sRLWELaw.toOuterMeasure {s | ¬ ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_e : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant : ∀ i,
      (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (bgvDoubleHoistedLinearFailureGame (Q := Q) (P := P) hm ζ hprim b ℓ n₁ n₂ sRLWELaw inErrLaw
        babyErrLaw giantErrLaw diagPt u
        (fun row col => (M row).mulVec (u row) col)).succProbability ≤
      (if P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0 then δ_s else 0) + δ_in +
        (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) := by
  have : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  obtain ⟨hn1p, hn2p⟩ := hoisted_pos_of_hn hm hn
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bgvDoubleHoistedLinearFailureGame, pmf_norm, decide_eq_true_eq, hn1p, hn2p,
    and_self, ↓reduceIte, add_assoc] using
    toOuterMeasure_hoistedGame_le (q := Q) (Q_ks := Q * P) hm ζ hprim t b ℓ P n₁ n₂ B_ksk B_s B_e
      (decide (P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0)) sRLWELaw inErrLaw
      babyErrLaw giantErrLaw (BGV.encrypt t · · · ((batchEquiv hm ζ hprim).symm u))
      (doubleHoistedHybridBsgsDiag t b ℓ P n₁ n₂ · · diagPt) (BGV.decrypt t)
      (fun row col => (M row).mulVec (u row) col) _ {true} δ_s δ_in δ_baby δ_giant
      (fun h => by
        obtain ⟨hP1, hmd⟩ := decide_eq_true_eq.mp h
        exact hs hP1 hmd)
      hin (fun _ _ => hbaby) (fun _ _ => hgiant)
      (fun s a v bk gk eb eg hs_s hv hbk hbb hgk hgb => funext fun row => funext fun col =>
        bgv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag hm ζ hprim hn
          (fun _ => NeZero.pos P)
          (fun hmd => if hP1 : P = 1 then hP1 ▸ Nat.coprime_one_right t else hcop hP1 hmd) hq s
          (fun hmd hP1 => hs_s (decide_eq_true ⟨hP1, hmd⟩))
          bk eb (hbk hn2p) (fun j k r hj => hbb hn2p j k r hj)
          gk eg (hgk hn1p) (fun i k r hi => hgb hn1p i k r hi) M diagPt hdiag_mod hdiag_bd
          _ _ u (BGV.phase_encrypt t (castPoly s) a v _)
          (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
          (BGV.abs_encrypt_phase_le _ hv) hmargin row col) (by simp)

/-- Sub-Gaussian specialization for `bgvDoubleHoistedLinearFailureGame` using `B_s = 2 ^ m * B_sc`
(no positivity assumption on `σ_*`). -/
theorem succProbability_bgvDoubleHoistedLinearFailureGame_le_of_subgaussian
    {m t Q P : ℕ} [Fact t.Prime] [NeZero P] {Ω_s Ω_in Ω_baby Ω_giant : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_baby] [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [Finite Ω_giant] [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_sc B_e : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hcop : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 → Nat.Coprime t P)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_baby : Fin (n₁ - 1) → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (hsub_baby :
      ∀ j r, HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j r).toMeasure)
    (μ_giant : Fin (n₂ - 1) → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (hsub_giant :
      ∀ i r, HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i r).toMeasure)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_e) +
        doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d (2 ^ m * B_sc) * t) < Q) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bgvDoubleHoistedLinearFailureGame (Q := Q) (P := P) hm ζ hprim b ℓ n₁ n₂
        ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
        ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
        (fun j => (Probability.PMF.pi (μ_baby j)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_baby (ω r))
        (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_giant (ω r))
        diagPt u (fun row col => (M row).mulVec (u row) col)).succProbability ≤
      (if P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0 then tail B_sc σ_s else 0) +
        tail B_e σ_in + ((n₁ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_baby) +
        ((n₂ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_giant) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    succProbability_bgvDoubleHoistedLinearFailureGame_le hm ζ hprim b ℓ n₁ n₂ B_ksk B_d
      (2 ^ m * B_sc) B_e hn hcop hq _ _ _ _ M diagPt hdiag_mod hdiag_bd u hmargin _ _
      (fun _ => _) (fun _ => _)
      (fun hP1 hmd => toOuterMeasure_poly_l1_le μ_s val_s σ_s (hsub_s hP1 hmd))
      (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_e hsub_in)
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_baby j) val_baby σ_baby B_ksk (hsub_baby j))
      (fun i => toOuterMeasure_polyOfCoeffLaw_le (μ_giant i) val_giant σ_giant B_ksk (hsub_giant i))

/-- Exact `= 1` decoding-failure probability for `bgvDoubleHoistedLinearFailureGame` when shifting
`inErrLaw` by `⌊Q / t⌋ • uShift` (`‖uShift‖_∞ ≤ 1`), mapping `u` to
`u' = u - Q • batchEquiv uShift` with `M u' ≠ M u`. -/
theorem succProbability_bgvDoubleHoistedLinearFailureGame_shift_eq_one {m t Q P : ℕ}
    [Fact t.Prime] [NeZero P]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_s B_e : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hcop : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 → Nat.Coprime t P)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (uShift : Negacyclic ℤ (2 ^ m))
    (huShift : ∀ r, |uShift.coeffs r| ≤ 1)
    (hne : (fun row col => (M row).mulVec (fun c => u row c - (Q : ZMod t) *
        batchEquiv hm ζ hprim (castPoly (q := t) uShift) row c) col) ≠
      fun row col => (M row).mulVec (u row) col)
    (hmargin : 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_e + Q % t) +
        doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d B_s * t) < Q)
    (hs : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 →
      sRLWELaw.toOuterMeasure {s | ¬ ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_e : ℤ)} ≤ 0)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0)
    (hgiant : ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (bgvDoubleHoistedLinearFailureGame (Q := Q) (P := P) hm ζ hprim b ℓ n₁ n₂ sRLWELaw
        (inErrLaw.map (· + ((Q / t : ℕ) : ℤ) • uShift)) babyErrLaw giantErrLaw
        diagPt u (fun row col => (M row).mulVec (u row) col)).succProbability = 1 := by
  have : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  obtain ⟨hn1p, hn2p⟩ := hoisted_pos_of_hn hm hn
  let u' := fun row col =>
    u row col - (Q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvDoubleHoistedLinearFailureGame, pmf_norm, PMF.bind_map, Function.comp_def,
    ite_self, mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_hoistedGame_le (q := Q) (Q_ks := Q * P) hm ζ hprim t b ℓ P n₁ n₂ B_ksk B_s B_e
      (decide (P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0)) sRLWELaw inErrLaw
      babyErrLaw giantErrLaw
      (fun s a v => BGV.encrypt t s a (v + ((Q / t : ℕ) : ℤ) • uShift)
        ((batchEquiv hm ζ hprim).symm u))
      (doubleHoistedHybridBsgsDiag t b ℓ P n₁ n₂ · · diagPt) (BGV.decrypt t)
      (fun row col => (M row).mulVec (u' row) col)
      (fun row col => (M row).mulVec (u row) col) {false} 0 0 (fun _ => 0) (fun _ => 0)
      (fun h => by
        obtain ⟨hP1, hmd⟩ := decide_eq_true_eq.mp h
        exact hs hP1 hmd)
      hin (fun _ _ => hbaby) (fun _ _ => hgiant)
      (fun s a v bk gk eb eg hs_s hv hbk hbb hgk hgb => funext fun row => funext fun col => by
        obtain ⟨hph, hmod, hbd⟩ := BGV.phase_encrypt_add_shift (castPoly s) a v uShift hv huShift
          ((batchEquiv hm ζ hprim).symm u)
        have hmu : castPoly (q := t) _ = (batchEquiv hm ζ hprim).symm u' :=
          hmod.trans ((batchEquiv hm ζ hprim).injective (by
            ext r c
            simp only [RingEquiv.apply_symm_apply, map_sub, Pi.sub_apply, u']
            rw [Nat.cast_smul_eq_nsmul (ZMod t), map_nsmul, Pi.smul_apply, Pi.smul_apply,
              nsmul_eq_mul]))
        exact bgv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag hm ζ hprim hn
          (fun _ => NeZero.pos P)
          (fun hmd => if hP1 : P = 1 then hP1 ▸ Nat.coprime_one_right t else hcop hP1 hmd) hq s
          (fun hmd hP1 => hs_s (decide_eq_true ⟨hP1, hmd⟩))
          bk eb (hbk hn2p) (fun j k r hj => hbb hn2p j k r hj)
          gk eg (hgk hn1p) (fun i k r hi => hgb hn1p i k r hi) M diagPt hdiag_mod hdiag_bd
          _ _ u' hph hmu hbd hmargin row col)
      (by
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not]
        exact hne)

/-- General four-source tail bound for `bfvDoubleHoistedLinearFailureGame` (no `Nat.Coprime t P`
hypothesis needed because BFV runs `doubleHoistedHybridBsgsDiag` at plaintext factor `1`),
guarding `hq` on `doubleHoistedModDownCount n₁ n₂ ≠ 0` and the secret `ℓ₁` tail `hs` on
`P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0`. -/
theorem succProbability_bfvDoubleHoistedLinearFailureGame_le {m t Q P : ℕ}
    [Fact t.Prime] [NeZero P]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_s B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d B_s) +
        (Q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < Q)
    (δ_s δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (hs : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 →
      sRLWELaw.toOuterMeasure {s | ¬ ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_v : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant : ∀ i,
      (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (bfvDoubleHoistedLinearFailureGame (Q := Q) (P := P) hm ζ hprim b ℓ n₁ n₂ sRLWELaw inErrLaw
        babyErrLaw giantErrLaw diagPt u
        (fun row col => (M row).mulVec (u row) col)).succProbability ≤
      (if P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0 then δ_s else 0) + δ_in +
        (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) := by
  have : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  obtain ⟨hn1p, hn2p⟩ := hoisted_pos_of_hn hm hn
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bfvDoubleHoistedLinearFailureGame, pmf_norm, decide_eq_true_eq, hn1p, hn2p,
    and_self, ↓reduceIte, add_assoc] using
    toOuterMeasure_hoistedGame_le (q := Q) (Q_ks := Q * P) hm ζ hprim 1 b ℓ P n₁ n₂ B_ksk B_s B_v
      (decide (P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0)) sRLWELaw inErrLaw
      babyErrLaw giantErrLaw (BFV.encrypt t · · · ((batchEquiv hm ζ hprim).symm u))
      (doubleHoistedHybridBsgsDiag 1 b ℓ P n₁ n₂ · · diagPt) (BFV.decrypt t)
      (fun row col => (M row).mulVec (u row) col) _ {true} δ_s δ_in δ_baby δ_giant
      (fun h => by
        obtain ⟨hP1, hmd⟩ := decide_eq_true_eq.mp h
        exact hs hP1 hmd)
      hin (fun _ _ => hbaby) (fun _ _ => hgiant)
      (fun s a v bk gk eb eg hs_s hv hbk hbb hgk hgb => funext fun row => funext fun col =>
        bfv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag hm ζ hprim hn
          (fun _ => NeZero.pos P) hq s (fun hmd hP1 => hs_s (decide_eq_true ⟨hP1, hmd⟩))
          bk eb (fun j hj => by simpa only [Nat.cast_one, one_zsmul] using hbk hn2p j hj)
          (fun j k r hj => hbb hn2p j k r hj)
          gk eg (fun i hi => by simpa only [Nat.cast_one, one_zsmul] using hgk hn1p i hi)
          (fun i k r hi => hgb hn1p i k r hi) M diagPt hdiag_mod hdiag_bd
          _ u v (BFV.phase_encrypt t _ a v _) hv hmargin row col) (by simp)

/-- Sub-Gaussian specialization for `bfvDoubleHoistedLinearFailureGame` using `B_s = 2 ^ m * B_sc`
(no positivity assumption on `σ_*`). -/
theorem succProbability_bfvDoubleHoistedLinearFailureGame_le_of_subgaussian
    {m t Q P : ℕ} [Fact t.Prime] [NeZero P] {Ω_s Ω_in Ω_baby Ω_giant : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_baby] [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [Finite Ω_giant] [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_sc B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_baby : Fin (n₁ - 1) → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (hsub_baby :
      ∀ j r, HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j r).toMeasure)
    (μ_giant : Fin (n₂ - 1) → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (hsub_giant :
      ∀ i r, HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i r).toMeasure)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d (2 ^ m * B_sc)) +
        (Q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < Q) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bfvDoubleHoistedLinearFailureGame (Q := Q) (P := P) hm ζ hprim b ℓ n₁ n₂
        ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
        ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
        (fun j => (Probability.PMF.pi (μ_baby j)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_baby (ω r))
        (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_giant (ω r))
        diagPt u (fun row col => (M row).mulVec (u row) col)).succProbability ≤
      (if P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0 then tail B_sc σ_s else 0) +
        tail B_v σ_in + ((n₁ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_baby) +
        ((n₂ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_giant) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    succProbability_bfvDoubleHoistedLinearFailureGame_le hm ζ hprim b ℓ n₁ n₂ B_ksk B_d
      (2 ^ m * B_sc) B_v hn hq _ _ _ _ M diagPt hdiag_mod hdiag_bd u hmargin _ _
      (fun _ => _) (fun _ => _)
      (fun hP1 hmd => toOuterMeasure_poly_l1_le μ_s val_s σ_s (hsub_s hP1 hmd))
      (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_v hsub_in)
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_baby j) val_baby σ_baby B_ksk (hsub_baby j))
      (fun i => toOuterMeasure_polyOfCoeffLaw_le (μ_giant i) val_giant σ_giant B_ksk (hsub_giant i))

/-- Exact `= 1` decoding-failure probability for `bfvDoubleHoistedLinearFailureGame` under the
`BFV.delta`-scaled input error shift `Δ • (plainLift m' - plainLift m)` when `M u' ≠ M u`. -/
theorem succProbability_bfvDoubleHoistedLinearFailureGame_shift_eq_one {m t Q P : ℕ}
    [Fact t.Prime] [NeZero P]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_s B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hne : (fun row col => (M row).mulVec (u' row) col) ≠
      fun row col => (M row).mulVec (u row) col)
    (hmargin : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d B_s) +
        (Q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < Q)
    (hs : P ≠ 1 → doubleHoistedModDownCount n₁ n₂ ≠ 0 →
      sRLWELaw.toOuterMeasure {s | ¬ ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_v : ℤ)} ≤ 0)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0)
    (hgiant : ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) := (BFV.delta Q t : ℤ) •
      (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
        BFV.plainLift ((batchEquiv hm ζ hprim).symm u))
    (bfvDoubleHoistedLinearFailureGame (Q := Q) (P := P) hm ζ hprim b ℓ n₁ n₂ sRLWELaw
        (inErrLaw.map (shift + ·))
        babyErrLaw giantErrLaw diagPt u
        (fun row col => (M row).mulVec (u row) col)).succProbability = 1 := by
  have : NeZero Q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  obtain ⟨hn1p, hn2p⟩ := hoisted_pos_of_hn hm hn
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bfvDoubleHoistedLinearFailureGame, pmf_norm, PMF.bind_map, Function.comp_def,
    ite_self, mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_hoistedGame_le (Q_ks := Q * P) hm ζ hprim 1 b ℓ P n₁ n₂ B_ksk B_s B_v
      (decide (P ≠ 1 ∧ doubleHoistedModDownCount n₁ n₂ ≠ 0)) sRLWELaw inErrLaw
      babyErrLaw giantErrLaw
      (fun s a v => BFV.encrypt t s a ((BFV.delta Q t : ℤ) •
        (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
          BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + v) ((batchEquiv hm ζ hprim).symm u))
      (doubleHoistedHybridBsgsDiag 1 b ℓ P n₁ n₂ · · diagPt) (BFV.decrypt t)
      (fun row col => (M row).mulVec (u' row) col)
      (fun row col => (M row).mulVec (u row) col) {false} 0 0 (fun _ => 0) (fun _ => 0)
      (fun h => by
        obtain ⟨hP1, hmd⟩ := decide_eq_true_eq.mp h
        exact hs hP1 hmd)
      hin (fun _ _ => hbaby) (fun _ _ => hgiant)
      (fun s a v bk gk eb eg hs_s hv hbk hbb hgk hgb => funext fun row => funext fun col => by
        have henc : BFV.encrypt t (castPoly s) a ((BFV.delta Q t : ℤ) •
            (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
              BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + v)
            ((batchEquiv hm ζ hprim).symm u) =
            BFV.encrypt t (castPoly s) a v ((batchEquiv hm ζ hprim).symm u') := by
          simp only [BFV.encrypt]
          congr 3
          rw [smul_sub]
          abel
        rw [henc]
        exact bfv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag hm ζ hprim hn
          (fun _ => NeZero.pos P) hq s (fun hmd hP1 => hs_s (decide_eq_true ⟨hP1, hmd⟩))
          bk eb (fun j hj => by simpa only [Nat.cast_one, one_zsmul] using hbk hn2p j hj)
          (fun j k r hj => hbb hn2p j k r hj)
          gk eg (fun i hi => by simpa only [Nat.cast_one, one_zsmul] using hgk hn1p i hi)
          (fun i k r hi => hgb hn1p i k r hi) M diagPt hdiag_mod hdiag_bd
          _ u' v (BFV.phase_encrypt t _ a v _) hv hmargin row col)
      (by simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hne,
        not_false_eq_true])

/-! ### 5. Non-Degenerate and Boundary Closed Witnesses -/

private def witHoistCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witHoistPolyLaw (m : ℕ) : PMF (Negacyclic ℤ (2 ^ m)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ m) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => witHoistCoin (ω r)

private def witHoistMat : Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 17) := fun _ r c =>
  if c.val = (r.val + 1) % 4 then 1
  else if c.val = (r.val + 2) % 4 then 1
  else if c.val = (r.val + 3) % 4 then -1
  else 0

private def witHoistDiag : Fin 2 → Fin 2 → Negacyclic ℤ 8 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => -1
  | _, _ => 0

private def witHoistU : Fin 2 → Fin 4 → ZMod 17 := ![![2, 5, 1, 3], ![1, 4, 0, 2]]

private def witHoistU' : Fin 2 → Fin 4 → ZMod 17 := ![![3, 5, 1, 3], ![1, 4, 0, 2]]

private theorem witHoistDiag_mod (_ : Fact (Nat.Prime 17))
    (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)) :
    ∀ i j : Fin 2,
      castPoly (q := 17) (witHoistDiag i j) =
        diagPoly (m := 3) (by decide) (3 : ZMod 17) hprim 2 i.val j.val witHoistMat := by
  intro i j
  apply (batchEquiv (m := 3) (by decide) (3 : ZMod 17) hprim).injective
  ext row col
  fin_cases i <;> fin_cases j <;> fin_cases col <;>
    simp [diagPoly, witHoistDiag, witHoistMat, rotCol_val]

private theorem witHoistDiag_bd (i j : Fin 2) (idx : Fin 8) :
    |(witHoistDiag i j).coeffs idx| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> by_cases h : idx.val = 0 <;> simp [witHoistDiag, h]

private theorem witHoist_tail_le :
    Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) ≤ Real.toNNReal (1 / 16384) := by
  refine Real.toNNReal_le_toNNReal ?_
  have hexp : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 :=
    Real.exp_le_half_pow 18 (by norm_num)
  norm_num at hexp ⊢
  linarith

private theorem witHoist_coin_tail_zero (m B : ℕ) (hB : 1 ≤ B) :
    (witHoistPolyLaw m).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  rw [witHoistPolyLaw, PMF.mem_support_map_iff] at he
  obtain ⟨ω, _, rfl⟩ := he
  exact hbad fun r => by
    dsimp only [witHoistCoin, Negacyclic.coeffs_ofCoeffs]
    cases ω r
    · norm_num
      exact_mod_cast hB
    · norm_num
      exact_mod_cast hB

private theorem witHoist_coin_l1_zero :
    (witHoistPolyLaw 3).toOuterMeasure {s | ¬ ∑ r : Fin (2 ^ 3), |s.coeffs r| ≤ (40 : ℤ)} ≤ 0 := by
  refine (MeasureTheory.OuterMeasure.mono _
    (s₁ := {s : Negacyclic ℤ (2 ^ 3) | ¬ ∑ r : Fin (2 ^ 3), |s.coeffs r| ≤ (40 : ℤ)})
    (s₂ := {s : Negacyclic ℤ (2 ^ 3) | ¬ ∀ r : Fin (2 ^ 3), |s.coeffs r| ≤ (5 : ℤ)})
    fun s hs hall => hs ?_).trans (witHoist_coin_tail_zero 3 5 (by decide))
  exact (Finset.sum_le_sum fun r _ => hall r).trans_eq (by decide)

-- W1a-1: Closed `< 1` sub-Gaussian witnesses for single-hoisted BGV and BFV (`σ = 1`, fair `±1`
-- coins, `m = 3`, `n₁ = n₂ = 2`, `t = 17`, `ζ = 3`, `q = 2 ^ 28`, `b = 4`, `ℓ = 7`,
-- `B_e = B_ksk = 5`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let law := witHoistPolyLaw 3
    let exp := fun row col => (witHoistMat row).mulVec (witHoistU row) col
    (bgvHoistedLinearFailureGame (m := 3) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2
      law law (fun _ => law) (fun _ => law) witHoistDiag witHoistU exp).succProbability < 1 ∧
    (bfvHoistedLinearFailureGame (m := 3) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2
      law law (fun _ => law) (fun _ => law) witHoistDiag witHoistU exp).succProbability < 1 := by
  let hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim law exp
  have hc : (Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ) ≤ 1 / 16384 := by
    simpa only [Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 16384)] using
      NNReal.coe_le_coe.mpr witHoist_tail_le
  have hsub : ∀ r : Fin (2 ^ 3),
      HasSubgaussianMGF (fun x => (witHoistCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hmod := witHoistDiag_mod hp17 hprim
  have hms : 2 * (2 * 2 * 2 ^ 3 * 1 * (17 / 2 + 17 * 5) +
      bsgsKsFactor (2 ^ 3) 2 2 1 * (7 * 2 ^ 3 * (2 ^ 4 - 1) * 5) * 17) < 2 ^ 28 := by
    unfold bsgsKsFactor
    decide
  have hmf : 2 * (17 * (2 * 2 * 2 ^ 3 * 1 * 5 +
      bsgsKsFactor (2 ^ 3) 2 2 1 * (7 * 2 ^ 3 * (2 ^ 4 - 1) * 5)) +
      (2 ^ 28 % 17) * (2 * 2 * 2 ^ 3 * 1 * (17 - 1))) < 2 ^ 28 := by
    unfold bsgsKsFactor
    decide
  have hlt (x : ℝ≥0) (hx : (x : ℝ) < 1) : x < 1 := by exact_mod_cast hx
  refine ⟨?_, ?_⟩
  · have h := succProbability_bgvHoistedLinearFailureGame_le_of_subgaussian
      (m := 3) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2 5 1 5 (by decide) (fun _ => by decide)
      law _ witHoistCoin 1 hsub (fun _ _ => _) witHoistCoin 1 (fun _ => hsub)
      (fun _ _ => _) witHoistCoin 1 (fun _ => hsub) witHoistMat witHoistDiag hmod witHoistDiag_bd
      witHoistU hms
    exact lt_of_le_of_lt h (hlt _ (by push_cast
                                      linarith))
  · have h := succProbability_bfvHoistedLinearFailureGame_le_of_subgaussian
      (m := 3) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2 5 1 5 (by decide) (fun _ => by decide)
      law _ witHoistCoin 1 hsub (fun _ _ => _) witHoistCoin 1 (fun _ => hsub)
      (fun _ _ => _) witHoistCoin 1 (fun _ => hsub) witHoistMat witHoistDiag hmod witHoistDiag_bd
      witHoistU hmf
    exact lt_of_le_of_lt h (hlt _ (by push_cast
                                      linarith))

-- W1a-2: Closed `< 1` sub-Gaussian witnesses for double-hoisted BGV and BFV (`σ = 1`, fair `±1`
-- coins, `m = 3`, `n₁ = n₂ = 2`, `t = 17`, `ζ = 3`, `Q = 2 ^ 28`, `P = 11`, `b = 4`, `ℓ = 7`,
-- `B_e = B_ksk = B_sc = 5`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let law := witHoistPolyLaw 3
    let exp := fun row col => (witHoistMat row).mulVec (witHoistU row) col
    (bgvDoubleHoistedLinearFailureGame (m := 3) (Q := 2 ^ 28) (P := 11) (by decide) 3 hprim 4 7 2 2
      law law (fun _ => law) (fun _ => law) witHoistDiag witHoistU exp).succProbability < 1 ∧
    (bfvDoubleHoistedLinearFailureGame (m := 3) (Q := 2 ^ 28) (P := 11) (by decide) 3 hprim 4 7 2 2
      law law (fun _ => law) (fun _ => law) witHoistDiag witHoistU exp).succProbability < 1 := by
  let hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim law exp
  have hc : (Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ) ≤ 1 / 16384 := by
    simpa only [Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 16384)] using
      NNReal.coe_le_coe.mpr witHoist_tail_le
  have hsub : ∀ r : Fin (2 ^ 3),
      HasSubgaussianMGF (fun x => (witHoistCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hmod := witHoistDiag_mod hp17 hprim
  have hmd_g : 2 * (2 * 2 * 2 ^ 3 * 1 * (17 / 2 + 17 * 5) +
      doubleHoistedNoiseBound (2 ^ 3) 2 2 4 7 11 5 1 (2 ^ 3 * 5) * 17) < 2 ^ 28 := by
    unfold doubleHoistedNoiseBound bsgsKsFactor doubleHoistedModDownCount
    decide
  have hmd_f : 2 * (17 * (2 * 2 * 2 ^ 3 * 1 * 5 +
      doubleHoistedNoiseBound (2 ^ 3) 2 2 4 7 11 5 1 (2 ^ 3 * 5)) +
      (2 ^ 28 % 17) * (2 * 2 * 2 ^ 3 * 1 * (17 - 1))) < 2 ^ 28 := by
    unfold doubleHoistedNoiseBound bsgsKsFactor doubleHoistedModDownCount
    decide
  have hlt (x : ℝ≥0) (hx : (x : ℝ) < 1) : x < 1 := by exact_mod_cast hx
  refine ⟨?_, ?_⟩
  · have h := succProbability_bgvDoubleHoistedLinearFailureGame_le_of_subgaussian
      (m := 3) (Q := 2 ^ 28) (P := 11) (by decide) 3 hprim 4 7 2 2 5 1 5 5 (by decide)
      (fun _ _ => by decide) (fun _ => by decide) _ witHoistCoin 1 (fun _ _ => hsub)
      _ witHoistCoin 1 hsub (fun _ _ => _) witHoistCoin 1 (fun _ => hsub)
      (fun _ _ => _) witHoistCoin 1 (fun _ => hsub) witHoistMat witHoistDiag hmod witHoistDiag_bd
      witHoistU hmd_g
    dsimp only at h
    simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true,
      show doubleHoistedModDownCount 2 2 ≠ 0 by decide, and_self, ↓reduceIte] at h
    exact lt_of_le_of_lt h (hlt _ (by push_cast
                                      linarith))
  · have h := succProbability_bfvDoubleHoistedLinearFailureGame_le_of_subgaussian
      (m := 3) (Q := 2 ^ 28) (P := 11) (by decide) 3 hprim 4 7 2 2 5 1 5 5 (by decide)
      (fun _ => by decide) _ witHoistCoin 1 (fun _ _ => hsub)
      _ witHoistCoin 1 hsub (fun _ _ => _) witHoistCoin 1 (fun _ => hsub)
      (fun _ _ => _) witHoistCoin 1 (fun _ => hsub) witHoistMat witHoistDiag hmod witHoistDiag_bd
      witHoistU hmd_f
    dsimp only at h
    simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true,
      show doubleHoistedModDownCount 2 2 ≠ 0 by decide, and_self, ↓reduceIte] at h
    exact lt_of_le_of_lt h (hlt _ (by push_cast
                                      linarith))

-- W1b: Closed exact `= 1` noise-shift failure witnesses for all four games (`m = 3`, `n₁ = n₂ = 2`,
-- `q = Q = 2 ^ 28`, `P = 11`, `t = 17`, `b = 4`, `ℓ = 7`, fair `±1` coin base errors).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let law := witHoistPolyLaw 3
    let exp := fun row col => (witHoistMat row).mulVec (witHoistU row) col
    let bfvShift : Negacyclic ℤ (2 ^ 3) := (BFV.delta (2 ^ 28) 17 : ℤ) •
      (BFV.plainLift ((batchEquiv (by decide) 3 hprim).symm witHoistU') -
        BFV.plainLift ((batchEquiv (by decide) 3 hprim).symm witHoistU))
    (bgvHoistedLinearFailureGame (m := 3) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2
      law (law.map (· + ((2 ^ 28 / 17 : ℕ) : ℤ) • 1)) (fun _ => law) (fun _ => law)
      witHoistDiag witHoistU exp).succProbability = 1 ∧
    (bfvHoistedLinearFailureGame (m := 3) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2
      law (law.map (bfvShift + ·)) (fun _ => law) (fun _ => law)
      witHoistDiag witHoistU exp).succProbability = 1 ∧
    (bgvDoubleHoistedLinearFailureGame (m := 3) (Q := 2 ^ 28) (P := 11) (by decide) 3 hprim 4 7 2 2
      law (law.map (· + ((2 ^ 28 / 17 : ℕ) : ℤ) • 1)) (fun _ => law) (fun _ => law)
      witHoistDiag witHoistU exp).succProbability = 1 ∧
    (bfvDoubleHoistedLinearFailureGame (m := 3) (Q := 2 ^ 28) (P := 11) (by decide) 3 hprim 4 7 2 2
      law (law.map (bfvShift + ·)) (fun _ => law) (fun _ => law)
      witHoistDiag witHoistU exp).succProbability = 1 := by
  let hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim law exp bfvShift
  have hmod := witHoistDiag_mod hp17 hprim
  have hbgv_ne :
      let u' := fun row col => witHoistU row col -
        ((2 ^ 28 : ℕ) : ZMod 17) * batchEquiv (m := 3) (by decide) 3 hprim
          (castPoly (q := 17) (1 : Negacyclic ℤ 8)) row col
      (fun row col => (witHoistMat row).mulVec (u' row) col) ≠ exp := by
    intro u' heq
    have h0 := congrFun (congrFun heq 0) 0
    simp only [u', exp, map_one, Pi.one_apply] at h0
    revert h0
    decide
  have hbfv_ne : (fun row col => (witHoistMat row).mulVec (witHoistU' row) col) ≠ exp := by
    decide
  have htz := witHoist_coin_tail_zero 3 5 (by decide)
  have hms_g : 2 * (2 * 2 * 2 ^ 3 * 1 * (17 / 2 + 17 * 5 + 2 ^ 28 % 17) +
      bsgsKsFactor (2 ^ 3) 2 2 1 * (7 * 2 ^ 3 * (2 ^ 4 - 1) * 5) * 17) < 2 ^ 28 := by
    unfold bsgsKsFactor
    decide
  have hms_f : 2 * (17 * (2 * 2 * 2 ^ 3 * 1 * 5 +
      bsgsKsFactor (2 ^ 3) 2 2 1 * (7 * 2 ^ 3 * (2 ^ 4 - 1) * 5)) +
      (2 ^ 28 % 17) * (2 * 2 * 2 ^ 3 * 1 * (17 - 1))) < 2 ^ 28 := by
    unfold bsgsKsFactor
    decide
  have hmd_g : 2 * (2 * 2 * 2 ^ 3 * 1 * (17 / 2 + 17 * 5 + 2 ^ 28 % 17) +
      doubleHoistedNoiseBound (2 ^ 3) 2 2 4 7 11 5 1 40 * 17) < 2 ^ 28 := by
    unfold doubleHoistedNoiseBound bsgsKsFactor doubleHoistedModDownCount
    decide
  have hmd_f : 2 * (17 * (2 * 2 * 2 ^ 3 * 1 * 5 +
      doubleHoistedNoiseBound (2 ^ 3) 2 2 4 7 11 5 1 40) +
      (2 ^ 28 % 17) * (2 * 2 * 2 ^ 3 * 1 * (17 - 1))) < 2 ^ 28 := by
    unfold doubleHoistedNoiseBound bsgsKsFactor doubleHoistedModDownCount
    decide
  exact ⟨succProbability_bgvHoistedLinearFailureGame_shift_eq_one (m := 3) (q := 2 ^ 28)
      (by decide) 3 hprim 4 7 2 2 5 1 5 (by decide) (fun _ => by decide) law law _ _
      witHoistMat witHoistDiag hmod witHoistDiag_bd witHoistU 1 Negacyclic.abs_one_coeffs_le
      hbgv_ne hms_g htz (fun _ => htz) (fun _ => htz),
    succProbability_bfvHoistedLinearFailureGame_shift_eq_one (m := 3) (q := 2 ^ 28)
      (by decide) 3 hprim 4 7 2 2 5 1 5 (by decide) (fun _ => by decide) law law _ _
      witHoistMat witHoistDiag hmod witHoistDiag_bd witHoistU witHoistU' hbfv_ne
      hms_f htz (fun _ => htz) (fun _ => htz),
    succProbability_bgvDoubleHoistedLinearFailureGame_shift_eq_one (m := 3) (Q := 2 ^ 28) (P := 11)
      (by decide) 3 hprim 4 7 2 2 5 1 40 5 (by decide) (fun _ _ => by decide) (fun _ => by decide)
      law law _ _ witHoistMat witHoistDiag hmod witHoistDiag_bd witHoistU 1
      Negacyclic.abs_one_coeffs_le hbgv_ne hmd_g
      (fun _ _ => witHoist_coin_l1_zero) htz (fun _ => htz) (fun _ => htz),
    succProbability_bfvDoubleHoistedLinearFailureGame_shift_eq_one (m := 3) (Q := 2 ^ 28) (P := 11)
      (by decide) 3 hprim 4 7 2 2 5 1 40 5 (by decide) (fun _ => by decide) law law _ _
      witHoistMat witHoistDiag hmod witHoistDiag_bd witHoistU witHoistU' hbfv_ne hmd_f
      (fun _ _ => witHoist_coin_l1_zero) htz (fun _ => htz) (fun _ => htz)⟩

-- W2: Closed boundary witnesses at `m = 1, d = 2, n₁ = 1, n₂ = 1, t = 17, ζ = 4` (zero active
-- keys, `P = 1` zero `ModDown` secret tail, `P = 11` with `doubleHoistedModDownCount 1 1 = 0`),
-- plus `n₁ = 0, n₂ = 2` and `n₁ = 2, n₂ = 0` in `toOuterMeasure_hoistedBsgsKeyLaw_bind_le`, all
-- with live nonzero `δ = 1` dropping out cleanly to `≤ 0`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (4 : ZMod 17) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let law := witHoistPolyLaw 1
    let M1 : Fin 2 → Matrix (Fin 1) (Fin 1) (ZMod 17) := fun _ _ _ => 1
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ 2 := fun _ _ => 1
    let u1 : Fin 2 → Fin 1 → ZMod 17 := fun _ _ => 1
    let exp1 := fun row col => (M1 row).mulVec (u1 row) col
    doubleHoistedModDownCount 1 1 = 0 ∧
    (bgvDoubleHoistedLinearFailureGame (m := 1) (Q := 2 ^ 10) (P := 1) (by decide) 4 hprim 0 0 1 1
      law law (fun j => Fin.elim0 j) (fun i => Fin.elim0 i) d1 u1 exp1).succProbability ≤ 0 ∧
    (bfvDoubleHoistedLinearFailureGame (m := 1) (Q := 2 ^ 10) (P := 11) (by decide) 4 hprim 0 0 1 1
      law law (fun j => Fin.elim0 j) (fun i => Fin.elim0 i) d1 u1 exp1).succProbability ≤ 0 ∧
    ((hoistedBsgsKeyLaw (m := 1) (Q_ks := 1) 1 0 1 1 0 2 0
      (fun j => Fin.elim0 j) (fun _ => law)).bind (fun _ => PMF.pure false)).toOuterMeasure
        {true} ≤ 0 ∧
    ((hoistedBsgsKeyLaw (m := 1) (Q_ks := 1) 1 0 1 1 2 0 0
      (fun _ => law) (fun i => Fin.elim0 i)).bind (fun _ => PMF.pure false)).toOuterMeasure
        {true} ≤ 0 := by
  let hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim law M1 d1 u1 exp1
  have hd_mod : ∀ i j : Fin 1,
      castPoly (q := 17) (d1 i j) = diagPoly (m := 1) (by decide) (4 : ZMod 17) hprim 1
        i.val j.val M1 := fun i j => by
    apply (batchEquiv (m := 1) (by decide) (4 : ZMod 17) hprim).injective
    ext row col
    fin_cases i
    fin_cases j
    fin_cases col
    simp [d1, M1, diagPoly]
  have hd_bd : ∀ i j idx, |(d1 i j).coeffs idx| ≤ 1 := fun _ _ => Negacyclic.abs_one_coeffs_le
  have hz : ∀ f : Fin (1 - 1) → ℝ≥0, ∑ j, f j = 0 :=
    fun _ => Finset.sum_eq_zero fun j _ => j.elim0
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · have h := succProbability_bgvDoubleHoistedLinearFailureGame_le (m := 1) (Q := 2 ^ 10) (P := 1)
      (by decide) 4 hprim 0 0 1 1 0 1 0 1 (by decide) (fun h => absurd rfl h)
      (fun h => absurd (by decide) h) law law (fun j => Fin.elim0 j) (fun i => Fin.elim0 i)
      M1 d1 hd_mod hd_bd u1 (by decide) 1 0 (fun j => Fin.elim0 j) (fun i => Fin.elim0 i)
      (fun h => absurd rfl h) (witHoist_coin_tail_zero 1 1 (by decide))
      (fun j => Fin.elim0 j) (fun i => Fin.elim0 i)
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hz, add_zero] at h
    dsimp only [exp1]
    exact h
  · have h := succProbability_bfvDoubleHoistedLinearFailureGame_le (m := 1) (Q := 2 ^ 10) (P := 11)
      (by decide) 4 hprim 0 0 1 1 0 1 0 1 (by decide) (fun h => absurd (by decide) h)
      law law (fun j => Fin.elim0 j) (fun i => Fin.elim0 i) M1 d1 hd_mod hd_bd u1 (by decide) 1 0
      (fun j => Fin.elim0 j) (fun i => Fin.elim0 i) (fun _ h => absurd (by decide) h)
      (witHoist_coin_tail_zero 1 1 (by decide)) (fun j => Fin.elim0 j) (fun i => Fin.elim0 i)
    simp only [show doubleHoistedModDownCount 1 1 = 0 by decide, ne_eq, not_true_eq_false,
      and_false, ↓reduceIte, hz, add_zero] at h
    dsimp only [exp1]
    exact h
  · simpa only [lt_self_iff_false, false_and, ↓reduceIte, add_zero, ENNReal.coe_zero] using
      toOuterMeasure_hoistedBsgsKeyLaw_bind_le (m := 1) (Q_ks := 1) 1 0 1 1 0 2 0 0
        (fun j => Fin.elim0 j) (fun _ => law) (fun j => Fin.elim0 j) (fun _ => 1)
        (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) {true}
        (fun _ => PMF.pure false) (errRest := 0) (fun _ _ _ _ => by simp)
  · simpa only [lt_self_iff_false, and_false, ↓reduceIte, add_zero, ENNReal.coe_zero] using
      toOuterMeasure_hoistedBsgsKeyLaw_bind_le (m := 1) (Q_ks := 1) 1 0 1 1 2 0 0 0
        (fun _ => law) (fun i => Fin.elim0 i) (fun _ => 1) (fun i => Fin.elim0 i)
        (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega)) {true}
        (fun _ => PMF.pure false) (errRest := 0) (fun _ _ _ _ => by simp)

end Cslib.Crypto.RLWE.SlotBatching
