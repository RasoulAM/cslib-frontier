/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.PSI
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Failure Analysis for Batched Packed BGV and BFV PSI

Extends `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/PSI.lean` with probabilistic
membership-decision failure games, guarded tail union bounds, independent sub-Gaussian coefficient
specializations, and exact `= 1` true-target noise-shift failure theorems for both single-chunk and
partitioned `α`-chunk packed private set intersection (PSI) over CRT-packed BGV (`c = t`) and BFV
(`c = 1`) ciphertexts (background: [BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012],
[GentryHaleviSmart2012], [Hoeffding1963], [SmartVercauteren2014], [Vershynin2018]):

1. **Single-chunk packed PSI (`slotPSIBGVFailureGame`, `slotPSIBFVFailureGame`):** sample secret
   `s ← sRLWELaw` (arbitrary over `Negacyclic (ZMod q) (2 ^ m)` for BGV; bounded over
   `Negacyclic ℤ (2 ^ m)` for BFV), a `c`-scaled relinearization key `rlk` conditionally when
   `k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r)` via `RLWE.kskLaw`, a uniform mask `a`, and query error
   `e ← inErrLaw`; evaluate `slotPSIBGV`/`slotPSIBFV`; decrypt; and output `true` iff any slot's
   zero test disagrees with `u row col ∈ bins row col`.
2. **Partitioned `α`-chunk packed PSI (`slotPSIPartitionedBGVFailureGame`,
   `slotPSIPartitionedBFVFailureGame`):** evaluate `slotPSIPartitionedBGV`/`slotPSIPartitionedBFV`
   using the same single conditional relinearization key and output `true` iff any slot's
   existential zero test disagrees with `∃ c : Fin α, u row col ∈ chunks c row col`.
3. **Guarded tail union bounds, sub-Gaussian specializations, and exact `= 1` shift failure:**
   reuse `KeySwitch.Noise.toOuterMeasure_scaledKskLaw_bind_le` and
   `RLWE.toOuterMeasure_polyOfCoeffLaw_le` directly (zero rotation keys are sampled or charged).
   Exact `= 1` theorems shift the encrypted query error via `BGV.phase_encrypt_add_shift` or
   `BFV.phase_encrypt_add_shift` to flip membership against the true predicate.

## Scope

* Reuses `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/PSI.lean`,
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean`, and
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`. No computational hardness reduction,
  multi-query privacy analysis, hashing-load analysis, or asymptotic runtime claim is proved.
* **Key and boundary guards:** single-chunk `_le`, `_le_of_subgaussian`, and all four
  `_shift_eq_one` theorems derive `NeZero q` directly from their unconditional `hdec` premise
  (keeping `[NeZero q]` on the four game definitions and on the four partitioned `_le*` theorems
  whose `hdec` is guarded on `α ≠ 0 →`). Key-switching hypotheses (`hq_decomp`, `hrlk`/`hsub_rlk`,
  and BFV `hs`/`hsub_s`) are guarded on `k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →`; query-error
  hypotheses (`hin`/`hsub_in`) are guarded on `1 < k * r →`; partitioned `_le*` theorems guard all
  nontrivial premises on `α ≠ 0 →` and collapse to `0` at `α = 0`.
* **Shift-failure divisibility:** all four `_shift_eq_one` theorems impose no divisibility
  assumption on `q`; for BGV, `hne` forces `¬ t ∣ q`.
* **Total-division convention:** sub-Gaussian specializations impose no positivity hypothesis on
  `σ_* : ℝ≥0`; at `σ = 0`, Lean's division-by-zero convention yields
  `2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 2`, giving a valid trivial upper bound.
* **Witnesses:** `W1a` gives closed `0`-binder `σ = 1` fair-coin `< 1` witnesses for all four
  games (`m = 2, t = 17, ζ = 2, k = 2, r = 2, α = 2, q = 2 ^ 48, q % 17 = 1, B = 6`); `W1b` gives
  closed `= 1` true-target noise-shift failure witnesses for all four games (`q % 17 = 1`, shifting
  query slot `(0, 0)` from member `7` to non-member `6`); `W2` checks `α = 0` (collapsing to `≤ 0`
  with constant-one tails), `k = 2, r = 1` (skipping `rlk` with `δ_rlk = 1`), and `k = 1, r = 1`
  (dropping both `δ_in = 1` and `δ_rlk = 1`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.slotPSIBGVFailureGame`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIBFVFailureGame`: single-chunk membership-decision failure
  games for `slotPSIBGV` and `slotPSIBFV`.
* `Cslib.Crypto.RLWE.SlotBatching.slotPSIPartitionedBGVFailureGame`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIPartitionedBFVFailureGame`: partitioned `α`-chunk
  membership-decision failure games for `slotPSIPartitionedBGV` and `slotPSIPartitionedBFV`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIBGVFailureGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIBGVFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIBGVFailureGame_shift_eq_one`: single-chunk
  BGV failure bound, sub-Gaussian specialization, and exact `= 1` shift failure.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIBFVFailureGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIBFVFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIBFVFailureGame_shift_eq_one`: single-chunk
  BFV failure bound, sub-Gaussian specialization, and exact `= 1` shift failure.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIPartitionedBGVFailureGame_le`,
  `succProbability_slotPSIPartitionedBGVFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIPartitionedBGVFailureGame_shift_eq_one`:
  partitioned `α`-chunk BGV failure bound, sub-Gaussian specialization, and exact `= 1` shift
  failure.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIPartitionedBFVFailureGame_le`,
  `succProbability_slotPSIPartitionedBFVFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_slotPSIPartitionedBFVFailureGame_shift_eq_one`:
  partitioned `α`-chunk BFV failure bound, sub-Gaussian specialization, and exact `= 1` shift
  failure.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Membership-Decision Failure Games and Shared Peeling Helper -/

/-- Probabilistic membership-decision failure game for single-chunk packed BGV PSI (`slotPSIBGV`):
samples `s ← sRLWELaw`, a `t`-scaled relinearization key when `k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r)`,
a uniform mask `a`, and query error `e ← inErrLaw`, then outputs `true` iff any slot's decrypted
zero test disagrees with `u row col ∈ bins row col`. -/
@[expose] noncomputable def slotPSIBGVFailureGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ k r : ℕ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let rlk ← if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e ← inErrLaw
  let ct := BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)
  let dec :=
    batchEquiv hm ζ hprim (BGV.decrypt t s (slotPSIBGV hm ζ hprim b ℓ rlk k r masks bins ct))
  pure (decide (∃ row col, decide (dec row col = 0) ≠ decide (u row col ∈ bins row col)))

/-- Probabilistic membership-decision failure game for single-chunk packed BFV PSI (`slotPSIBFV`):
samples integer secret `s ← sRLWELaw`, an unscaled relinearization key when
`k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r)`, a uniform mask `a`, and query error `e ← inErrLaw`, then outputs
`true` iff any slot's decrypted zero test disagrees with `u row col ∈ bins row col`. -/
@[expose] noncomputable def slotPSIBFVFailureGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ k r : ℕ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (sRLWELaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let rlk ← if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((1 : ℤ) • e))
        (castPoly s) (castPoly s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e ← inErrLaw
  let ct := BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)
  let dec := batchEquiv hm ζ hprim
    (BFV.decrypt t (castPoly s) (slotPSIBFV hm ζ hprim b ℓ rlk k r masks bins ct))
  pure (decide (∃ row col, decide (dec row col = 0) ≠ decide (u row col ∈ bins row col)))

/-- Probabilistic membership-decision failure game for partitioned `α`-chunk packed BGV PSI
(`slotPSIPartitionedBGV`): checks whether any slot's existential zero test across `α` chunks
disagrees with `∃ c : Fin α, u row col ∈ chunks c row col`. -/
@[expose] noncomputable def slotPSIPartitionedBGVFailureGame {m t q α : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ k r : ℕ)
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let rlk ← if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e ← inErrLaw
  let ct := BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)
  let out := slotPSIPartitionedBGV hm ζ hprim b ℓ rlk k r masks chunks ct
  pure (decide (∃ row col,
    decide (∃ c : Fin α, batchEquiv hm ζ hprim (BGV.decrypt t s (out[c.val])) row col = 0) ≠
    decide (∃ c : Fin α, u row col ∈ chunks c row col)))

/-- Probabilistic membership-decision failure game for partitioned `α`-chunk packed BFV PSI
(`slotPSIPartitionedBFV`): checks whether any slot's existential zero test across `α` chunks
disagrees with `∃ c : Fin α, u row col ∈ chunks c row col`. -/
@[expose] noncomputable def slotPSIPartitionedBFVFailureGame {m t q α : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ k r : ℕ)
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (sRLWELaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let rlk ← if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((1 : ℤ) • e))
        (castPoly s) (castPoly s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e ← inErrLaw
  let ct := BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)
  let out := slotPSIPartitionedBFV hm ζ hprim b ℓ rlk k r masks chunks ct
  pure (decide (∃ row col,
    decide (∃ c : Fin α,
      batchEquiv hm ζ hprim (BFV.decrypt t (castPoly s) (out[c.val])) row col = 0) ≠
    decide (∃ c : Fin α, u row col ∈ chunks c row col)))

private theorem toOuterMeasure_psiGame_le {γ : Type} {m q : ℕ} [NeZero q]
    (b ℓ c k r B_in B_ksk : ℕ)
    (sRLWELaw : PMF γ) (sOf : γ → Negacyclic (ZMod q) (2 ^ m)) (P_s : γ → Prop)
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (δ_s δ_in δ_ksk : ℝ≥0)
    (hs : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → sRLWELaw.toOuterMeasure {s | ¬ P_s s} ≤ δ_s)
    (hin : 1 < k * r → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (outOf : γ → KeySwitchKey (2 ^ m) q ℓ → Negacyclic (ZMod q) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → Bool)
    (ev : Set Bool)
    (hgood : ∀ s rlk a e,
      (k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → P_s s) →
      (k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∃ e_r : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (sOf s) (sOf s ^ 2) rlk (fun j => (c : ℤ) • e_r j) ∧
        ∀ j i, |(e_r j).coeffs i| ≤ (B_ksk : ℤ)) →
      (1 < k * r → ∀ i, |e.coeffs i| ≤ (B_in : ℤ)) →
      outOf s rlk a e ∉ ev) :
    (do
      let s ← sRLWELaw
      let rlk ← if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then
          kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((c : ℤ) • e))
            (sOf s) (sOf s ^ 2)
        else PMF.pure (⟨fun _ => ⟨0, 0⟩⟩ : KeySwitchKey (2 ^ m) q ℓ)
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let e ← inErrLaw
      pure (outOf s rlk a e)).toOuterMeasure ev ≤
      (((if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then δ_s + (ℓ : ℝ≥0) * δ_ksk else 0) +
        if 1 < k * r then δ_in else 0 : ℝ≥0) : ℝ≥0∞) := by
  have hinner (s : γ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
      (hPs : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → P_s s)
      (hr : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∃ e_r : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (sOf s) (sOf s ^ 2) rlk (fun j => (c : ℤ) • e_r j) ∧
        ∀ j i, |(e_r j).coeffs i| ≤ (B_ksk : ℤ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        inErrLaw.bind fun e => PMF.pure (outOf s rlk a e)).toOuterMeasure ev ≤
        ((if 1 < k * r then δ_in else 0 : ℝ≥0) : ℝ≥0∞) := by
    by_cases hkr : 1 < k * r
    · rw [ite_eq_left hkr, show (fun a => inErrLaw.bind fun e => PMF.pure (outOf s rlk a e)) =
          fun a => inErrLaw.map fun e => outOf s rlk a e from
        funext fun a => PMF.bind_pure_comp _ inErrLaw]
      exact toOuterMeasure_encMap_le inErrLaw ev (hin hkr) (outOf s rlk)
        fun a e he => hgood s rlk a e hPs hr fun _ => he
    · rw [ite_eq_right hkr, ENNReal.coe_zero]
      exact PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        PMF.toOuterMeasure_bind_le _ _ _ fun e => by
          rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (hgood s rlk a e hPs hr
            fun h => (hkr h).elim)]
  by_cases hact : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r)
  · rw [ite_eq_left hact]
    simp only [pmf_norm, ite_eq_left hact, ENNReal.coe_add]
    refine (PMF.toOuterMeasure_bind_le_add sRLWELaw _ {s | ¬ P_s s} ev
      (((ℓ : ℝ≥0) * δ_ksk + if 1 < k * r then δ_in else 0 : ℝ≥0) : ℝ≥0∞) fun s _ hPs => ?_).trans
      (by
        rw [add_assoc]
        exact add_le_add (hs hact) le_rfl)
    exact toOuterMeasure_scaledKskLaw_bind_le c rlkErrLaw (sOf s) (sOf s ^ 2) (hrlk hact) ev _
      fun rlk hr => hinner s rlk (fun _ => not_not.mp hPs) (fun _ => hr)
  · rw [ite_eq_right hact]
    simp only [ite_eq_right hact, zero_add, pmf_norm]
    exact PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s =>
      hinner s ⟨fun _ => ⟨0, 0⟩⟩ (fun h => (hact h).elim) (fun h => (hact h).elim)

private theorem toOuterMeasure_psiPart_zero {γ : Type} {m q ℓ : ℕ} [NeZero q]
    (sRLWELaw : PMF γ) (rlkLaw : γ → PMF (KeySwitchKey (2 ^ m) q ℓ))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (f : γ → KeySwitchKey (2 ^ m) q ℓ →
      Negacyclic (ZMod q) (2 ^ m) → Negacyclic ℤ (2 ^ m) → Bool)
    (hf : ∀ s rlk a e, f s rlk a e = false) :
    (do
      let s ← sRLWELaw
      let rlk ← rlkLaw s
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let e ← inErrLaw
      pure (f s rlk a e)).toOuterMeasure {true} ≤ 0 := by
  simp only [pmf_norm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s => PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a => PMF.toOuterMeasure_bind_le _ _ _ fun e => ?_
  rw [PMF.toOuterMeasure_pure_apply, hf, ite_eq_right (by decide)]

private theorem batchEquiv_symm_sub_natSmul_eq {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (uShift : Negacyclic ℤ (2 ^ m)) :
    (batchEquiv hm ζ hprim).symm u - (q : ZMod t) • castPoly uShift =
      (batchEquiv hm ζ hprim).symm (fun row col =>
        u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col) :=
  (batchEquiv hm ζ hprim).injective <| by
    funext row col
    have hsm : (q : ZMod t) • castPoly (q := t) uShift =
        ((q : ℕ) : Negacyclic (ZMod t) (2 ^ m)) * castPoly uShift := by
      rw [Algebra.smul_def, map_natCast]
    simp only [map_sub, hsm, map_mul, RingEquiv.apply_symm_apply, map_natCast,
      Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply]

private theorem bfv_shift_phase_rel {m t q B_in : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (s : Negacyclic ℤ (2 ^ m))
    (a : Negacyclic (ZMod q) (2 ^ m)) (e : Negacyclic ℤ (2 ^ m))
    (he : ∀ i, |e.coeffs i| ≤ (B_in : ℤ)) (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    let shift : Negacyclic ℤ (2 ^ m) :=
      (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm (u' - u))
    ∃ v_in : Negacyclic ℤ (2 ^ m),
      BFV.PhaseRel t (castPoly s) (BFV.encrypt t (castPoly s) a (e + shift)
        ((batchEquiv hm ζ hprim).symm u)) (BFV.plainLift ((batchEquiv hm ζ hprim).symm u')) v_in ∧
      ∀ i, |v_in.coeffs i| ≤ (B_in + q % t : ℕ) := by
  have hm_add : (batchEquiv hm ζ hprim).symm u + (batchEquiv hm ζ hprim).symm (u' - u) =
      (batchEquiv hm ζ hprim).symm u' := by rw [← map_add, add_sub_cancel]
  have ⟨h1, h2⟩ := BFV.phase_encrypt_add_shift (castPoly s) a e he
    ((batchEquiv hm ζ hprim).symm u) ((batchEquiv hm ζ hprim).symm (u' - u))
  exact ⟨_, hm_add ▸ h1, h2⟩

/-! ### 2. Single-Chunk Packed BGV and BFV PSI Bounds -/

/-- Guarded tail union bound for `slotPSIBGVFailureGame` (derives `NeZero q` from `hdec`, charges
zero secret tail, and guards `hq_decomp`/`hrlk` on `k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r)` and `hin` on
`1 < k * r`). -/
theorem succProbability_slotPSIBGVFailureGame_le {m t q b ℓ B_ksk B_in k r : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hlen : ∀ row col, (bins row col).length < k * r)
    (hmask : ∀ row col, masks row col ≠ 0)
    (hdec : 2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) (t / 2 + t * B_in) k r < q)
    (δ_in δ_ksk : ℝ≥0)
    (hin : 1 < k * r → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (slotPSIBGVFailureGame hm ζ hprim b ℓ k r masks bins sRLWELaw inErrLaw rlkErrLaw
      u).succProbability ≤
      (if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then (ℓ : ℝ≥0) * δ_ksk else 0) +
        if 1 < k * r then δ_in else 0 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have h := toOuterMeasure_psiGame_le b ℓ t k r B_in B_ksk sRLWELaw id
    (fun _ => True) inErrLaw rlkErrLaw 0 δ_in δ_ksk (fun _ => by simp) hin hrlk
    (fun s rlk a e => decide (∃ row col, decide (batchEquiv hm ζ hprim
      (BGV.decrypt t s (slotPSIBGV hm ζ hprim b ℓ rlk k r masks bins
        (BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)))) row col = 0) ≠
      decide (u row col ∈ bins row col))) {true} fun s rlk a e _ hr he => by
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
    intro row col
    choose e_r he1 he2 using hr
    have hph : 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
        (BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)).phase s = castPoly v_in ∧
        castPoly (q := t) v_in = (batchEquiv hm ζ hprim).symm u ∧
        ∀ i, |v_in.coeffs i| ≤ (t / 2 + t * B_in : ℕ) := fun hkr =>
      ⟨centerLiftPoly _ + (t : ℤ) • e, BGV.phase_encrypt t s a e _,
        by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
        BGV.abs_encrypt_phase_le _ (he hkr)⟩
    have hiff := bgv_batchEquiv_decrypt_slotPSI_eq_zero_iff hm ζ hprim b ℓ B_ksk
      (t / 2 + t * B_in) k r masks bins hq_decomp s rlk (fun j => if h : _ then e_r h j else 0)
      (fun h => by simpa only [dite_eq_left h, id] using he1 h)
      (fun h j i => by simpa only [dite_eq_left h] using he2 h j i)
      _ _ hph hdec row col (hlen row col) (hmask row col)
    rw [RingEquiv.apply_symm_apply] at hiff
    exact decide_eq_decide.mpr hiff
  simpa only [slotPSIBGVFailureGame, id, zero_add] using h

/-- Sub-Gaussian specialization for `slotPSIBGVFailureGame` with no positivity guards on
`σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_slotPSIBGVFailureGame_le_of_subgaussian {m t q b ℓ B_ksk B_in k r : ℕ}
    [Fact t.Prime] {Ω_in Ω_ksk : Type*} [Finite Ω_in] [Finite Ω_ksk]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : 1 < k * r → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (μ_ksk : Fin (2 ^ m) → PMF Ω_ksk) (val_ksk : Ω_ksk → ℤ) (σ_ksk : ℝ≥0)
    (hsub_ksk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hlen : ∀ row col, (bins row col).length < k * r)
    (hmask : ∀ row col, masks row col ≠ 0)
    (hdec : 2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) (t / 2 + t * B_in) k r < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (slotPSIBGVFailureGame hm ζ hprim b ℓ k r masks bins sRLWELaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      u).succProbability ≤
      (if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then (ℓ : ℝ≥0) * tail B_ksk σ_ksk else 0) +
        if 1 < k * r then tail B_in σ_in else 0 :=
  succProbability_slotPSIBGVFailureGame_le hm ζ hprim masks bins hq_decomp sRLWELaw _ _ u
    hlen hmask hdec _ _
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in h))
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk h))

/-- Exact `= 1` true-target noise-shift failure for `slotPSIBGVFailureGame` (no divisibility
assumption on `q`; `hne` forces `¬ t ∣ q`). -/
theorem succProbability_slotPSIBGVFailureGame_shift_eq_one {m t q b ℓ B_ksk B_in k r : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (uShift : Negacyclic ℤ (2 ^ m)) (huShift : ∀ i, |uShift.coeffs i| ≤ 1)
    (hne :
      let u' := fun row col =>
        u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col
      ∃ row col, (bins row col).length < k * r ∧ masks row col ≠ 0 ∧
        decide (u' row col ∈ bins row col) ≠ decide (u row col ∈ bins row col))
    (hdec :
      2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) (t / 2 + t * B_in + q % t) k r < q)
    (hin : 1 < k * r → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (slotPSIBGVFailureGame hm ζ hprim b ℓ k r masks bins sRLWELaw
      (inErrLaw.map (· + ((q / t : ℕ) : ℤ) • uShift)) rlkErrLaw u).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  let u' := fun row col =>
    u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col
  have hm_eq := batchEquiv_symm_sub_natSmul_eq (q := q) hm ζ hprim u uShift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have h := toOuterMeasure_psiGame_le b ℓ t k r B_in B_ksk sRLWELaw id
    (fun _ => True) inErrLaw rlkErrLaw 0 0 0 (fun _ => by simp) hin hrlk
    (fun s rlk a e => decide (∃ row col, decide (batchEquiv hm ζ hprim
      (BGV.decrypt t s (slotPSIBGV hm ζ hprim b ℓ rlk k r masks bins
        (BGV.encrypt t s a (e + ((q / t : ℕ) : ℤ) • uShift)
          ((batchEquiv hm ζ hprim).symm u)))) row col = 0) ≠
      decide (u row col ∈ bins row col))) {false} fun s rlk a e _ hr he => by
    obtain ⟨row, col, hlen_rc, hmask_rc, hne_rc⟩ := hne
    choose e_r he1 he2 using hr
    have hph : 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
        (BGV.encrypt t s a (e + ((q / t : ℕ) : ℤ) • uShift)
          ((batchEquiv hm ζ hprim).symm u)).phase s = castPoly v_in ∧
        castPoly (q := t) v_in = (batchEquiv hm ζ hprim).symm u' ∧
        ∀ i, |v_in.coeffs i| ≤ (t / 2 + t * B_in + q % t : ℕ) := fun hkr =>
      let ⟨h1, h2, h3⟩ := BGV.phase_encrypt_add_shift s a e uShift (he hkr) huShift _
      ⟨_, h1, h2.trans hm_eq, h3⟩
    have hiff := bgv_batchEquiv_decrypt_slotPSI_eq_zero_iff hm ζ hprim b ℓ B_ksk
      (t / 2 + t * B_in + q % t) k r masks bins hq_decomp s rlk
      (fun j => if h : _ then e_r h j else 0)
      (fun h => by simpa only [dite_eq_left h, id] using he1 h)
      (fun h j i => by simpa only [dite_eq_left h] using he2 h j i)
      _ _ hph hdec row col hlen_rc hmask_rc
    rw [RingEquiv.apply_symm_apply] at hiff
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    exact ⟨row, col, (decide_eq_decide.mpr hiff).symm ▸ hne_rc⟩
  simpa only [slotPSIBGVFailureGame, id, pmf_norm, mul_zero, add_zero, ite_self,
    ENNReal.coe_zero] using h

/-- Guarded tail union bound for `slotPSIBFVFailureGame` (derives `NeZero q` from `hdec`, guards
`hq_decomp`/`hs`/`hrlk` on `k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r)` and `hin` on `1 < k * r`). -/
theorem succProbability_slotPSIBFVFailureGame_le {m t q b ℓ B_ksk B_s B_in k r : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hlen : ∀ row col, (bins row col).length < k * r)
    (hmask : ∀ row col, masks row col ≠ 0)
    (hdec : 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) B_in k r +
      (q % t) * (t - 1)) < q)
    (δ_s δ_in δ_ksk : ℝ≥0)
    (hs : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      sRLWELaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : 1 < k * r → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (slotPSIBFVFailureGame (q := q) hm ζ hprim b ℓ k r masks bins sRLWELaw inErrLaw rlkErrLaw
      u).succProbability ≤
      (if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then δ_s + (ℓ : ℝ≥0) * δ_ksk else 0) +
        if 1 < k * r then δ_in else 0 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have h := toOuterMeasure_psiGame_le (q := q) b ℓ 1 k r B_in B_ksk sRLWELaw castPoly
    (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) inErrLaw rlkErrLaw δ_s δ_in δ_ksk hs hin hrlk
    (fun s rlk a e => decide (∃ row col, decide (batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s) (slotPSIBFV hm ζ hprim b ℓ rlk k r masks bins
        (BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)))) row col = 0) ≠
      decide (u row col ∈ bins row col))) {true} fun s rlk a e hPs hr he => by
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
    intro row col
    choose e_r he1 he2 using hr
    have hiff := bfv_batchEquiv_decrypt_slotPSI_eq_zero_iff hm ζ hprim b ℓ B_ksk B_s B_in k r
      masks bins hq_decomp s hPs rlk (fun j => if h : _ then e_r h j else 0)
      (fun h => by simpa only [dite_eq_left h, Nat.cast_one, one_zsmul] using he1 h)
      (fun h j i => by simpa only [dite_eq_left h] using he2 h j i)
      _ _ (fun hkr => ⟨e, BFV.phase_encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u),
        he hkr⟩) hdec row col (hlen row col) (hmask row col)
    rw [RingEquiv.apply_symm_apply] at hiff
    exact decide_eq_decide.mpr hiff
  simpa only [slotPSIBFVFailureGame, Nat.cast_one] using h

/-- Sub-Gaussian specialization for `slotPSIBFVFailureGame` with no positivity guards on
`σ_s, σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_slotPSIBFVFailureGame_le_of_subgaussian
    {m t q b ℓ B_ksk B_s B_in k r : ℕ} [Fact t.Prime]
    {Ω_s Ω_in Ω_ksk : Type*} [Finite Ω_s] [Finite Ω_in] [Finite Ω_ksk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : 1 < k * r → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (μ_ksk : Fin (2 ^ m) → PMF Ω_ksk) (val_ksk : Ω_ksk → ℤ) (σ_ksk : ℝ≥0)
    (hsub_ksk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hlen : ∀ row col, (bins row col).length < k * r)
    (hmask : ∀ row col, masks row col ≠ 0)
    (hdec : 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) B_in k r +
      (q % t) * (t - 1)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (slotPSIBFVFailureGame (q := q) hm ζ hprim b ℓ k r masks bins
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      u).succProbability ≤
      (if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then tail B_s σ_s + (ℓ : ℝ≥0) * tail B_ksk σ_ksk
        else 0) + if 1 < k * r then tail B_in σ_in else 0 :=
  succProbability_slotPSIBFVFailureGame_le hm ζ hprim masks bins hq_decomp _ _ _ u
    hlen hmask hdec _ _ _
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s h))
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in h))
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk h))

/-- Exact `= 1` true-target noise-shift failure for `slotPSIBFVFailureGame` via
`BFV.phase_encrypt_add_shift` (no divisibility assumption on `q`). -/
theorem succProbability_slotPSIBFVFailureGame_shift_eq_one {m t q b ℓ B_ksk B_s B_in k r : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hne : ∃ row col, (bins row col).length < k * r ∧ masks row col ≠ 0 ∧
      decide (u' row col ∈ bins row col) ≠ decide (u row col ∈ bins row col))
    (hdec : 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) (B_in + q % t) k r +
      (q % t) * (t - 1)) < q)
    (hs : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      sRLWELaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ 0)
    (hin : 1 < k * r → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) :=
      (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm (u' - u))
    (slotPSIBFVFailureGame (q := q) hm ζ hprim b ℓ k r masks bins sRLWELaw
      (inErrLaw.map (· + shift)) rlkErrLaw u).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  let shift : Negacyclic ℤ (2 ^ m) :=
    (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm (u' - u))
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have h := toOuterMeasure_psiGame_le (q := q) b ℓ 1 k r B_in B_ksk sRLWELaw castPoly
    (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) inErrLaw rlkErrLaw 0 0 0 hs hin hrlk
    (fun s rlk a e => decide (∃ row col, decide (batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s) (slotPSIBFV hm ζ hprim b ℓ rlk k r masks bins
        (BFV.encrypt t (castPoly s) a (e + shift) ((batchEquiv hm ζ hprim).symm u)))) row col = 0) ≠
      decide (u row col ∈ bins row col))) {false} fun s rlk a e hPs hr he => by
    obtain ⟨row, col, hlen_rc, hmask_rc, hne_rc⟩ := hne
    choose e_r he1 he2 using hr
    have hiff := bfv_batchEquiv_decrypt_slotPSI_eq_zero_iff hm ζ hprim b ℓ B_ksk B_s
      (B_in + q % t) k r masks bins hq_decomp s hPs rlk
      (fun j => if h : _ then e_r h j else 0)
      (fun h => by simpa only [dite_eq_left h, Nat.cast_one, one_zsmul] using he1 h)
      (fun h j i => by simpa only [dite_eq_left h] using he2 h j i)
      _ _ (fun hkr => bfv_shift_phase_rel hm ζ hprim s a e (he hkr) u u') hdec row col hlen_rc
      hmask_rc
    rw [RingEquiv.apply_symm_apply] at hiff
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    exact ⟨row, col, (decide_eq_decide.mpr hiff).symm ▸ hne_rc⟩
  simpa only [slotPSIBFVFailureGame, Nat.cast_one, pmf_norm, mul_zero, add_zero, ite_self,
    ENNReal.coe_zero] using h

/-! ### 3. Partitioned `α`-Chunk Packed BGV and BFV PSI Bounds -/

/-- Guarded tail union bound for `slotPSIPartitionedBGVFailureGame` (guards all nontrivial
premises on `α ≠ 0 →` and collapses to `0` at `α = 0`). -/
theorem succProbability_slotPSIPartitionedBGVFailureGame_le {m t q α b ℓ B_ksk B_in k r : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hlen : ∀ c row col, (chunks c row col).length < k * r)
    (hmask : ∀ c row col, masks c row col ≠ 0)
    (hdec : α ≠ 0 →
      2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) (t / 2 + t * B_in) k r < q)
    (δ_in δ_ksk : ℝ≥0)
    (hin : α ≠ 0 → 1 < k * r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (slotPSIPartitionedBGVFailureGame hm ζ hprim b ℓ k r masks chunks sRLWELaw inErrLaw rlkErrLaw
      u).succProbability ≤
      if α = 0 then 0 else
        (if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then (ℓ : ℝ≥0) * δ_ksk else 0) +
          if 1 < k * r then δ_in else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hα : α = 0
  · subst hα
    rw [ite_eq_left rfl, ENNReal.coe_zero]
    have h := toOuterMeasure_psiPart_zero sRLWELaw
      (fun s => if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then
          kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
        else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩)
      inErrLaw
      (fun s rlk a e => decide (∃ row col,
        decide (∃ c : Fin 0, batchEquiv hm ζ hprim
          (BGV.decrypt t s ((slotPSIPartitionedBGV hm ζ hprim b ℓ rlk k r masks chunks
            (BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)))[c.val])) row col = 0) ≠
        decide (∃ c : Fin 0, u row col ∈ chunks c row col)))
      fun _ _ _ _ => by
        simp only [decide_eq_false_iff_not, not_exists, not_not, IsEmpty.exists_iff, implies_true]
    by_cases hact : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r)
    · simpa only [slotPSIPartitionedBGVFailureGame, ite_eq_left hact, pmf_norm] using h
    · simpa only [slotPSIPartitionedBGVFailureGame, ite_eq_right hact, pmf_norm] using h
  rw [ite_eq_right hα]
  have h := toOuterMeasure_psiGame_le b ℓ t k r B_in B_ksk sRLWELaw id
    (fun _ => True) inErrLaw rlkErrLaw 0 δ_in δ_ksk (fun _ => by simp) (hin hα) (hrlk hα)
    (fun s rlk a e => decide (∃ row col, decide (∃ c : Fin α, batchEquiv hm ζ hprim
      (BGV.decrypt t s ((slotPSIPartitionedBGV hm ζ hprim b ℓ rlk k r masks chunks
        (BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)))[c.val])) row col = 0) ≠
      decide (∃ c : Fin α, u row col ∈ chunks c row col))) {true} fun s rlk a e _ hr he => by
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
    intro row col
    choose e_r he1 he2 using hr
    have hph : α ≠ 0 → 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
        (BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)).phase s = castPoly v_in ∧
        castPoly (q := t) v_in = (batchEquiv hm ζ hprim).symm u ∧
        ∀ i, |v_in.coeffs i| ≤ (t / 2 + t * B_in : ℕ) := fun _ hkr =>
      ⟨centerLiftPoly _ + (t : ℤ) • e, BGV.phase_encrypt t s a e _,
        by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
        BGV.abs_encrypt_phase_le _ (he hkr)⟩
    have hiff := bgv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff hm ζ hprim b ℓ B_ksk
      (t / 2 + t * B_in) k r masks chunks hq_decomp s rlk (fun j => if h : _ then e_r h j else 0)
      (fun _ h => by simpa only [dite_eq_left h, id] using he1 h)
      (fun _ h j i => by simpa only [dite_eq_left h] using he2 h j i)
      _ _ hph hdec row col (fun c => hlen c row col) (fun c => hmask c row col)
    rw [RingEquiv.apply_symm_apply] at hiff
    exact decide_eq_decide.mpr hiff
  simpa only [slotPSIPartitionedBGVFailureGame, id, zero_add] using h

/-- Sub-Gaussian specialization for `slotPSIPartitionedBGVFailureGame` with no positivity guards
on `σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_slotPSIPartitionedBGVFailureGame_le_of_subgaussian
    {m t q α b ℓ B_ksk B_in k r : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_in Ω_ksk : Type*} [Finite Ω_in] [Finite Ω_ksk]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : α ≠ 0 → 1 < k * r → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (μ_ksk : Fin (2 ^ m) → PMF Ω_ksk) (val_ksk : Ω_ksk → ℤ) (σ_ksk : ℝ≥0)
    (hsub_ksk : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hlen : ∀ c row col, (chunks c row col).length < k * r)
    (hmask : ∀ c row col, masks c row col ≠ 0)
    (hdec : α ≠ 0 →
      2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) (t / 2 + t * B_in) k r < q) :
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (slotPSIPartitionedBGVFailureGame hm ζ hprim b ℓ k r masks chunks sRLWELaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      u).succProbability ≤
      if α = 0 then 0 else
        (if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then (ℓ : ℝ≥0) * tail B_ksk σ_ksk else 0) +
          if 1 < k * r then tail B_in σ_in else 0 :=
  succProbability_slotPSIPartitionedBGVFailureGame_le hm ζ hprim masks chunks hq_decomp sRLWELaw
    _ _ u hlen hmask hdec _ _
    (fun hα h => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hα h))
    (fun hα h => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hα h))

/-- Exact `= 1` true-target noise-shift failure for `slotPSIPartitionedBGVFailureGame` (no
divisibility assumption on `q`; `hne` forces `α ≠ 0` and `¬ t ∣ q`). -/
theorem succProbability_slotPSIPartitionedBGVFailureGame_shift_eq_one
    {m t q α b ℓ B_ksk B_in k r : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (uShift : Negacyclic ℤ (2 ^ m)) (huShift : ∀ i, |uShift.coeffs i| ≤ 1)
    (hne :
      let u' := fun row col =>
        u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col
      ∃ row col, (∀ c, (chunks c row col).length < k * r) ∧ (∀ c, masks c row col ≠ 0) ∧
        decide (∃ c : Fin α, u' row col ∈ chunks c row col) ≠
          decide (∃ c : Fin α, u row col ∈ chunks c row col))
    (hdec :
      2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) (t / 2 + t * B_in + q % t) k r < q)
    (hin : 1 < k * r → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (slotPSIPartitionedBGVFailureGame hm ζ hprim b ℓ k r masks chunks sRLWELaw
      (inErrLaw.map (· + ((q / t : ℕ) : ℤ) • uShift)) rlkErrLaw u).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  let u' := fun row col =>
    u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col
  have hm_eq := batchEquiv_symm_sub_natSmul_eq (q := q) hm ζ hprim u uShift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have h := toOuterMeasure_psiGame_le b ℓ t k r B_in B_ksk sRLWELaw id
    (fun _ => True) inErrLaw rlkErrLaw 0 0 0 (fun _ => by simp) hin hrlk
    (fun s rlk a e => decide (∃ row col, decide (∃ c : Fin α, batchEquiv hm ζ hprim
      (BGV.decrypt t s ((slotPSIPartitionedBGV hm ζ hprim b ℓ rlk k r masks chunks
        (BGV.encrypt t s a (e + ((q / t : ℕ) : ℤ) • uShift)
          ((batchEquiv hm ζ hprim).symm u)))[c.val])) row col = 0) ≠
      decide (∃ c : Fin α, u row col ∈ chunks c row col))) {false} fun s rlk a e _ hr he => by
    obtain ⟨row, col, hlen_rc, hmask_rc, hne_rc⟩ := hne
    choose e_r he1 he2 using hr
    have hph : α ≠ 0 → 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
        (BGV.encrypt t s a (e + ((q / t : ℕ) : ℤ) • uShift)
          ((batchEquiv hm ζ hprim).symm u)).phase s = castPoly v_in ∧
        castPoly (q := t) v_in = (batchEquiv hm ζ hprim).symm u' ∧
        ∀ i, |v_in.coeffs i| ≤ (t / 2 + t * B_in + q % t : ℕ) := fun _ hkr =>
      let ⟨h1, h2, h3⟩ := BGV.phase_encrypt_add_shift s a e uShift (he hkr) huShift _
      ⟨_, h1, h2.trans hm_eq, h3⟩
    have hiff := bgv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff hm ζ hprim b ℓ B_ksk
      (t / 2 + t * B_in + q % t) k r masks chunks (fun _ => hq_decomp) s rlk
      (fun j => if h : _ then e_r h j else 0)
      (fun _ h => by simpa only [dite_eq_left h, id] using he1 h)
      (fun _ h j i => by simpa only [dite_eq_left h] using he2 h j i)
      _ _ hph (fun _ => hdec) row col hlen_rc hmask_rc
    rw [RingEquiv.apply_symm_apply] at hiff
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    exact ⟨row, col, (decide_eq_decide.mpr hiff).symm ▸ hne_rc⟩
  simpa only [slotPSIPartitionedBGVFailureGame, id, pmf_norm, mul_zero, add_zero, ite_self,
    ENNReal.coe_zero] using h

/-- Guarded tail union bound for `slotPSIPartitionedBFVFailureGame` (guards all nontrivial
premises on `α ≠ 0 →` and collapses to `0` at `α = 0`). -/
theorem succProbability_slotPSIPartitionedBFVFailureGame_le {m t q α b ℓ B_ksk B_s B_in k r : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hlen : ∀ c row col, (chunks c row col).length < k * r)
    (hmask : ∀ c row col, masks c row col ≠ 0)
    (hdec : α ≠ 0 → 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) B_in k r +
      (q % t) * (t - 1)) < q)
    (δ_s δ_in δ_ksk : ℝ≥0)
    (hs : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      sRLWELaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : α ≠ 0 → 1 < k * r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (slotPSIPartitionedBFVFailureGame (q := q) hm ζ hprim b ℓ k r masks chunks sRLWELaw inErrLaw
      rlkErrLaw u).succProbability ≤
      if α = 0 then 0 else
        (if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then δ_s + (ℓ : ℝ≥0) * δ_ksk else 0) +
          if 1 < k * r then δ_in else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hα : α = 0
  · subst hα
    rw [ite_eq_left rfl, ENNReal.coe_zero]
    have h := toOuterMeasure_psiPart_zero sRLWELaw
      (fun s => if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then
          kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((1 : ℤ) • e))
            (castPoly s) (castPoly s ^ 2)
        else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩)
      inErrLaw
      (fun s rlk a e => decide (∃ row col,
        decide (∃ c : Fin 0, batchEquiv hm ζ hprim
          (BFV.decrypt t (castPoly s) ((slotPSIPartitionedBFV hm ζ hprim b ℓ rlk k r masks chunks
            (BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)))[c.val])) row col =
            0) ≠
        decide (∃ c : Fin 0, u row col ∈ chunks c row col)))
      fun _ _ _ _ => by
        simp only [decide_eq_false_iff_not, not_exists, not_not, IsEmpty.exists_iff, implies_true]
    by_cases hact : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r)
    · simpa only [slotPSIPartitionedBFVFailureGame, ite_eq_left hact, pmf_norm] using h
    · simpa only [slotPSIPartitionedBFVFailureGame, ite_eq_right hact, pmf_norm] using h
  rw [ite_eq_right hα]
  have h := toOuterMeasure_psiGame_le (q := q) b ℓ 1 k r B_in B_ksk sRLWELaw castPoly
    (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) inErrLaw rlkErrLaw δ_s δ_in δ_ksk (hs hα) (hin hα)
    (hrlk hα) (fun s rlk a e => decide (∃ row col, decide (∃ c : Fin α, batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s) ((slotPSIPartitionedBFV hm ζ hprim b ℓ rlk k r masks chunks
        (BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)))[c.val])) row col = 0) ≠
      decide (∃ c : Fin α, u row col ∈ chunks c row col))) {true} fun s rlk a e hPs hr he => by
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
    intro row col
    choose e_r he1 he2 using hr
    have hiff := bfv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff hm ζ hprim b ℓ B_ksk B_s
      B_in k r masks chunks hq_decomp s (fun _ => hPs) rlk (fun j => if h : _ then e_r h j else 0)
      (fun _ h => by simpa only [dite_eq_left h, Nat.cast_one, one_zsmul] using he1 h)
      (fun _ h j i => by simpa only [dite_eq_left h] using he2 h j i)
      _ _ (fun _ hkr => ⟨e, BFV.phase_encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u),
        he hkr⟩) hdec row col (fun c => hlen c row col) (fun c => hmask c row col)
    rw [RingEquiv.apply_symm_apply] at hiff
    exact decide_eq_decide.mpr hiff
  simpa only [slotPSIPartitionedBFVFailureGame, Nat.cast_one] using h

/-- Sub-Gaussian specialization for `slotPSIPartitionedBFVFailureGame` with no positivity guards
on `σ_s, σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_slotPSIPartitionedBFVFailureGame_le_of_subgaussian
    {m t q α b ℓ B_ksk B_s B_in k r : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_s Ω_in Ω_ksk : Type*} [Finite Ω_s] [Finite Ω_in] [Finite Ω_ksk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : α ≠ 0 → 1 < k * r → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (μ_ksk : Fin (2 ^ m) → PMF Ω_ksk) (val_ksk : Ω_ksk → ℤ) (σ_ksk : ℝ≥0)
    (hsub_ksk : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hlen : ∀ c row col, (chunks c row col).length < k * r)
    (hmask : ∀ c row col, masks c row col ≠ 0)
    (hdec : α ≠ 0 → 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) B_in k r +
      (q % t) * (t - 1)) < q) :
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (slotPSIPartitionedBFVFailureGame (q := q) hm ζ hprim b ℓ k r masks chunks
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      u).succProbability ≤
      if α = 0 then 0 else
        (if k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) then tail B_s σ_s + (ℓ : ℝ≥0) * tail B_ksk σ_ksk
          else 0) + if 1 < k * r then tail B_in σ_in else 0 :=
  succProbability_slotPSIPartitionedBFVFailureGame_le hm ζ hprim masks chunks hq_decomp _ _ _ u
    hlen hmask hdec _ _ _
    (fun hα h => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hα h))
    (fun hα h => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hα h))
    (fun hα h => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hα h))

/-- Exact `= 1` true-target noise-shift failure for `slotPSIPartitionedBFVFailureGame` via
`BFV.phase_encrypt_add_shift` (no divisibility assumption on `q`; `hne` forces `α ≠ 0`). -/
theorem succProbability_slotPSIPartitionedBFVFailureGame_shift_eq_one
    {m t q α b ℓ B_ksk B_s B_in k r : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hne : ∃ row col, (∀ c, (chunks c row col).length < k * r) ∧ (∀ c, masks c row col ≠ 0) ∧
      decide (∃ c : Fin α, u' row col ∈ chunks c row col) ≠
        decide (∃ c : Fin α, u row col ∈ chunks c row col))
    (hdec : 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) (B_in + q % t) k r +
      (q % t) * (t - 1)) < q)
    (hs : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      sRLWELaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ 0)
    (hin : 1 < k * r → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) :=
      (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm (u' - u))
    (slotPSIPartitionedBFVFailureGame (q := q) hm ζ hprim b ℓ k r masks chunks sRLWELaw
      (inErrLaw.map (· + shift)) rlkErrLaw u).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  let shift : Negacyclic ℤ (2 ^ m) :=
    (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm (u' - u))
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have h := toOuterMeasure_psiGame_le (q := q) b ℓ 1 k r B_in B_ksk sRLWELaw castPoly
    (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) inErrLaw rlkErrLaw 0 0 0 hs hin hrlk
    (fun s rlk a e => decide (∃ row col, decide (∃ c : Fin α, batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s) ((slotPSIPartitionedBFV hm ζ hprim b ℓ rlk k r masks chunks
        (BFV.encrypt t (castPoly s) a (e + shift)
          ((batchEquiv hm ζ hprim).symm u)))[c.val])) row col = 0) ≠
      decide (∃ c : Fin α, u row col ∈ chunks c row col))) {false} fun s rlk a e hPs hr he => by
    obtain ⟨row, col, hlen_rc, hmask_rc, hne_rc⟩ := hne
    choose e_r he1 he2 using hr
    have hiff := bfv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff hm ζ hprim b ℓ B_ksk B_s
      (B_in + q % t) k r masks chunks (fun _ => hq_decomp) s (fun _ => hPs) rlk
      (fun j => if h : _ then e_r h j else 0)
      (fun _ h => by simpa only [dite_eq_left h, Nat.cast_one, one_zsmul] using he1 h)
      (fun _ h j i => by simpa only [dite_eq_left h] using he2 h j i)
      _ _ (fun _ hkr => bfv_shift_phase_rel hm ζ hprim s a e (he hkr) u u') (fun _ => hdec)
      row col hlen_rc hmask_rc
    rw [RingEquiv.apply_symm_apply] at hiff
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    exact ⟨row, col, (decide_eq_decide.mpr hiff).symm ▸ hne_rc⟩
  simpa only [slotPSIPartitionedBFVFailureGame, Nat.cast_one, pmf_norm, mul_zero, add_zero,
    ite_self, ENNReal.coe_zero] using h

/-! ### 4. Closed Non-Vacuous and Boundary Witnesses -/

private def psiNoiseCoin : Bool → ℤ := fun x => if x then 1 else -1
private noncomputable def psiNoiseCoinLaw : PMF (Negacyclic ℤ 4) :=
  (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => psiNoiseCoin (ω i)
private def psiNoiseMasks : Fin 2 → Fin 2 → ZMod 17 := ![![5, 3], ![11, 6]]
private def psiNoiseBins : Fin 2 → Fin 2 → List (ZMod 17) :=
  ![![[3, 7, 11], [1, 4]], ![[2, 5, 9], [8]]]
private def psiNoisePMasks : Fin 2 → Fin 2 → Fin 2 → ZMod 17 :=
  ![![![5, 3], ![2, 7]], ![![11, 6], ![4, 9]]]
private def psiNoiseChunks : Fin 2 → Fin 2 → Fin 2 → List (ZMod 17) :=
  ![![![[3, 4], [1, 5]], ![[7, 8], [2, 9]]],
    ![![[7, 10], [8, 12]], ![[1, 6], [3, 4]]]]
private def psiNoiseU : Fin 2 → Fin 2 → ZMod 17 := ![![7, 6], ![2, 1]]
private def psiNoiseU' : Fin 2 → Fin 2 → ZMod 17 := ![![6, 6], ![2, 1]]

private theorem psiNoise_hprim :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)

private theorem psiNoise_coin_tail_zero {B : ℕ} (hB : 1 ≤ B) :
    psiNoiseCoinLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  refine hbad fun i => ?_
  dsimp only [psiNoiseCoin, Negacyclic.coeffs_ofCoeffs]
  cases ω i
  · exact (by decide : |(-1 : ℤ)| ≤ 1).trans (Int.ofNat_le.mpr hB)
  · exact (by decide : |(1 : ℤ)| ≤ 1).trans (Int.ofNat_le.mpr hB)

private theorem psiNoise_tail_le :
    (Real.toNNReal (((2 ^ 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ) ≤ 1 / 2097152 := by
  have hexp : Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 24 :=
    Real.exp_le_half_pow 24 (by norm_num)
  refine (Real.coe_toNNReal _ (by positivity)).trans_le ?_
  norm_num at hexp ⊢
  linarith

private theorem psiNoise_mulN_le {B₁ B₂ : ℕ} (h₁ : B₁ ≤ 20000) (h₂ : B₂ ≤ 20000) :
    BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6 B₁ B₂ ≤ 948 * (B₁ + B₂) + 3246 := by
  have hprod : ((17 : ℚ) / (2 ^ 48 : ℕ)) * ((4 : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) ≤ 1 := by
    have h1q : (B₁ : ℚ) ≤ 20000 := by exact_mod_cast h₁
    have h2q : (B₂ : ℚ) ≤ 20000 := by exact_mod_cast h₂
    have hB : (4 : ℚ) * (B₁ : ℚ) * (B₂ : ℚ) ≤ 1600000000 := by nlinarith
    have h0 : (0 : ℚ) ≤ 17 / (2 ^ 48 : ℕ) := by positivity
    exact (mul_le_mul_of_nonneg_left hB h0).trans (by norm_num)
  have htnb : BFV.tensorNoiseBound 4 17 (2 ^ 48) 6 B₁ B₂ ≤ (948 * (B₁ + B₂) + 2094 : ℕ) := by
    dsimp only [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
    rw [show (2 ^ 48 : ℕ) % 17 = 1 by norm_num]
    cast_linarith
  have hfl := Nat.floor_le_of_le htnb
  dsimp only [BFV.mulNoise]
  omega

private theorem psiNoise_bfv_hdec {B_in : ℕ} (hB : B_in ≤ 7) :
    2 * (17 * slotPolyEvalBFVNoise (2 ^ 2) 17 (2 ^ 48) 1 48 6 6 (17 / 2) B_in 2 2 +
      (2 ^ 48 % 17) * (17 - 1)) < 2 ^ 48 := by
  have hrem : (2 ^ 48 : ℕ) % 17 = 1 := by norm_num
  have hb2 : BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6 B_in B_in ≤ 16518 :=
    (psiNoise_mulN_le (by omega) (by omega)).trans (by omega)
  have htop : BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6
      (BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6 B_in B_in) (32 * (B_in + 1) + 34) ≤ 15937230 :=
    (psiNoise_mulN_le (hb2.trans (by omega)) (by omega)).trans (by omega)
  have hlin : 0 + 4 * 8 * (0 + 1) + 1 + 4 * 8 * (B_in + 1) + 1 = 32 * (B_in + 1) + 34 := by omega
  rw [show (2 ^ 2 : ℕ) = 4 by norm_num, show 17 / 2 = 8 by norm_num, show 17 - 1 = 16 by norm_num,
    slotPolyEvalBFVNoise, hrem]
  simp only [slotBSGSWith, OfNat.ofNat_ne_zero, or_self, ↓reduceDIte,
    show (2 : ℕ) ≠ 1 by decide, Fin.foldl_succ_last, Fin.foldl_zero,
    Nat.reduceSub, Nat.reduceAdd, Fin.val_last, Fin.val_castSucc, Nat.one_mul]
  rw [show (powTableVec (BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6) 0 B_in 2)[0] = 0 from rfl,
    show (powTableVec (BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6) 0 B_in 2)[1] = B_in from rfl,
    show (powTableVec (BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6) 0 B_in 2)[2] =
      BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6 B_in B_in from rfl,
    show (powTableVec (BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6) 0
      (BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6 B_in B_in) 1)[1] =
      BFV.mulNoise 4 17 (2 ^ 48) 1 48 6 6 B_in B_in from rfl, hlin]
  omega

private theorem psiNoise_bgv_hdec {B_in : ℕ} (hB : B_in ≤ 111) :
    2 * slotPolyEvalBGVNoise (2 ^ 2) 17 1 48 6 (17 / 2) B_in 2 2 < 2 ^ 48 := by
  rw [show (2 ^ 2 : ℕ) = 4 by norm_num, show 17 / 2 = 8 by norm_num, slotPolyEvalBGVNoise]
  simp only [slotBSGSWith, OfNat.ofNat_ne_zero, or_self, ↓reduceDIte,
    show (2 : ℕ) ≠ 1 by decide, Fin.foldl_succ_last, Fin.foldl_zero,
    Nat.reduceSub, Nat.reduceAdd, Fin.val_last, Fin.val_castSucc]
  rw [show (powTableVec (fun B₁ B₂ => 4 * B₁ * B₂ + 17 * 48 * 4 * (2 ^ 1 - 1) * 6)
        1 B_in 2)[0] = 1 from rfl,
    show (powTableVec (fun B₁ B₂ => 4 * B₁ * B₂ + 17 * 48 * 4 * (2 ^ 1 - 1) * 6)
        1 B_in 2)[1] = B_in from rfl,
    show (powTableVec (fun B₁ B₂ => 4 * B₁ * B₂ + 17 * 48 * 4 * (2 ^ 1 - 1) * 6)
        1 B_in 2)[2] = 4 * B_in * B_in + 17 * 48 * 4 * (2 ^ 1 - 1) * 6 from rfl]
  have hsq : B_in * B_in ≤ 111 * 111 := Nat.mul_le_mul hB hB
  have h1 : 4 * (B_in * B_in) + 19584 ≤ 68868 := by omega
  have h2 : 32 + 32 * B_in ≤ 3584 := by omega
  have h3 : (4 * (B_in * B_in) + 19584) * (32 + 32 * B_in) ≤ 68868 * 3584 :=
    Nat.mul_le_mul h1 h2
  have h4 : 4 * ((4 * (B_in * B_in) + 19584) * (32 + 32 * B_in)) ≤ 4 * (68868 * 3584) :=
    Nat.mul_le_mul_left 4 h3
  rw [show 17 * 48 * 4 * (2 ^ 1 - 1) * 6 = 19584 by norm_num,
    show 0 + 4 * 8 * 1 = 32 by norm_num,
    show 4 * B_in * B_in = 4 * (B_in * B_in) from mul_assoc ..,
    show 4 * 8 = 32 by norm_num,
    show (powTableVec (fun B₁ B₂ => 4 * B₁ * B₂ + 19584) 1
      (4 * (B_in * B_in) + 19584) 1)[1] = 4 * (B_in * B_in) + 19584 from rfl, mul_assoc 4]
  omega

-- W1a: Closed `σ = 1` fair-coin `< 1` witnesses for all four PSI failure games (`m = 2, t = 17`,
-- `ζ = 2, k = 2, r = 2, α = 2, q = 2 ^ 48, q % 17 = 1, B = 6`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 2 ^ 48
    (slotPSIBGVFailureGame (m := 2) (q := q) (by decide) 2 psiNoise_hprim 1 48 2 2
      psiNoiseMasks psiNoiseBins (PMF.uniformOfFintype _) psiNoiseCoinLaw psiNoiseCoinLaw
      psiNoiseU).succProbability < 1 ∧
    (slotPSIBFVFailureGame (m := 2) (q := q) (by decide) 2 psiNoise_hprim 1 48 2 2
      psiNoiseMasks psiNoiseBins psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseCoinLaw
      psiNoiseU).succProbability < 1 ∧
    (slotPSIPartitionedBGVFailureGame (m := 2) (q := q) (α := 2) (by decide) 2 psiNoise_hprim
      1 48 2 2 psiNoisePMasks psiNoiseChunks (PMF.uniformOfFintype _) psiNoiseCoinLaw
      psiNoiseCoinLaw psiNoiseU).succProbability < 1 ∧
    (slotPSIPartitionedBFVFailureGame (m := 2) (q := q) (α := 2) (by decide) 2 psiNoise_hprim
      1 48 2 2 psiNoisePMasks psiNoiseChunks psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseCoinLaw
      psiNoiseU).succProbability < 1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hsub : ∀ _ : Fin 4, HasSubgaussianMGF (fun x => (psiNoiseCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hlt (x : ℝ≥0) (hx : (x : ℝ) < 1) : x < 1 := by exact_mod_cast hx
  have ht := psiNoise_tail_le
  have hlen1 (row col : Fin 2) : (psiNoiseBins row col).length < 2 * 2 := by
    fin_cases row <;> fin_cases col <;> decide
  have hmask1 (row col : Fin 2) : psiNoiseMasks row col ≠ 0 := by
    fin_cases row <;> fin_cases col <;> decide
  have hlenP (c row col : Fin 2) : (psiNoiseChunks c row col).length < 2 * 2 := by
    fin_cases c <;> fin_cases row <;> fin_cases col <;> decide
  have hmaskP (c row col : Fin 2) : psiNoisePMasks c row col ≠ 0 := by
    fin_cases c <;> fin_cases row <;> fin_cases col <;> decide
  have hg := succProbability_slotPSIBGVFailureGame_le_of_subgaussian
    (m := 2) (q := 2 ^ 48) (b := 1) (ℓ := 48) (B_ksk := 6) (B_in := 6) (k := 2) (r := 2)
    (by decide) 2 psiNoise_hprim psiNoiseMasks psiNoiseBins (fun _ => by decide)
    (PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ => hsub) psiNoiseU
    hlen1 hmask1 (psiNoise_bgv_hdec (by omega))
  have hf := succProbability_slotPSIBFVFailureGame_le_of_subgaussian
    (m := 2) (q := 2 ^ 48) (b := 1) (ℓ := 48) (B_ksk := 6) (B_s := 6) (B_in := 6) (k := 2) (r := 2)
    (by decide) 2 psiNoise_hprim psiNoiseMasks psiNoiseBins (fun _ => by decide)
    (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ => hsub) psiNoiseU
    hlen1 hmask1 (psiNoise_bfv_hdec (by omega))
  have hpg := succProbability_slotPSIPartitionedBGVFailureGame_le_of_subgaussian
    (m := 2) (q := 2 ^ 48) (α := 2) (b := 1) (ℓ := 48) (B_ksk := 6) (B_in := 6) (k := 2) (r := 2)
    (by decide) 2 psiNoise_hprim psiNoisePMasks psiNoiseChunks (fun _ _ => by decide)
    (PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ _ => hsub) psiNoiseU
    hlenP hmaskP (fun _ => psiNoise_bgv_hdec (by omega))
  have hpf := succProbability_slotPSIPartitionedBFVFailureGame_le_of_subgaussian
    (m := 2) (q := 2 ^ 48) (α := 2) (b := 1) (ℓ := 48) (B_ksk := 6) (B_s := 6) (B_in := 6)
    (k := 2) (r := 2) (by decide) 2 psiNoise_hprim psiNoisePMasks psiNoiseChunks
    (fun _ _ => by decide)
    (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) psiNoiseCoin 1 (fun _ _ => hsub) psiNoiseU
    hlenP hmaskP (fun _ => psiNoise_bfv_hdec (by omega))
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have hact : (2 : ℕ) ≠ 0 ∧ (2 : ℕ) ≠ 0 ∧ (2 < 2 ∨ 1 < 2) := by decide
  have hkr : 1 < 2 * 2 := by decide
  have hnn : (0 : ℝ) ≤ 4 * (2 * Real.exp (-(49 / 2))) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.exp_nonneg _))
  norm_num at ht
  refine ⟨lt_of_le_of_lt hg (hlt _ ?_), lt_of_le_of_lt hf (hlt _ ?_),
    lt_of_le_of_lt hpg (hlt _ ?_), lt_of_le_of_lt hpf (hlt _ ?_)⟩ <;>
    (simp only [ite_eq_left hact, ite_eq_left hkr, ite_eq_right h20]
     push_cast
     norm_num
     rw [max_eq_left hnn]
     linarith)

-- W1b: Closed exact `= 1` true-target noise-shift failure witnesses for all four PSI failure games
-- (`q = 2 ^ 48, q % 17 = 1 ≠ 0`, flipping query slot `(0, 0)` from member `7` to non-member `6`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 2 ^ 48
    let bfvShift : Negacyclic ℤ 4 :=
      (BFV.delta q 17 : ℤ) • BFV.plainLift ((batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17)
        psiNoise_hprim).symm (psiNoiseU' - psiNoiseU))
    (slotPSIBGVFailureGame (m := 2) (q := q) (by decide) 2 psiNoise_hprim 1 48 2 2
      psiNoiseMasks psiNoiseBins (PMF.uniformOfFintype _)
      (psiNoiseCoinLaw.map (· + ((q / 17 : ℕ) : ℤ) • 1)) psiNoiseCoinLaw
      psiNoiseU).succProbability = 1 ∧
    (slotPSIBFVFailureGame (m := 2) (q := q) (by decide) 2 psiNoise_hprim 1 48 2 2
      psiNoiseMasks psiNoiseBins psiNoiseCoinLaw
      (psiNoiseCoinLaw.map (· + bfvShift)) psiNoiseCoinLaw
      psiNoiseU).succProbability = 1 ∧
    (slotPSIPartitionedBGVFailureGame (m := 2) (q := q) (α := 2) (by decide) 2 psiNoise_hprim
      1 48 2 2 psiNoisePMasks psiNoiseChunks (PMF.uniformOfFintype _)
      (psiNoiseCoinLaw.map (· + ((q / 17 : ℕ) : ℤ) • 1)) psiNoiseCoinLaw
      psiNoiseU).succProbability = 1 ∧
    (slotPSIPartitionedBFVFailureGame (m := 2) (q := q) (α := 2) (by decide) 2 psiNoise_hprim
      1 48 2 2 psiNoisePMasks psiNoiseChunks psiNoiseCoinLaw
      (psiNoiseCoinLaw.map (· + bfvShift)) psiNoiseCoinLaw
      psiNoiseU).succProbability = 1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have ht := psiNoise_coin_tail_zero (B := 6) (by decide)
  have hbgv_ne :
      let u' := fun row col => psiNoiseU row col -
        ((2 ^ 48 : ℕ) : ZMod 17) * batchEquiv (m := 2) (by decide) 2 psiNoise_hprim
          (castPoly (q := 17) (1 : Negacyclic ℤ 4)) row col
      ∃ row col, (psiNoiseBins row col).length < 2 * 2 ∧ psiNoiseMasks row col ≠ 0 ∧
        decide (u' row col ∈ psiNoiseBins row col) ≠
          decide (psiNoiseU row col ∈ psiNoiseBins row col) :=
    ⟨0, ⟨0, by decide⟩, by decide, by decide, by
      simp only [map_one, Pi.one_apply, mul_one]
      decide⟩
  have hbgv_pne :
      let u' := fun row col => psiNoiseU row col -
        ((2 ^ 48 : ℕ) : ZMod 17) * batchEquiv (m := 2) (by decide) 2 psiNoise_hprim
          (castPoly (q := 17) (1 : Negacyclic ℤ 4)) row col
      ∃ row col, (∀ c, (psiNoiseChunks c row col).length < 2 * 2) ∧
        (∀ c, psiNoisePMasks c row col ≠ 0) ∧
        decide (∃ c : Fin 2, u' row col ∈ psiNoiseChunks c row col) ≠
          decide (∃ c : Fin 2, psiNoiseU row col ∈ psiNoiseChunks c row col) :=
    ⟨0, ⟨0, by decide⟩, fun c => by fin_cases c <;> decide,
      fun c => by fin_cases c <;> decide, by
        simp only [map_one, Pi.one_apply, mul_one]
        decide⟩
  exact ⟨succProbability_slotPSIBGVFailureGame_shift_eq_one
      (m := 2) (q := 2 ^ 48) (b := 1) (ℓ := 48) (B_ksk := 6) (B_in := 6) (k := 2) (r := 2)
      (by decide) 2 psiNoise_hprim psiNoiseMasks psiNoiseBins (fun _ => by decide)
      (PMF.uniformOfFintype _) psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseU 1
      Negacyclic.abs_one_coeffs_le hbgv_ne
      (psiNoise_bgv_hdec (by norm_num)) (fun _ => ht) (fun _ => ht),
    succProbability_slotPSIBFVFailureGame_shift_eq_one
      (m := 2) (q := 2 ^ 48) (b := 1) (ℓ := 48) (B_ksk := 6) (B_s := 6) (B_in := 6)
      (k := 2) (r := 2)
      (by decide) 2 psiNoise_hprim psiNoiseMasks psiNoiseBins (fun _ => by decide)
      psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseU psiNoiseU'
      ⟨0, ⟨0, by decide⟩, by decide, by decide, by decide⟩
      (psiNoise_bfv_hdec (by norm_num)) (fun _ => ht) (fun _ => ht) (fun _ => ht),
    succProbability_slotPSIPartitionedBGVFailureGame_shift_eq_one
      (m := 2) (q := 2 ^ 48) (α := 2) (b := 1) (ℓ := 48) (B_ksk := 6) (B_in := 6) (k := 2) (r := 2)
      (by decide) 2 psiNoise_hprim psiNoisePMasks psiNoiseChunks (fun _ => by decide)
      (PMF.uniformOfFintype _) psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseU 1
      Negacyclic.abs_one_coeffs_le hbgv_pne
      (psiNoise_bgv_hdec (by norm_num)) (fun _ => ht) (fun _ => ht),
    succProbability_slotPSIPartitionedBFVFailureGame_shift_eq_one
      (m := 2) (q := 2 ^ 48) (α := 2) (b := 1) (ℓ := 48) (B_ksk := 6) (B_s := 6) (B_in := 6)
      (k := 2) (r := 2) (by decide) 2 psiNoise_hprim psiNoisePMasks psiNoiseChunks
      (fun _ => by decide) psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseU psiNoiseU'
      ⟨0, ⟨0, by decide⟩, fun c => by fin_cases c <;> decide,
        fun c => by fin_cases c <;> decide, by decide⟩
      (psiNoise_bfv_hdec (by norm_num)) (fun _ => ht) (fun _ => ht) (fun _ => ht)⟩

-- W2: Closed boundary witnesses checking `α = 0` (collapsing to `≤ 0` with constant-one tails),
-- `k = 2, r = 1` (skipping `rlk` with `δ_rlk = 1`), and `k = 1, r = 1` (dropping `δ_in, δ_rlk`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let bins1 : Fin 2 → Fin 2 → List (ZMod 17) := fun _ _ => [7]
    let bins0 : Fin 2 → Fin 2 → List (ZMod 17) := fun _ _ => []
    (slotPSIPartitionedBGVFailureGame (m := 2) (q := 17) (α := 0) (by decide) 2 psiNoise_hprim
      0 0 2 2 Fin.elim0 Fin.elim0 (PMF.uniformOfFintype _) psiNoiseCoinLaw psiNoiseCoinLaw
      psiNoiseU).succProbability ≤ 0 ∧
    (slotPSIPartitionedBFVFailureGame (m := 2) (q := 17) (α := 0) (by decide) 2 psiNoise_hprim
      0 0 2 2 Fin.elim0 Fin.elim0 psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseCoinLaw
      psiNoiseU).succProbability ≤ 0 ∧
    (slotPSIBGVFailureGame (m := 2) (q := 2 ^ 16) (by decide) 2 psiNoise_hprim 0 0 2 1
      psiNoiseMasks bins1 (PMF.uniformOfFintype _) psiNoiseCoinLaw psiNoiseCoinLaw
      psiNoiseU).succProbability ≤ 0 ∧
    (slotPSIBFVFailureGame (m := 2) (q := 2 ^ 16) (by decide) 2 psiNoise_hprim 0 0 1 1
      psiNoiseMasks bins0 psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseCoinLaw
      psiNoiseU).succProbability ≤ 0 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h1 := psiNoise_coin_tail_zero (B := 1) (by decide)
  have hmask1 (row col : Fin 2) : psiNoiseMasks row col ≠ 0 := by
    fin_cases row <;> fin_cases col <;> decide
  have hpg := succProbability_slotPSIPartitionedBGVFailureGame_le
    (m := 2) (q := 17) (α := 0) (b := 0) (ℓ := 0) (B_ksk := 0) (B_in := 0) (k := 2) (r := 2)
    (by decide) 2 psiNoise_hprim Fin.elim0 Fin.elim0 (fun h => absurd rfl h)
    (PMF.uniformOfFintype _) psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseU
    (fun c => c.elim0) (fun c => c.elim0) (fun h => absurd rfl h) 1 1
    (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hpf := succProbability_slotPSIPartitionedBFVFailureGame_le
    (m := 2) (q := 17) (α := 0) (b := 0) (ℓ := 0) (B_ksk := 0) (B_s := 0) (B_in := 0) (k := 2)
    (r := 2) (by decide) 2 psiNoise_hprim Fin.elim0 Fin.elim0 (fun h => absurd rfl h)
    psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseU
    (fun c => c.elim0) (fun c => c.elim0) (fun h => absurd rfl h) 1 1 1
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hg21 := succProbability_slotPSIBGVFailureGame_le
    (m := 2) (q := 2 ^ 16) (b := 0) (ℓ := 0) (B_ksk := 0) (B_in := 1) (k := 2) (r := 1)
    (by decide) 2 psiNoise_hprim psiNoiseMasks (fun _ _ => [7]) (fun h => absurd h (by decide))
    (PMF.uniformOfFintype _) psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseU
    (fun _ _ => by decide) hmask1 (by decide) 0 1 (fun _ => h1) (fun h => absurd h (by decide))
  have hf11 := succProbability_slotPSIBFVFailureGame_le
    (m := 2) (q := 2 ^ 16) (b := 0) (ℓ := 0) (B_ksk := 0) (B_s := 0) (B_in := 0) (k := 1) (r := 1)
    (by decide) 2 psiNoise_hprim psiNoiseMasks (fun _ _ => []) (fun h => absurd h (by decide))
    psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseCoinLaw psiNoiseU
    (fun _ _ => by decide) hmask1 (by decide) 1 1 1
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  exact ⟨by simpa using hpg, by simpa using hpf, by simpa using hg21, by simpa using hf11⟩

end Cslib.Crypto.RLWE.SlotBatching
