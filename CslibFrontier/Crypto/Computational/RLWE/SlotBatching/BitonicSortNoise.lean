/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.BitonicSort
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Packed SIMD Bitonic Sorting in BGV and BFV

Extends `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BitonicSort.lean` with a shared
key-bundle sampling law, probabilistic decoding-error games, sub-Gaussian coefficient tail bounds,
and exact `= 1` noise-shift failure theorems for oblivious packed SIMD Batcher bitonic sorting in
both BGV (`c = t`) and BFV (`c = 1`) over the `2 × (2 ^ m / 2)` CRT slot encoding (`batchEquiv`)
(background: [Batcher1968], [BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012],
[GentryHaleviSmart2012], [Hoeffding1963], [SmartVercauteren2014], [Vershynin2018]):

1. **Shared key-bundle law (`slotBitonicKeyLaw`)**: when `1 < m`, samples one `c`-scaled
   relinearization key `rlk` and `2 * (m - 1)` `c`-scaled Galois rotation keys (`rotFwd`,
   `rotBwd`) independently via `RLWE.kskLaw` and `Probability.PMF.pi` (`2 * m - 1` keys total);
   when `¬ 1 < m`, returns dummy zero keys without sampling or charging key-switching error tails.
2. **Decoding-error games (`bgvBitonicSortDecodeErrorGame`, `bfvBitonicSortDecodeErrorGame`)**:
   sample a secret `s`, keys from `slotBitonicKeyLaw`, uniform mask `a`, and input error `e` from
   `inErrLaw`; encrypt `(batchEquiv hm ζ hprim).symm u`; evaluate `slotBitonicSortBGV` or
   `slotBitonicSortBFV`; decrypt; and return `true` iff any slot in either row disagrees with
   `Cslib.BitonicSort.sort ZMod.val (m - 1) asc`.
3. **Guarded tail union bounds, sub-Gaussian specializations, and exact `= 1` shift failure**:
   - `succProbability_bgvBitonicSortDecodeErrorGame_le` bounds failure by
     `δ_in + if 1 < m then (2 * m - 1) * ℓ * δ_ksk else 0` with zero secret tail (matching the
     secret-bound-free BGV noise bound); `hq_decomp`, `hksk`, and `hrng` are guarded on `1 < m →`.
   - `succProbability_bfvBitonicSortDecodeErrorGame_le` bounds failure by
     `δ_in + if 1 < m then δ_s + (2 * m - 1) * ℓ * δ_ksk else 0`, guarding `hq_decomp`, `hs`,
     `hksk`, and `hrng` on `1 < m →`.
   - `succProbability_{bgv,bfv}BitonicSortDecodeErrorGame_le_of_subgaussian` specialize to
     independent finite sub-Gaussian coordinate laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`
     without positivity side conditions on `σ_*`.
   - `succProbability_{bgv,bfv}BitonicSortDecodeErrorGame_shift_eq_one` establish exact failure
     probability `1` with no divisibility assumption on `q` (for BGV, `hne` forces `¬ t ∣ q`) and no
     half-range assumption on the shifted plaintext `u'`, via `BGV.phase_encrypt_add_shift` and
     exact `BFV.delta q t`-scaled `plainLift` shift together with the unconditional
     `{bgv,bfv}_batchEquiv_decrypt_slotBitonicSort_perm` theorems.

## Scope

* Reuses `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BitonicSort.lean`
  (`{bgv,bfv}_batchEquiv_decrypt_slotBitonicSort`,
  `{bgv,bfv}_batchEquiv_decrypt_slotBitonicSort_perm`),
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean`
  (`toOuterMeasure_scaledKskLaw_bind_le`, `toOuterMeasure_pi_scaledKskLaw_bind_le`), and
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean` (`toOuterMeasure_polyOfCoeffLaw_le`).
* `[NeZero q]` is required on `slotBitonicKeyLaw` and both games (by
  `PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))` and `RLWE.kskLaw`), while the six public
  theorems derive it from `hdec`. At `m = 1`, `Fin 2 × Fin 1` has two live slots, so `hin` and
  `hdec` remain live while `hq_decomp`, `hs` (BFV), `hksk`, and `hrng` drop out.
* Total-division convention: in the sub-Gaussian corollaries, no positivity hypothesis is imposed
  on `σ_in`, `σ_ksk`, or `σ_s : ℝ≥0`. At `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound matching
  `HasSubgaussianMGF`.
* Computational RLWE/KDM security, circular key privacy, cross-row sorting, RNS/NTT execution,
  and bootstrapping between layers are out of scope. No asymptotic runtime claim is proved.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.SlotBitonicKeys`: named key-bundle structure (`rlk`, `rotFwd`,
  `rotBwd`) for packed SIMD bitonic sorting.
* `Cslib.Crypto.RLWE.SlotBatching.slotBitonicKeyLaw`: shared `c`-scaled `SlotBitonicKeys`
  key-bundle law sampling `2 * m - 1` keys when `1 < m` and returning dummy zero keys otherwise.
* `Cslib.Crypto.RLWE.SlotBatching.bgvBitonicSortDecodeErrorGame`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvBitonicSortDecodeErrorGame`: probabilistic decoding-error
  `Game`s for `slotBitonicSortBGV` and `slotBitonicSortBFV` across both hypercube rows.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvBitonicSortDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvBitonicSortDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvBitonicSortDecodeErrorGame_shift_eq_one`:
  BGV tail union bound, sub-Gaussian specialization, and exact `= 1` noise-shift failure.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvBitonicSortDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvBitonicSortDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvBitonicSortDecodeErrorGame_shift_eq_one`:
  BFV tail union bound, sub-Gaussian specialization, and exact `= 1` noise-shift failure.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], AFIPS Spring Joint
  Computer Conference, pp. 307–314, 1968.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  Article 13, pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.BitonicSort Cslib.Crypto Cslib.Crypto.RLWE
open Cslib.ForMathlib.Polynomial.FiniteFieldCompare
open Probability ProbabilityTheory
open scoped BigOperators NNReal

/-! ### 1. Shared Key-Bundle Law and Decoding-Error Games -/

/-- Named key bundle for packed SIMD bitonic sorting: one relinearization key `rlk`, `m - 1`
forward Galois rotation keys `rotFwd`, and `m - 1` backward Galois rotation keys `rotBwd`. -/
structure SlotBitonicKeys (m q ℓ : ℕ) where
  /-- Relinearization key encrypting `s ^ 2`. -/
  rlk : KeySwitchKey (2 ^ m) q ℓ
  /-- Forward Galois rotation keys for shifts `5 ^ (2 ^ r)`. -/
  rotFwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ
  /-- Backward Galois rotation keys for shifts `5 ^ (2 ^ (m - 1) - 2 ^ r)`. -/
  rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ

/-- Shared `c`-scaled key-bundle law for packed bitonic sorting (`c = t` for BGV, `c = 1` for
BFV): when `1 < m`, samples one relinearization key and `2 * (m - 1)` forward/backward rotation
keys independently via `RLWE.kskLaw` and `Probability.PMF.pi` (`2 * m - 1` keys total); when
`¬ 1 < m`, returns dummy zero keys without sampling. -/
@[expose] noncomputable def slotBitonicKeyLaw {m q : ℕ} [NeZero q] (b ℓ c : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m)) (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (SlotBitonicKeys m q ℓ) :=
  if 1 < m then do
    let err := kskErrLaw.map fun e => castPoly (q := q) ((c : ℤ) • e)
    let rlk ← kskLaw ℓ b err s (s ^ 2)
    let rotFwd ← Probability.PMF.pi fun r : Fin (m - 1) =>
      kskLaw ℓ b err s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
    let rotBwd ← Probability.PMF.pi fun r : Fin (m - 1) =>
      kskLaw ℓ b err s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
    return ⟨rlk, rotFwd, rotBwd⟩
  else
    return ⟨⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩

/-- Probabilistic decoding-error `Game` for packed SIMD BGV bitonic sorting (`slotBitonicSortBGV`):
samples `s ← secretLaw` (no secret bound required), `t`-scaled keys from `slotBitonicKeyLaw`,
uniform mask `a`, and input error `e ← inErrLaw`; encrypts `(batchEquiv hm ζ hprim).symm u`; runs
`slotBitonicSortBGV`; and returns `true` iff any decrypted slot disagrees with
`Cslib.BitonicSort.sort ZMod.val (m - 1) asc`. -/
@[expose] noncomputable def bgvBitonicSortDecodeErrorGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (asc : Bool) : Game := do
  let s ← secretLaw
  let keys ← slotBitonicKeyLaw b ℓ t s kskErrLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e ← inErrLaw
  let ct := BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)
  let dec := batchEquiv hm ζ hprim
    (BGV.decrypt t s (slotBitonicSortBGV hm ζ hprim b ℓ keys.rlk keys.rotFwd keys.rotBwd asc ct))
  have hh : arity (m - 1) = 2 ^ m / 2 :=
    (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
  return decide (∃ row col, dec row col ≠
    sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col))

/-- Probabilistic decoding-error `Game` for packed SIMD BFV bitonic sorting (`slotBitonicSortBFV`):
samples `s ← secretLaw`, unscaled (`c = 1`) keys from `slotBitonicKeyLaw`, uniform mask `a`, and
input error `e ← inErrLaw`; encrypts `(batchEquiv hm ζ hprim).symm u`; runs `slotBitonicSortBFV`;
and returns `true` iff any decrypted slot disagrees with
`Cslib.BitonicSort.sort ZMod.val (m - 1) asc`. -/
@[expose] noncomputable def bfvBitonicSortDecodeErrorGame {m t : ℕ} (q : ℕ) [Fact t.Prime]
    [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ)
    (secretLaw inErrLaw kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (asc : Bool) : Game := do
  let s ← secretLaw
  let keys ← slotBitonicKeyLaw b ℓ 1 (castPoly s) kskErrLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e ← inErrLaw
  let ct := BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)
  let dec := batchEquiv hm ζ hprim
    (BFV.decrypt t (castPoly s)
      (slotBitonicSortBFV hm ζ hprim b ℓ keys.rlk keys.rotFwd keys.rotBwd asc ct))
  have hh : arity (m - 1) = 2 ^ m / 2 :=
    (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
  return decide (∃ row col, dec row col ≠
    sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col))

/-! ### 2. Shared Key-Bundle and Game Peeling Helpers -/

private theorem toOuterMeasure_slotBitonicKeyLaw_bind_le {β : Type*} {m q b ℓ c B_ksk : ℕ}
    [NeZero q] (s : Negacyclic (ZMod q) (2 ^ m)) (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (δ_ksk : ℝ≥0)
    (hksk : 1 < m → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (ev : Set β) (cont : SlotBitonicKeys m q ℓ → PMF β) {errRest : ℝ≥0}
    (hgood : ∀ rlk rotFwd rotBwd,
      (1 < m → ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (s ^ 2) rlk (fun j => (c : ℤ) • e j) ∧ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) →
      (1 < m → ∀ r : Fin (m - 1), ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
          (rotFwd r) (fun j => (c : ℤ) • e j) ∧ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) →
      (1 < m → ∀ r : Fin (m - 1), ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
          (rotBwd r) (fun j => (c : ℤ) • e j) ∧ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) →
      (cont ⟨rlk, rotFwd, rotBwd⟩).toOuterMeasure ev ≤ errRest) :
    ((slotBitonicKeyLaw b ℓ c s kskErrLaw).bind cont).toOuterMeasure ev ≤
      (((if 1 < m then ((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) else 0) +
        errRest : ℝ≥0) : ENNReal) := by
  by_cases hm1 : 1 < m
  · simp only [slotBitonicKeyLaw, hm1, ↓reduceIte, pmf_norm]
    have hr : (((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) + errRest : ℝ≥0) =
        (ℓ : ℝ≥0) * δ_ksk + (((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) +
          (((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) + errRest)) := by
      have hcnt : (2 * m - 1 : ℕ) = 1 + (m - 1) + (m - 1) := by omega
      rw [hcnt]
      push_cast
      ring
    rw [hr]
    refine toOuterMeasure_scaledKskLaw_bind_le c kskErrLaw s (s ^ 2) (hksk hm1) ev _
      (errRest := ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) +
        (((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) + errRest))
      fun rlk hrlk => ?_
    refine (toOuterMeasure_pi_scaledKskLaw_bind_le (q := fun _ => q) (ℓ := fun _ => ℓ)
      (fun _ => b) c B_ksk (fun _ => kskErrLaw) (fun _ => s)
      (fun r : Fin (m - 1) => galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
      (fun _ => δ_ksk) (fun _ => hksk hm1) ev _
      (errRest := ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) + errRest)
      fun rotFwd hF => ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    refine (toOuterMeasure_pi_scaledKskLaw_bind_le (q := fun _ => q) (ℓ := fun _ => ℓ)
      (fun _ => b) c B_ksk (fun _ => kskErrLaw) (fun _ => s)
      (fun r : Fin (m - 1) =>
        galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
      (fun _ => δ_ksk) (fun _ => hksk hm1) ev _ (errRest := errRest) fun rotBwd hB =>
        hgood rlk rotFwd rotBwd (fun _ => hrlk) (fun _ => hF) (fun _ => hB)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  · simp only [slotBitonicKeyLaw, hm1, ↓reduceIte, pmf_norm, zero_add]
    exact hgood _ _ _ (fun h => absurd h hm1) (fun h => absurd h hm1) (fun h => absurd h hm1)

private theorem toOuterMeasure_bitonicGame_bind_le {α : Type*} {m q b ℓ c B_in B_ksk : ℕ}
    [NeZero q] (secretLaw : PMF α) (sOf : α → Negacyclic (ZMod q) (2 ^ m)) (P_s : α → Prop)
    (inErrLaw kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (ev : Set Bool) (δ_s δ_in δ_ksk : ℝ≥0)
    (hs : 1 < m → secretLaw.toOuterMeasure {s | ¬ P_s s} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : 1 < m → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (pred : α → KeySwitchKey (2 ^ m) q ℓ → (Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) →
      Negacyclic (ZMod q) (2 ^ m) → Negacyclic ℤ (2 ^ m) → Bool)
    (hgood : ∀ s rlk rotFwd rotBwd a e,
      (1 < m → P_s s) →
      (1 < m → ∃ e_r : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (sOf s) (sOf s ^ 2) rlk (fun j => (c : ℤ) • e_r j) ∧
          ∀ j i, |(e_r j).coeffs i| ≤ (B_ksk : ℤ)) →
      (1 < m → ∀ r : Fin (m - 1), ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (sOf s) (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (sOf s))
          (rotFwd r) (fun j => (c : ℤ) • e_f j) ∧ ∀ j i, |(e_f j).coeffs i| ≤ (B_ksk : ℤ)) →
      (1 < m → ∀ r : Fin (m - 1), ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (sOf s)
          (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) (sOf s))
          (rotBwd r) (fun j => (c : ℤ) • e_b j) ∧ ∀ j i, |(e_b j).coeffs i| ≤ (B_ksk : ℤ)) →
      (∀ i, |e.coeffs i| ≤ (B_in : ℤ)) →
      pred s rlk rotFwd rotBwd a e ∉ ev) :
    (secretLaw.bind fun s =>
      (slotBitonicKeyLaw b ℓ c (sOf s) kskErrLaw).bind fun keys =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          inErrLaw.bind fun e => PMF.pure (pred s keys.rlk keys.rotFwd keys.rotBwd a e)
      ).toOuterMeasure ev ≤
      ((δ_in + (if 1 < m then δ_s + ((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) else 0) :
        ℝ≥0) : ENNReal) := by
  have hinner (s : α) (hPs : 1 < m → P_s s) :
      ((slotBitonicKeyLaw b ℓ c (sOf s) kskErrLaw).bind fun keys =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          inErrLaw.bind fun e => PMF.pure (pred s keys.rlk keys.rotFwd keys.rotBwd a e)
        ).toOuterMeasure ev ≤
        (((if 1 < m then ((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) else 0) + δ_in :
          ℝ≥0) : ENNReal) :=
    toOuterMeasure_slotBitonicKeyLaw_bind_le (sOf s) kskErrLaw δ_ksk hksk ev _
      fun rlk rotFwd rotBwd hrlk hF hB =>
        PMF.toOuterMeasure_bind_le _ _ _ fun a =>
          ((PMF.toOuterMeasure_bind_le_add inErrLaw _ _ ev 0 fun e _ he => by
            have hnot := hgood s rlk rotFwd rotBwd a e hPs hrlk hF hB (not_not.mp he)
            simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]).trans
              (add_le_add hin le_rfl)).trans_eq (by simp)
  by_cases hm1 : 1 < m
  · have hr : δ_in + (δ_s + ((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk)) =
        δ_s + (((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) + δ_in) := by ring
    simp only [hm1, ↓reduceIte, hr, ENNReal.coe_add]
    exact (PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev _ fun s _ hPs => by
      simpa only [hm1, ↓reduceIte, ENNReal.coe_add] using hinner s fun _ => not_not.mp hPs).trans
      (add_le_add (hs hm1) le_rfl)
  · simp only [hm1, ↓reduceIte, add_zero]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s => ?_
    simpa only [hm1, ↓reduceIte, zero_add] using hinner s fun h => absurd h hm1

private theorem choose_bitonic_ksk_err {m q b ℓ c B_ksk : ℕ}
    {s : Negacyclic (ZMod q) (2 ^ m)} {rlk : KeySwitchKey (2 ^ m) q ℓ}
    {rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ}
    (hrlk : 1 < m → ∃ e_r : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (s ^ 2) rlk (fun j => (c : ℤ) • e_r j) ∧ ∀ j i, |(e_r j).coeffs i| ≤ (B_ksk : ℤ))
    (hF : 1 < m → ∀ r : Fin (m - 1), ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
        (rotFwd r) (fun j => (c : ℤ) • e_f j) ∧ ∀ j i, |(e_f j).coeffs i| ≤ (B_ksk : ℤ))
    (hB : 1 < m → ∀ r : Fin (m - 1), ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
        (rotBwd r) (fun j => (c : ℤ) • e_b j) ∧ ∀ j i, |(e_b j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
      (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)),
      (1 < m → IsKSK b s (s ^ 2) rlk fun j => (c : ℤ) • e_rlk j) ∧
      (1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) ∧
      (1 < m → ∀ r : Fin (m - 1),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
          (rotFwd r) fun j => (c : ℤ) • eFwd r j) ∧
      (1 < m → ∀ r : Fin (m - 1),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
          (rotBwd r) fun j => (c : ℤ) • eBwd r j) ∧
      (1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ (B_ksk : ℤ)) ∧
      (1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ (B_ksk : ℤ)) := by
  by_cases hm1 : 1 < m
  · obtain ⟨e_rlk, hr1, hr2⟩ := hrlk hm1
    choose eFwd hf1 hf2 using hF hm1
    choose eBwd hb1 hb2 using hB hm1
    exact ⟨e_rlk, eFwd, eBwd, fun _ => hr1, fun _ => hr2, fun _ => hf1, fun _ => hb1,
      fun _ => hf2, fun _ => hb2⟩
  · exact ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun h => absurd h hm1, fun h => absurd h hm1,
      fun h => absurd h hm1, fun h => absurd h hm1, fun h => absurd h hm1, fun h => absurd h hm1⟩

private theorem exists_ne_sort_of_perm {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (asc : Bool)
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (out : Fin (2 ^ m / 2) → ZMod t)
    (row : Fin 2) (col : Fin (2 ^ m / 2))
    (hperm :
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      (List.ofFn fun i : Fin (arity (m - 1)) => out (finCongr hh i)).Perm
        (List.ofFn fun i : Fin (arity (m - 1)) => u' row (finCongr hh i)))
    (hne :
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      sort ZMod.val (m - 1) asc (fun i => u' row (finCongr hh i)) ((finCongr hh).symm col) ≠
        sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col)) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    ∃ c, out c ≠ sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i))
      ((finCongr hh).symm c) := by
  intro hh
  by_contra hall
  push Not at hall
  let f := fun i : Fin (arity (m - 1)) => u row (finCongr hh i)
  let f' := fun i : Fin (arity (m - 1)) => u' row (finCongr hh i)
  have hfn : (fun i => out (finCongr hh i)) = sort ZMod.val (m - 1) asc f :=
    funext fun i => (hall (finCongr hh i)).trans (by simp [f])
  have hpm : (List.ofFn (sort ZMod.val (m - 1) asc f')).Perm
      (List.ofFn (sort ZMod.val (m - 1) asc f)) := by
    dsimp only at hperm
    rw [hfn] at hperm
    exact (sort_perm ZMod.val (m - 1) asc f').trans hperm.symm
  let R (a b : ZMod t) : Prop := if asc then a.val ≤ b.val else b.val ≤ a.val
  have hpw (g : Fin (arity (m - 1)) → ZMod t) :
      (List.ofFn (sort ZMod.val (m - 1) asc g)).Pairwise R :=
    List.pairwise_ofFn.mpr fun _ _ hij => by
      have hs := sort_sorted ZMod.val (m - 1) asc g
      cases asc <;> simpa only [R, Bool.false_eq_true, ↓reduceIte, Function.comp_apply] using
        hs hij.le
  have heq_l : List.ofFn (sort ZMod.val (m - 1) asc f') =
      List.ofFn (sort ZMod.val (m - 1) asc f) :=
    hpm.eq_of_pairwise (fun _ _ _ _ h1 h2 => by
      cases asc <;> simp only [R, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · exact ZMod.val_injective t (le_antisymm h2 h1)
      · exact ZMod.val_injective t (le_antisymm h1 h2)) (hpw f') (hpw f)
  exact hne (congrFun (List.ofFn_inj.mp heq_l) ((finCongr hh).symm col))

/-! ### 3. BGV Tail Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift Failure -/

/-- Guarded tail union bound for `bgvBitonicSortDecodeErrorGame`: charges zero secret tail and
charges `(2 * m - 1) * ℓ * δ_ksk` only when `1 < m`, guarding `hq_decomp`, `hksk`, and `hrng` on
`1 < m →`. -/
theorem succProbability_bgvBitonicSortDecodeErrorGame_le {m t q b ℓ B_ksk B_in : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq_decomp : 1 < m → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (asc : Bool)
    (hrng : 1 < m → ∀ row col, (u row col).val ≤ (t - 1) / 2)
    (hdec : 2 * slotBitonicSortBGVNoise m t b ℓ B_ksk (t / 2 + t * B_in) < q)
    (δ_in δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : 1 < m → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bgvBitonicSortDecodeErrorGame hm ζ hprim b ℓ secretLaw inErrLaw kskErrLaw u
      asc).succProbability ≤
      δ_in + if 1 < m then ((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) else 0 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have h := toOuterMeasure_bitonicGame_bind_le (c := t) (B_in := B_in) (B_ksk := B_ksk)
    secretLaw id (fun _ => True) inErrLaw kskErrLaw {true} 0 δ_in δ_ksk (fun _ => by simp) hin hksk
    (fun s rlk rotFwd rotBwd a e =>
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      decide (∃ row col, batchEquiv hm ζ hprim
        (BGV.decrypt t s (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc
          (BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)))) row col ≠
        sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col)))
    fun s rlk rotFwd rotBwd a e _ hrlk hF hB he => by
      obtain ⟨e_rlk, eFwd, eBwd, hr1, hr2, hf1, hb1, hf2, hb2⟩ :=
        choose_bitonic_ksk_err hrlk hF hB
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
      intro row col
      exact bgv_batchEquiv_decrypt_slotBitonicSort hm ζ hprim b ℓ B_ksk (t / 2 + t * B_in) asc
        s rlk e_rlk rotFwd rotBwd eFwd eBwd hq_decomp hr1 hr2 hf1 hb1 hf2 hb2
        (BGV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u)) u _
        (BGV.phase_encrypt t s a e _)
        (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
        (BGV.abs_encrypt_phase_le _ he) hdec row (fun hm1 => hrng hm1 row) col
  simpa only [bgvBitonicSortDecodeErrorGame, id, pmf_norm, zero_add] using h

/-- Independent sub-Gaussian tail specialization for `bgvBitonicSortDecodeErrorGame` with no
positivity conditions on `σ_in, σ_ksk : ℝ≥0` (total-division convention at `σ = 0`). -/
theorem succProbability_bgvBitonicSortDecodeErrorGame_le_of_subgaussian
    {m t q b ℓ B_ksk B_in : ℕ} [Fact t.Prime]
    {Ω_in Ω_ksk : Type*} [Finite Ω_in] [Finite Ω_ksk]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq_decomp : 1 < m → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (μ_ksk : Fin (2 ^ m) → PMF Ω_ksk) (val_ksk : Ω_ksk → ℤ) (σ_ksk : ℝ≥0)
    (hsub_ksk : 1 < m → ∀ i,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (asc : Bool)
    (hrng : 1 < m → ∀ row col, (u row col).val ≤ (t - 1) / 2)
    (hdec : 2 * slotBitonicSortBGVNoise m t b ℓ B_ksk (t / 2 + t * B_in) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bgvBitonicSortDecodeErrorGame hm ζ hprim b ℓ secretLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      u asc).succProbability ≤
      tail B_in σ_in +
        if 1 < m then ((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_ksk) else 0 :=
  succProbability_bgvBitonicSortDecodeErrorGame_le hm ζ hprim hq_decomp secretLaw _ _ u asc
    hrng hdec _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in hsub_in)
    (fun hm1 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hm1))

/-- Exact `= 1` noise-shift failure for `bgvBitonicSortDecodeErrorGame` with no divisibility
assumption on `q` (`hne` forces `¬ t ∣ q`) and no half-range assumption on the shifted plaintext:
shifting `inErrLaw` by `((q / t : ℕ) : ℤ) • u_shift` (with `‖u_shift‖_∞ ≤ 1`) via
`BGV.phase_encrypt_add_shift` moves the plaintext to
`u' row col = u row col - (q : ZMod t) * batchEquiv (castPoly u_shift) row col`, forcing failure
probability `1` whenever `sort` disagrees on `u'` vs `u`. -/
theorem succProbability_bgvBitonicSortDecodeErrorGame_shift_eq_one {m t q b ℓ B_ksk B_in : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq_decomp : 1 < m → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (asc : Bool)
    (u_shift : Negacyclic ℤ (2 ^ m)) (hu_shift : ∀ i, |u_shift.coeffs i| ≤ 1)
    (hne :
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      let u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t := fun row col =>
        u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) u_shift) row col
      ∃ row col,
        sort ZMod.val (m - 1) asc (fun i => u' row (finCongr hh i)) ((finCongr hh).symm col) ≠
        sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col))
    (hdec : 2 * slotBitonicSortBGVNoise m t b ℓ B_ksk (t / 2 + t * B_in + q % t) < q)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hksk : 1 < m → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bgvBitonicSortDecodeErrorGame hm ζ hprim b ℓ secretLaw
      (inErrLaw.map (· + ((q / t : ℕ) : ℤ) • u_shift)) kskErrLaw u asc).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  let u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t := fun row col =>
    u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) u_shift) row col
  have hm_eq : (batchEquiv hm ζ hprim).symm u - (q : ZMod t) • castPoly u_shift =
      (batchEquiv hm ζ hprim).symm u' := by
    apply (batchEquiv hm ζ hprim).injective
    funext row col
    rw [map_sub, Nat.cast_smul_eq_nsmul, map_nsmul, Pi.sub_apply, Pi.smul_apply,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, nsmul_eq_mul]
    simp only [u', Pi.sub_apply, Pi.mul_apply, Pi.natCast_def]
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have h := toOuterMeasure_bitonicGame_bind_le (c := t) (B_in := B_in) (B_ksk := B_ksk)
    secretLaw id (fun _ => True) inErrLaw kskErrLaw {false} 0 0 0 (fun _ => by simp) hin hksk
    (fun s rlk rotFwd rotBwd a e =>
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      decide (∃ row col, batchEquiv hm ζ hprim
        (BGV.decrypt t s (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc
          (BGV.encrypt t s a (e + ((q / t : ℕ) : ℤ) • u_shift)
            ((batchEquiv hm ζ hprim).symm u)))) row col ≠
        sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col)))
    fun s rlk rotFwd rotBwd a e _ hrlk hF hB he => by
      obtain ⟨e_rlk, eFwd, eBwd, hr1, hr2, hf1, hb1, hf2, hb2⟩ :=
        choose_bitonic_ksk_err hrlk hF hB
      obtain ⟨hph, hmod, hv⟩ := BGV.phase_encrypt_add_shift (t := t) s a e u_shift he hu_shift _
      obtain ⟨row, col, hne_rc⟩ := hne
      have hperm := bgv_batchEquiv_decrypt_slotBitonicSort_perm hm ζ hprim b ℓ B_ksk
        (t / 2 + t * B_in + q % t) asc s rlk e_rlk rotFwd rotBwd eFwd eBwd hq_decomp
        hr1 hr2 hf1 hb1 hf2 hb2
        (BGV.encrypt t s a (e + ((q / t : ℕ) : ℤ) • u_shift) ((batchEquiv hm ζ hprim).symm u))
        u' _ hph (hmod.trans hm_eq) hv hdec row
      simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
      exact ⟨row, exists_ne_sort_of_perm hm asc u u' _ row col hperm hne_rc⟩
  simpa only [bgvBitonicSortDecodeErrorGame, id, pmf_norm, mul_zero, add_zero, ite_self,
    ENNReal.coe_zero] using h

/-! ### 4. BFV Tail Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift Failure -/

private theorem bfv_sort_eq_of_scaled_ksk {m t q b ℓ B_ksk B_s B_in : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq_decomp : 1 < m → q ≤ 2 ^ (ℓ * b)) (asc : Bool)
    (s : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m)) (e : Negacyclic ℤ (2 ^ m))
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hPs : 1 < m → ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hrlk : 1 < m → ∃ e_r : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b (castPoly s) (castPoly s ^ 2) rlk (fun j => ((1 : ℕ) : ℤ) • e_r j) ∧
        ∀ j i, |(e_r j).coeffs i| ≤ (B_ksk : ℤ))
    (hF : 1 < m → ∀ r : Fin (m - 1), ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b (castPoly s) (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotFwd r) (fun j => ((1 : ℕ) : ℤ) • e_f j) ∧ ∀ j i, |(e_f j).coeffs i| ≤ (B_ksk : ℤ))
    (hB : 1 < m → ∀ r : Fin (m - 1), ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b (castPoly s)
        (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotBwd r) (fun j => ((1 : ℕ) : ℤ) • e_b j) ∧ ∀ j i, |(e_b j).coeffs i| ≤ (B_ksk : ℤ))
    (he : ∀ i, |e.coeffs i| ≤ (B_in : ℤ))
    (hrng : 1 < m → ∀ row col, (u row col).val ≤ (t - 1) / 2)
    (hdec : 2 * (t * slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B_in + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s) (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc
        (BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)))) row col =
      sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col) := by
  obtain ⟨e_rlk, eFwd, eBwd, hr1, hr2, hf1, hb1, hf2, hb2⟩ := choose_bitonic_ksk_err hrlk hF hB
  exact bfv_batchEquiv_decrypt_slotBitonicSort hm ζ hprim b ℓ B_ksk B_s B_in asc
    s rlk e_rlk rotFwd rotBwd eFwd eBwd hq_decomp hPs
    (fun hm1 => by simpa only [Nat.cast_one, one_zsmul] using hr1 hm1) hr2
    (fun hm1 r => by simpa only [Nat.cast_one, one_zsmul] using hf1 hm1 r)
    (fun hm1 r => by simpa only [Nat.cast_one, one_zsmul] using hb1 hm1 r)
    hf2 hb2 (BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)) u e
    (BFV.phase_encrypt t _ a e _) he hdec row (fun hm1 => hrng hm1 row) col

/-- Guarded tail union bound for `bfvBitonicSortDecodeErrorGame`: charges
`δ_s + (2 * m - 1) * ℓ * δ_ksk` only when `1 < m`, guarding `hq_decomp`, `hs`, `hksk`, and `hrng`
on `1 < m →`. -/
theorem succProbability_bfvBitonicSortDecodeErrorGame_le {m t q b ℓ B_ksk B_s B_in : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq_decomp : 1 < m → q ≤ 2 ^ (ℓ * b))
    (secretLaw inErrLaw kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (asc : Bool)
    (hrng : 1 < m → ∀ row col, (u row col).val ≤ (t - 1) / 2)
    (hdec : 2 * (t * slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B_in + (q % t) * (t - 1)) < q)
    (δ_s δ_in δ_ksk : ℝ≥0)
    (hs : 1 < m → secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : 1 < m → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bfvBitonicSortDecodeErrorGame q hm ζ hprim b ℓ secretLaw inErrLaw kskErrLaw u
      asc).succProbability ≤
      δ_in + if 1 < m then δ_s + ((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * δ_ksk) else 0 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have h := toOuterMeasure_bitonicGame_bind_le (c := 1) (B_in := B_in) (B_ksk := B_ksk)
    secretLaw castPoly (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) inErrLaw kskErrLaw {true}
    δ_s δ_in δ_ksk hs hin hksk
    (fun s rlk rotFwd rotBwd a e =>
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      decide (∃ row col, batchEquiv hm ζ hprim
        (BFV.decrypt t (castPoly s) (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc
          (BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u)))) row col ≠
        sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col)))
    fun s rlk rotFwd rotBwd a e hPs hrlk hF hB he => by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
      intro row col
      exact bfv_sort_eq_of_scaled_ksk hm ζ hprim hq_decomp asc s a e rlk rotFwd rotBwd u
        hPs hrlk hF hB he hrng hdec row col
  simpa only [bfvBitonicSortDecodeErrorGame, pmf_norm] using h

/-- Independent sub-Gaussian tail specialization for `bfvBitonicSortDecodeErrorGame` with no
positivity conditions on `σ_s, σ_in, σ_ksk : ℝ≥0` (total-division convention at `σ = 0`). -/
theorem succProbability_bfvBitonicSortDecodeErrorGame_le_of_subgaussian
    {m t q b ℓ B_ksk B_s B_in : ℕ} [Fact t.Prime]
    {Ω_s Ω_in Ω_ksk : Type*} [Finite Ω_s] [Finite Ω_in] [Finite Ω_ksk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq_decomp : 1 < m → q ≤ 2 ^ (ℓ * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : 1 < m → ∀ i,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (μ_ksk : Fin (2 ^ m) → PMF Ω_ksk) (val_ksk : Ω_ksk → ℤ) (σ_ksk : ℝ≥0)
    (hsub_ksk : 1 < m → ∀ i,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (asc : Bool)
    (hrng : 1 < m → ∀ row col, (u row col).val ≤ (t - 1) / 2)
    (hdec : 2 * (t * slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B_in + (q % t) * (t - 1)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bfvBitonicSortDecodeErrorGame q hm ζ hprim b ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      u asc).succProbability ≤
      tail B_in σ_in +
        if 1 < m then
          tail B_s σ_s + ((2 * m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_ksk)
        else 0 :=
  succProbability_bfvBitonicSortDecodeErrorGame_le hm ζ hprim hq_decomp _ _ _ u asc
    hrng hdec _ _ _
    (fun hm1 => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hm1))
    (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in hsub_in)
    (fun hm1 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hm1))

/-- Exact `= 1` noise-shift failure for `bfvBitonicSortDecodeErrorGame` with no divisibility
assumption on `q` and no half-range assumption on `u'`: shifting `inErrLaw` by
`BFV.delta q t • (plainLift m' - plainLift m)` shifts the encrypted plaintext from `u` to `u'`,
forcing failure probability `1` whenever `sort` disagrees on `u'` vs `u`. -/
theorem succProbability_bfvBitonicSortDecodeErrorGame_shift_eq_one {m t q b ℓ B_ksk B_s B_in : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq_decomp : 1 < m → q ≤ 2 ^ (ℓ * b))
    (secretLaw inErrLaw kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (asc : Bool)
    (hne :
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      ∃ row col,
        sort ZMod.val (m - 1) asc (fun i => u' row (finCongr hh i)) ((finCongr hh).symm col) ≠
        sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col))
    (hdec : 2 * (t * slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B_in + (q % t) * (t - 1)) < q)
    (hs : 1 < m → secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hksk : 1 < m → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) •
      (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
        BFV.plainLift ((batchEquiv hm ζ hprim).symm u))
    (bfvBitonicSortDecodeErrorGame q hm ζ hprim b ℓ secretLaw (inErrLaw.map (shift + ·))
      kskErrLaw u asc).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  dsimp only
  let shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) •
    (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
      BFV.plainLift ((batchEquiv hm ζ hprim).symm u))
  have henc (s a : Negacyclic (ZMod q) (2 ^ m)) (e : Negacyclic ℤ (2 ^ m)) :
      BFV.encrypt t s a (shift + e) ((batchEquiv hm ζ hprim).symm u) =
      BFV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u') := by
    simp only [BFV.encrypt, shift]
    congr 3
    rw [smul_sub]
    abel
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have h := toOuterMeasure_bitonicGame_bind_le (c := 1) (B_in := B_in) (B_ksk := B_ksk)
    secretLaw castPoly (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) inErrLaw kskErrLaw {false}
    0 0 0 hs hin hksk
    (fun s rlk rotFwd rotBwd a e =>
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      decide (∃ row col, batchEquiv hm ζ hprim
        (BFV.decrypt t (castPoly s) (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc
          (BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u')))) row col ≠
        sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col)))
    fun s rlk rotFwd rotBwd a e hPs hrlk hF hB he => by
      obtain ⟨e_rlk, eFwd, eBwd, hr1, hr2, hf1, hb1, hf2, hb2⟩ :=
        choose_bitonic_ksk_err hrlk hF hB
      obtain ⟨row, col, hne_rc⟩ := hne
      have hperm := bfv_batchEquiv_decrypt_slotBitonicSort_perm hm ζ hprim b ℓ B_ksk B_s B_in asc
        s rlk e_rlk rotFwd rotBwd eFwd eBwd hq_decomp hPs
        (fun hm1 => by simpa only [Nat.cast_one, one_zsmul] using hr1 hm1) hr2
        (fun hm1 r => by simpa only [Nat.cast_one, one_zsmul] using hf1 hm1 r)
        (fun hm1 r => by simpa only [Nat.cast_one, one_zsmul] using hb1 hm1 r)
        hf2 hb2 (BFV.encrypt t (castPoly s) a e ((batchEquiv hm ζ hprim).symm u')) u' e
        (BFV.phase_encrypt t _ a e _) he hdec row
      simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
      exact ⟨row, exists_ne_sort_of_perm hm asc u u' _ row col hperm hne_rc⟩
  simpa only [bfvBitonicSortDecodeErrorGame, pmf_norm, show ∀ s a e,
    BFV.encrypt t s a ((BFV.delta q t : ℤ) •
      (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
        BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + e) ((batchEquiv hm ζ hprim).symm u) =
    BFV.encrypt t s a e ((batchEquiv hm ζ hprim).symm u') from henc,
    mul_zero, add_zero, ite_self, ENNReal.coe_zero] using h

/-! ### 5. Closed Non-Degenerate and Boundary Witnesses -/

private noncomputable def bitonicCoinLaw : PMF (Negacyclic ℤ 4) :=
  (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => if ω i then 1 else -1

private theorem bitonicCoinLaw_tail_zero {B : ℕ} (hB : 1 ≤ B) :
    bitonicCoinLaw.toOuterMeasure {p | ¬ ∀ i : Fin 4, |p.coeffs i| ≤ (B : ℤ)} ≤ 0 :=
  (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp => by
    rw [bitonicCoinLaw, PMF.support_map] at hp
    obtain ⟨ω, -, rfl⟩ := hp
    exact not_not.mpr fun i => by
      cases h : ω i <;> simp [h] <;> omega).le

private theorem two_pow_513_mod_17 : 2 ^ 513 % 17 = 2 := by
  have hk : 513 = 8 * 64 + 1 := by decide
  rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, show 2 ^ 8 % 17 = 1 from rfl,
    one_pow, Nat.one_mod, one_mul]
  decide

private theorem bitonicTail_bfv_lt_one :
    let tail := Real.toNNReal (((2 ^ 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))
    tail + (tail + ((2 * 2 - 1 : ℕ) : ℝ≥0) * ((513 : ℝ≥0) * tail)) < 1 := by
  intro tail
  refine NNReal.coe_lt_coe.mp ?_
  have h18 := Real.exp_le_half_pow 18 (x := -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    (by norm_num)
  have hnn : 0 ≤ (((2 ^ 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) := by positivity
  simp only [tail, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
    Real.coe_toNNReal _ hnn]
  norm_num at h18 ⊢
  linarith

private theorem bitonicTail_lt_one :
    let tail := Real.toNNReal (((2 ^ 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))
    tail + ((2 * 2 - 1 : ℕ) : ℝ≥0) * ((513 : ℝ≥0) * tail) < 1 :=
  (add_le_add_right (le_add_self) _).trans_lt bitonicTail_bfv_lt_one

private theorem bgvPow513_le {Bd : ℕ} (hBd : Bd ≤ 2 ^ 24) :
    ∀ n : ℕ, 1 ≤ n → BGV.bgvPowNoise (2 ^ 2) 17 1 513 5 Bd n ≤ 2 ^ (27 * n - 3)
  | 0, hn => by omega
  | 1, _ => by
    rw [BGV.bgvPowNoise.eq_2]
    exact hBd
  | n + 2, _ => by
    let h := (n + 2) / 2
    have hh : 1 ≤ h := by omega
    have hadd {x k : ℕ} (hx : x ≤ 2 ^ k) (hk : 18 ≤ k) :
        x + 17 * 513 * 2 ^ 2 * (2 ^ 1 - 1) * 5 ≤ 2 ^ (k + 1) := by
      have hks : 17 * 513 * 2 ^ 2 * (2 ^ 1 - 1) * 5 ≤ 2 ^ 18 := by norm_num
      exact (Nat.add_le_add hx (hks.trans (Nat.pow_le_pow_right two_pos hk))).trans_eq
        (by rw [← two_mul, ← pow_succ'])
    have hih := bgvPow513_le hBd h hh
    have hsq := hadd ((Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 2) hih) hih).trans_eq (by
      rw [← Nat.pow_add, ← Nat.pow_add])) (by omega)
    rw [BGV.bgvPowNoise.eq_3]
    dsimp only
    split_ifs
    · exact hsq.trans_eq (congrArg (2 ^ ·) (by omega))
    · exact (hadd ((Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 2) hsq) hBd).trans_eq (by
        rw [← Nat.pow_add, ← Nat.pow_add])) (by omega)).trans_eq (congrArg (2 ^ ·) (by omega))

private theorem bgvOddSum513_le {Bd M : ℕ}
    (hpow : ∀ n, 1 ≤ n → n ≤ 16 → BGV.bgvPowNoise (2 ^ 2) 17 1 513 5 Bd n ≤ M) :
    ∀ n, n ≤ 8 → BGV.bgvOddSumNoise (2 ^ 2) 17 1 513 5 Bd (signPolyCoeff 17) n ≤ n * 8 * M
  | 0, _ => by simp [BGV.bgvOddSumNoise]
  | n + 1, hn => by
    rw [BGV.bgvOddSumNoise]
    split_ifs
    · exact (bgvOddSum513_le hpow n (by omega)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ n)))
    · exact (Nat.add_le_add (bgvOddSum513_le hpow n (by omega))
        (Nat.mul_le_mul ((ZMod.natAbs_valMinAbs_le _).trans (by decide : _ ≤ 8))
          (hpow (2 * n + 1) (by omega) (by omega)))).trans_eq (by ring)

private theorem bgvStage513_lt {Bv : ℕ} (hBv : Bv ≤ 17 / 2 + 17 * 5 + 2) :
    2 * slotBitonicSortBGVNoise 2 17 1 513 5 Bv < 2 ^ 513 := by
  set Bd := partnerCtBGVNoise 2 17 1 513 5 Bv + Bv
  have hBd : Bd ≤ 2 ^ 24 := by
    dsimp only [Bd, partnerCtBGVNoise]
    omega
  have hpow (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
      BGV.bgvPowNoise (2 ^ 2) 17 1 513 5 Bd n ≤ 2 ^ 429 :=
    (bgvPow513_le hBd n hn1).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hpow3 {a b c d : ℕ} (h : a + b + c = d) : 2 ^ a * 2 ^ b * 2 ^ c = 2 ^ d := by
    rw [← Nat.pow_add, ← Nat.pow_add, h]
  have hpow3r {a b c d : ℕ} (h : a + (b + c) = d) : 2 ^ a * (2 ^ b * 2 ^ c) = 2 ^ d := by
    rw [← Nat.pow_add, ← Nat.pow_add, h]
  have hpow2 {a b c : ℕ} (h : a + b = c) : 2 ^ a * 2 ^ b = 2 ^ c := by rw [← Nat.pow_add, h]
  have hlt : BGV.bgvLtNoise (2 ^ 2) 17 1 513 5 Bv
      (partnerCtBGVNoise 2 17 1 513 5 Bv) ≤ 2 ^ 440 := by
    dsimp only [BGV.bgvLtNoise, BGV.bgvSignNoise]
    have hinv : (2 : ZMod 17)⁻¹.valMinAbs.natAbs ≤ 2 ^ 3 :=
      (ZMod.natAbs_valMinAbs_le (2 : ZMod 17)⁻¹).trans (by decide)
    have hle2 (P : ℕ) : 8 * 8 * P + P = 65 * P := by ring
    have hsum : BGV.bgvOddSumNoise (2 ^ 2) 17 1 513 5 Bd (signPolyCoeff 17) 8 +
        BGV.bgvPowNoise (2 ^ 2) 17 1 513 5 Bd 16 ≤ 2 ^ 8 * 2 ^ 429 :=
      ((Nat.add_le_add (bgvOddSum513_le hpow 8 le_rfl) (hpow 16 (by omega) le_rfl)).trans_eq
        (hle2 (2 ^ 429))).trans (Nat.mul_le_mul_right _ (by decide : 65 ≤ 2 ^ 8))
    exact (Nat.mul_le_mul hinv hsum).trans_eq (hpow3r (by decide))
  have hsel : 17 / 2 + 2 ^ 2 * (17 / 2) *
      BGV.bgvLtNoise (2 ^ 2) 17 1 513 5 Bv (partnerCtBGVNoise 2 17 1 513 5 Bv) ≤ 2 ^ 446 := by
    have h8 : 17 / 2 ≤ 2 ^ 445 :=
      (by decide : 17 / 2 ≤ 2 ^ 4).trans (pow_le_pow_right₀ (by norm_num) (by decide : 4 ≤ 445))
    have hm : 2 ^ 2 * (17 / 2) *
        BGV.bgvLtNoise (2 ^ 2) 17 1 513 5 Bv (partnerCtBGVNoise 2 17 1 513 5 Bv) ≤ 2 ^ 445 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 2) (by decide : 17 / 2 ≤ 2 ^ 3))
        hlt).trans_eq (hpow3 (by decide))
    exact (Nat.add_le_add h8 hm).trans_eq (by
      rw [← two_mul, ← pow_succ', show 445 + 1 = 446 by rfl])
  rw [slotBitonicSortBGVNoise, show numBitonicLayers (2 - 1) = 1 by decide]
  dsimp only [slotBitonicRunBGVNoise, slotBitonicStageBGVNoise, BGV.bgvSelectNoise]
  have hks : 17 * 513 * 2 ^ 2 * (2 ^ 1 - 1) * 5 ≤ 2 ^ 472 :=
    (by norm_num : 17 * 513 * 2 ^ 2 * (2 ^ 1 - 1) * 5 ≤ 2 ^ 18).trans
      (pow_le_pow_right₀ (by norm_num) (by decide : 18 ≤ 472))
  have hBv2 : Bv ≤ 2 ^ 472 :=
    (by omega : Bv ≤ 2 ^ 7).trans (pow_le_pow_right₀ (by norm_num) (by decide : 7 ≤ 472))
  have hmul : 2 ^ 2 * (17 / 2 + 2 ^ 2 * (17 / 2) *
      BGV.bgvLtNoise (2 ^ 2) 17 1 513 5 Bv (partnerCtBGVNoise 2 17 1 513 5 Bv)) * Bd ≤ 2 ^ 472 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 2) hsel) hBd).trans_eq (hpow3 (by decide))
  have h3 (P : ℕ) : P + (P + P) = 3 * P := by ring
  have hsum : slotBitonicStageBGVNoise 2 17 1 513 5 Bv ≤ 2 ^ 474 :=
    ((Nat.add_le_add hBv2 (Nat.add_le_add hmul hks)).trans_eq (h3 _)).trans
      ((Nat.mul_le_mul_right _ (by decide : 3 ≤ 2 ^ 2)).trans_eq (hpow2 (by decide)))
  have h2 : 2 * slotBitonicStageBGVNoise 2 17 1 513 5 Bv ≤ 2 ^ 475 :=
    (Nat.mul_le_mul_left 2 hsum).trans_eq (by
      simpa only [pow_one] using hpow2 (a := 1) (b := 474) (c := 475) (by decide))
  exact lt_of_le_of_lt h2 (pow_lt_pow_right₀ (by norm_num : 1 < 2) (by decide : 475 < 513))

private theorem bfvMul513_le {B₁ B₂ C₁ C₂ : ℕ} (h1 : B₁ ≤ C₁) (h2 : B₂ ≤ C₂)
    (hC1 : C₁ ≤ 2 ^ 140) (hC2 : C₂ ≤ 2 ^ 100) :
    BFV.mulNoise (2 ^ 2) 17 (2 ^ 513) 1 513 5 5 B₁ B₂ ≤ 1024 * (C₁ + C₂) + 14000 := by
  have hq : BFV.tensorNoiseBound (2 ^ 2) 17 (2 ^ 513) 5 B₁ B₂ ≤
      ((812 * (C₁ + C₂) + 3300 : ℕ) : ℚ) := by
    dsimp only [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
    rw [two_pow_513_mod_17]
    have hsum : (B₁ : ℚ) + B₂ ≤ C₁ + C₂ := by exact_mod_cast Nat.add_le_add h1 h2
    have hn : 17 * 2 ^ 2 * B₁ * B₂ ≤ 2 ^ 513 :=
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 68 (h1.trans hC1)) (h2.trans hC2)).trans
        ((Nat.mul_le_mul_right (2 ^ 100) (Nat.mul_le_mul_right (2 ^ 140)
          (by decide : 68 ≤ 2 ^ 7))).trans_eq (by rw [← Nat.pow_add, ← Nat.pow_add]))).trans
        (pow_le_pow_right₀ (by norm_num) (by decide : 247 ≤ 513))
    have hdiv : ((17 : ℕ) : ℚ) / ((2 ^ 513 : ℕ) : ℚ) * (((2 ^ 2 : ℕ) : ℚ) * B₁ * B₂) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by exact_mod_cast pow_pos two_pos 513)]
      exact_mod_cast (by ring : 17 * (2 ^ 2 * B₁ * B₂) = 17 * 2 ^ 2 * B₁ * B₂) ▸ hn
    have hcast : ((812 * (C₁ + C₂) + 3300 : ℕ) : ℚ) = 812 * (C₁ + C₂) + 3300 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [show ((2 ^ 2 : ℕ) : ℚ) * ((17 : ℕ) * (((2 ^ 2 * 5 + 3) / 2 : ℕ) : ℚ) +
          ((17 - 1 : ℕ) : ℚ)) = 812 by norm_num,
      show (2 : ℚ) * ((2 : ℕ) : ℚ) * ((2 ^ 2 : ℕ) : ℚ) * ((17 - 1 : ℕ) : ℚ) *
          (1 + (((2 ^ 2 * 5 + 3) / 2 : ℕ) : ℚ)) = 3072 by norm_num,
      show ((1 + 2 ^ 2 * 5 + (2 ^ 2) ^ 2 * 5 ^ 2 : ℕ) : ℚ) = 421 by norm_num, hcast]
    linarith
  have hfl := Nat.floor_le_of_le hq
  dsimp only [BFV.mulNoise]
  rw [show 513 * 2 ^ 2 * (2 ^ 1 - 1) * 5 = 10260 by decide]
  omega

private theorem bfvPow513_le {Bd : ℕ} (hBd : Bd ≤ 2 ^ 21) :
    ∀ n : ℕ, n ≤ 16 → BFV.bfvPowNoise (2 ^ 2) 17 (2 ^ 513) 1 513 5 5 Bd n ≤
      2 ^ (21 + 24 * Nat.log2 n)
  | 0, _ => by
    rw [BFV.bfvPowNoise.eq_1]
    norm_num
  | 1, _ => (BFV.bfvPowNoise.eq_2 ..).symm ▸ hBd.trans (Nat.pow_le_pow_right two_pos (by omega))
  | n + 2, hn => by
    have hstep {a b : ℕ} (hab : b ≤ a) (ha : 14 ≤ a) :
        1024 * (2 ^ a + 2 ^ b) + 14000 ≤ 2 ^ (a + 12) := by
      have h14 := (by decide : 14000 ≤ 2 ^ 14).trans (Nat.pow_le_pow_right two_pos ha)
      nlinarith [Nat.pow_le_pow_right two_pos hab, show 2 ^ (a + 12) = 4096 * 2 ^ a by
        rw [Nat.pow_add, mul_comm]]
    have hlg : Nat.log2 (n + 2) = Nat.log2 ((n + 2) / 2) + 1 := by
      conv_lhs => rw [Nat.log2_def]
      simp
    have hlg_le := Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega : (n + 2) / 2 ≠ 0)).mpr
      (by omega : (n + 2) / 2 < 2 ^ 4))
    have hih := bfvPow513_le hBd ((n + 2) / 2) (by omega)
    have hsq := (bfvMul513_le hih hih (Nat.pow_le_pow_right two_pos (by omega))
      (Nat.pow_le_pow_right two_pos (by omega))).trans (hstep le_rfl (by omega))
    rw [BFV.bfvPowNoise.eq_3]
    split_ifs
    · exact hsq.trans (Nat.pow_le_pow_right two_pos (by omega))
    · exact ((bfvMul513_le hsq hBd (Nat.pow_le_pow_right two_pos (by omega))
        (Nat.pow_le_pow_right two_pos (by omega : 21 ≤ 100))).trans
        (hstep (by omega) (by omega))).trans_eq (congrArg (2 ^ ·) (by omega))

private theorem bfvOddSum513_le {Bd M : ℕ}
    (hpow : ∀ n, n ≤ 16 → BFV.bfvPowNoise (2 ^ 2) 17 (2 ^ 513) 1 513 5 5 Bd n ≤ M) :
    ∀ n, n ≤ 8 → BFV.bfvOddSumNoise (2 ^ 2) 17 (2 ^ 513) 1 513 5 5 Bd (signPolyCoeff 17) n ≤
      n * (16 * M + 34)
  | 0, _ => by simp [BFV.bfvOddSumNoise]
  | n + 1, hn => by
    rw [BFV.bfvOddSumNoise]
    split_ifs
    · exact (bfvOddSum513_le hpow n (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    · dsimp only [BFV.bfvScalarMulNoise]
      rw [two_pow_513_mod_17, add_assoc]
      have hcv := Nat.le_of_lt_succ (ZMod.val_lt (signPolyCoeff 17 n))
      have := Nat.mul_le_mul hcv (hpow (2 * n + 1) (by omega))
      exact (Nat.add_le_add (bfvOddSum513_le hpow n (by omega))
        (by omega : _ ≤ 16 * M + 34)).trans_eq (Nat.succ_mul n (16 * M + 34)).symm

private theorem bfvStage513_lt :
    2 * (17 * slotBitonicSortBFVNoise 2 17 (2 ^ 513) 1 513 5 5 5 + (2 ^ 513 % 17) * (17 - 1)) <
      2 ^ 513 := by
  set Bd := partnerCtBFVNoise 2 17 (2 ^ 513) 1 513 5 5 + 5 + 2
  have hBd : Bd ≤ 2 ^ 21 := by
    rw [show Bd = partnerCtBFVNoise 2 17 (2 ^ 513) 1 513 5 5 + 5 + 2 from rfl,
      partnerCtBFVNoise, two_pow_513_mod_17]
    norm_num
  have hpow (n : ℕ) (hn16 : n ≤ 16) :
      BFV.bfvPowNoise (2 ^ 2) 17 (2 ^ 513) 1 513 5 5 Bd n ≤ 2 ^ 117 :=
    (bfvPow513_le hBd n hn16).trans (Nat.pow_le_pow_right two_pos (by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · linarith [Nat.lt_succ_iff.mp ((Nat.log2_lt hpos.ne').mpr (by omega : n < 2 ^ 5))]))
  have hlt : BFV.bfvLtNoise (2 ^ 2) 17 (2 ^ 513) 1 513 5 5 5
      (partnerCtBFVNoise 2 17 (2 ^ 513) 1 513 5 5) ≤ 2 ^ 130 := by
    dsimp only [BFV.bfvLtNoise, BFV.bfvSignNoise, BFV.bfvScalarMulNoise]
    rw [two_pow_513_mod_17, show (17 - 1) / 2 = 8 from rfl, show 17 - 1 = 16 from rfl]
    have hv := Nat.le_of_lt_succ (ZMod.val_lt (2 : ZMod 17)⁻¹)
    nlinarith [show ((2 : ZMod 17)⁻¹.val - 1) * 2 ≤ 30 by omega,
      bfvOddSum513_le hpow 8 le_rfl, hpow 16 le_rfl,
      (by decide : 274 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right two_pos (by decide : 9 ≤ 117)),
      show (2 ^ 130 : ℕ) = 2 ^ 13 * 2 ^ 117 by rw [← Nat.pow_add]]
  have hsel : 2 ^ 2 * (17 / 2) * (BFV.bfvLtNoise (2 ^ 2) 17 (2 ^ 513) 1 513 5 5 5
      (partnerCtBFVNoise 2 17 (2 ^ 513) 1 513 5 5) + 2) + 2 ≤ 2 ^ 136 := by
    nlinarith [Nat.pow_le_pow_right two_pos (by decide : 7 ≤ 130),
      show (2 ^ 136 : ℕ) = 64 * 2 ^ 130 by rw [show (64 : ℕ) = 2 ^ 6 by decide, ← Nat.pow_add]]
  rw [slotBitonicSortBFVNoise, show numBitonicLayers (2 - 1) = 1 by decide]
  dsimp only [slotBitonicRunBFVNoise, slotBitonicStageBFVNoise, BFV.bfvSelectNoise]
  rw [two_pow_513_mod_17]
  have hout := bfvMul513_le hsel hBd (Nat.pow_le_pow_right two_pos (by decide))
    (Nat.pow_le_pow_right two_pos (by decide))
  refine lt_of_le_of_lt ?_ (pow_lt_pow_right₀ (by norm_num : 1 < 2) (by decide : 154 < 513))
  nlinarith [Nat.pow_le_pow_right two_pos (by decide : 21 ≤ 136),
    show (2 ^ 154 : ℕ) = 2 ^ 18 * 2 ^ 136 by rw [← Nat.pow_add]]

private theorem witQ_neZero : NeZero (2 ^ 513) :=
  ⟨Nat.ne_of_gt (pow_pos two_pos 513)⟩

-- W1a (`< 1` BGV sub-Gaussian witness at `m = 2, t = 17, ζ = 9, q = 2 ^ 513, b = 1, ℓ = 513`,
-- `q % 17 = 2 ≠ 0`, `σ = 1` fair `±1` coins, non-sorted rows `![5, 2]` and `![7, 1]`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := fun row col =>
      if row.val = 0 then (![5, 2] : Fin 2 → ZMod 17) col
      else (![7, 1] : Fin 2 → ZMod 17) col
    let P (q : ℕ) [NeZero q] : Prop :=
      q % 17 ≠ 0 ∧
        (bgvBitonicSortDecodeErrorGame (m := 2) (t := 17) (q := q) (by decide) 9 hprim 1 513
          (PMF.uniformOfFintype _) bitonicCoinLaw bitonicCoinLaw u true).succProbability < 1
    @P (2 ^ 513) witQ_neZero := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim u P
  suffices h : ∀ (q : ℕ) [NeZero q], q % 17 = 2 →
      2 * slotBitonicSortBGVNoise 2 17 1 513 5 (17 / 2 + 17 * 5) < q → q ≤ 2 ^ 513 → P q from
    @h (2 ^ 513) witQ_neZero two_pow_513_mod_17 (bgvStage513_lt (by decide)) le_rfl
  intro q _ hmod hdec hq_len
  have hsg : ∀ _ : Fin (2 ^ 2),
      HasSubgaussianMGF (fun x : Bool => ((if x then (1 : ℤ) else -1 : ℤ) : ℝ))
        ((1 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_bgvBitonicSortDecodeErrorGame_le_of_subgaussian
    (m := 2) (t := 17) (q := q) (b := 1) (ℓ := 513) (B_ksk := 5) (B_in := 5) (by decide) 9 hprim
    (fun _ => by rwa [mul_one]) (PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype Bool)
    (fun x => if x then 1 else -1) 1 hsg (fun _ => PMF.uniformOfFintype Bool)
    (fun x => if x then 1 else -1) 1 (fun _ => hsg) u true
    (fun _ row col => by fin_cases row <;> fin_cases col <;> decide) hdec
  simp only [show (1 : ℕ) < 2 by decide, ↓reduceIte] at hle
  exact ⟨hmod.trans_ne (by decide), hle.trans_lt bitonicTail_lt_one⟩

-- W1b (`< 1` BFV sub-Gaussian witness at `m = 2, t = 17, ζ = 9, q = 2 ^ 513, b = 1, ℓ = 513`,
-- `q % 17 = 2 ≠ 0`, `σ = 1` fair `±1` coins, non-sorted rows `![5, 2]` and `![7, 1]`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := fun row col =>
      if row.val = 0 then (![5, 2] : Fin 2 → ZMod 17) col
      else (![7, 1] : Fin 2 → ZMod 17) col
    let P (q : ℕ) [NeZero q] : Prop :=
      q % 17 ≠ 0 ∧
        (bfvBitonicSortDecodeErrorGame q (m := 2) (t := 17) (by decide) 9 hprim 1 513
          bitonicCoinLaw bitonicCoinLaw bitonicCoinLaw u true).succProbability < 1
    @P (2 ^ 513) witQ_neZero := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim u P
  suffices h : ∀ (q : ℕ) [NeZero q], q % 17 = 2 →
      2 * (17 * slotBitonicSortBFVNoise 2 17 q 1 513 5 5 5 + (q % 17) * (17 - 1)) < q →
      q ≤ 2 ^ 513 → P q from
    @h (2 ^ 513) witQ_neZero two_pow_513_mod_17 bfvStage513_lt le_rfl
  intro q _ hmod hdec hq_len
  have hsg : ∀ _ : Fin (2 ^ 2),
      HasSubgaussianMGF (fun x : Bool => ((if x then (1 : ℤ) else -1 : ℤ) : ℝ))
        ((1 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_bfvBitonicSortDecodeErrorGame_le_of_subgaussian
    (m := 2) (t := 17) (q := q) (b := 1) (ℓ := 513) (B_ksk := 5) (B_s := 5) (B_in := 5)
    (by decide) 9 hprim (fun _ => by rwa [mul_one])
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1 (fun _ => hsg)
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1 hsg
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1 (fun _ => hsg)
    u true (fun _ row col => by fin_cases row <;> fin_cases col <;> decide) hdec
  simp only [show (1 : ℕ) < 2 by decide, ↓reduceIte] at hle
  exact ⟨hmod.trans_ne (by decide), hle.trans_lt bitonicTail_bfv_lt_one⟩

-- W2 (Boundary witness): `m = 1` (empty schedule, `0` rotation/relin keys), `t = 5, ζ = 2`,
-- out-of-half-range values `3, 4 ∈ ZMod 5` with live nonzero `δ_ksk = 1` (and `δ_s = 1` in BFV),
-- confirming `hq_decomp`, `hs`, `hksk`, and `hrng` drop out cleanly.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let u : Fin 2 → Fin (2 ^ 1 / 2) → ZMod 5 := fun row _ => if row.val = 0 then 3 else 4
    let coin2 : PMF (Negacyclic ℤ 2) :=
      (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun i => if ω i then 1 else -1
    (bgvBitonicSortDecodeErrorGame (m := 1) (t := 5) (q := 101) (by decide) 2 hprim 0 0
      (PMF.uniformOfFintype _) coin2 coin2 u true).succProbability ≤ 0 ∧
    (bfvBitonicSortDecodeErrorGame 101 (m := 1) (t := 5) (by decide) 2 hprim 0 0
      coin2 coin2 coin2 u true).succProbability ≤ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim u coin2
  have htail : coin2.toOuterMeasure {p | ¬ ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ)} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp => by
      dsimp only [coin2] at hp
      rw [PMF.support_map] at hp
      obtain ⟨ω, -, rfl⟩ := hp
      exact not_not.mpr fun i => by cases h : ω i <;> simp [h]).le
  have hbgv := succProbability_bgvBitonicSortDecodeErrorGame_le
    (m := 1) (t := 5) (q := 101) (b := 0) (ℓ := 0) (B_ksk := 0) (B_in := 1) (by decide) 2 hprim
    (fun h => by omega) (PMF.uniformOfFintype _) coin2 coin2 u true (fun h => by omega)
    (by decide) 0 1 htail (fun h => by omega)
  have hbfv := succProbability_bfvBitonicSortDecodeErrorGame_le
    (m := 1) (t := 5) (q := 101) (b := 0) (ℓ := 0) (B_ksk := 0) (B_s := 0) (B_in := 1)
    (by decide) 2 hprim (fun h => by omega) coin2 coin2 coin2 u true (fun h => by omega)
    (by decide) 1 0 1 (fun h => by omega) htail (fun h => by omega)
  exact ⟨by simpa using hbgv, by simpa using hbfv⟩

-- W3a (`= 1` BGV shift-failure witness at `m = 2, t = 17, ζ = 9, q = 2 ^ 513`, `q % 17 = 2 ≠ 0`):
-- shifting `u = ![5, 2] / ![7, 1]` by `((q / 17 : ℕ) : ℤ) • 1` yields `u' = ![3, 0] / ![5, 16]`
-- (row 1 leaving the half-range `≤ 8`) with `sort u' ≠ sort u` and exact failure probability `1`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := fun row col =>
      if row.val = 0 then (![5, 2] : Fin 2 → ZMod 17) col
      else (![7, 1] : Fin 2 → ZMod 17) col
    let P (q : ℕ) [NeZero q] : Prop :=
      q % 17 ≠ 0 ∧
        (bgvBitonicSortDecodeErrorGame (m := 2) (t := 17) (q := q) (by decide) 9 hprim 1 513
          (PMF.uniformOfFintype _) (bitonicCoinLaw.map (· + ((q / 17 : ℕ) : ℤ) • 1))
          bitonicCoinLaw u true).succProbability = 1
    @P (2 ^ 513) witQ_neZero := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim u P
  suffices h : ∀ (q : ℕ) [NeZero q], q % 17 = 2 →
      2 * slotBitonicSortBGVNoise 2 17 1 513 5 (17 / 2 + 17 * 5 + q % 17) < q →
      q ≤ 2 ^ 513 → P q from
    @h (2 ^ 513) witQ_neZero two_pow_513_mod_17
      (bgvStage513_lt (by rw [two_pow_513_mod_17])) le_rfl
  intro q _ hmod hdec hq_len
  have hqmod : (q : ZMod 17) = 2 := by
    rw [← ZMod.natCast_mod q 17, hmod]
    rfl
  have htail := bitonicCoinLaw_tail_zero (B := 5) (by decide)
  exact ⟨hmod.trans_ne (by decide),
    succProbability_bgvBitonicSortDecodeErrorGame_shift_eq_one
      (m := 2) (t := 17) (q := q) (b := 1) (ℓ := 513) (B_ksk := 5) (B_in := 5) (by decide) 9 hprim
      (fun _ => by rwa [mul_one]) (PMF.uniformOfFintype _) bitonicCoinLaw bitonicCoinLaw u true 1
      Negacyclic.abs_one_coeffs_le
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by
        simp only [map_one, Pi.one_apply, mul_one, hqmod]
        decide⟩
      hdec htail (fun _ => htail)⟩

-- W3b (`= 1` BFV shift-failure witness at `m = 2, t = 17, ζ = 9, q = 2 ^ 513`, `q % 17 = 2 ≠ 0`):
-- shifting `u = ![5, 2] / ![7, 1]` to half-range `u' = ![3, 0] / ![5, 1]` via `BFV.delta q 17`
-- forces exact failure probability `1`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := fun row col =>
      if row.val = 0 then (![5, 2] : Fin 2 → ZMod 17) col
      else (![7, 1] : Fin 2 → ZMod 17) col
    let u' : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := fun row col =>
      if row.val = 0 then (![3, 0] : Fin 2 → ZMod 17) col
      else (![5, 1] : Fin 2 → ZMod 17) col
    let P (q : ℕ) [NeZero q] : Prop :=
      let shift : Negacyclic ℤ (2 ^ 2) := (BFV.delta q 17 : ℤ) •
        (BFV.plainLift ((batchEquiv (m := 2) (by decide) 9 hprim).symm u') -
          BFV.plainLift ((batchEquiv (m := 2) (by decide) 9 hprim).symm u))
      q % 17 ≠ 0 ∧
        (bfvBitonicSortDecodeErrorGame q (m := 2) (t := 17) (by decide) 9 hprim 1 513
          bitonicCoinLaw (bitonicCoinLaw.map (shift + ·)) bitonicCoinLaw u true).succProbability =
          1
    @P (2 ^ 513) witQ_neZero := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim u u' P
  suffices h : ∀ (q : ℕ) [NeZero q], q % 17 = 2 →
      2 * (17 * slotBitonicSortBFVNoise 2 17 q 1 513 5 5 5 + (q % 17) * (17 - 1)) < q →
      q ≤ 2 ^ 513 → P q from
    @h (2 ^ 513) witQ_neZero two_pow_513_mod_17 bfvStage513_lt le_rfl
  intro q _ hmod hdec hq_len
  have htail := bitonicCoinLaw_tail_zero (B := 5) (by decide)
  exact ⟨hmod.trans_ne (by decide),
    succProbability_bfvBitonicSortDecodeErrorGame_shift_eq_one
      (m := 2) (t := 17) (q := q) (b := 1) (ℓ := 513) (B_ksk := 5) (B_s := 5) (B_in := 5)
      (by decide) 9 hprim (fun _ => by rwa [mul_one])
      bitonicCoinLaw bitonicCoinLaw bitonicCoinLaw u u' true
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩
      hdec (fun _ => htail) htail (fun _ => htail)⟩

end Cslib.Crypto.RLWE.SlotBatching
