/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.BenesPerm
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Decoding-Error Games for Homomorphic Beneš Slot Permutations

Extends `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BenesPerm.lean` with probabilistic
decoding-error games, sub-Gaussian tail bounds, exact `= 1` noise-shift failure, and existential
column-permutation corollaries for `homBenesPerm` in both BGV (`c = t`) and BFV (`c = 1`) over the
`2 × (2 ^ m / 2)` CRT slot encoding (`batchEquiv`) (background: [Benes1964],
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [GentryHaleviSmart2012],
[HaleviShoup2014], [Hoeffding1963], [SmartVercauteren2014], [Vershynin2018], [Waksman1968]):

1. **Active-bit rotation-key law** (`BenesActiveBit`, `benesRotKeyLaw`,
   `toOuterMeasure_benesRotKeyLaw_bind_le`): samples forward (`5 ^ (2 ^ r)`) and backward
   (`5 ^ (2 ^ (m - 1) - 2 ^ r)`) `c`-scaled rotation keys independently only over bit indices
   `r : Fin (m - 1)` appearing in `enc`, filling inactive slots with zero keys.
2. **Secret-bound-free decoding-error games** (`bgvBenesPermDecodeErrorGame`,
   `bfvBenesPermDecodeErrorGame`): sample `s` from an arbitrary `PMF (Negacyclic (ZMod q) (2 ^ m))`
   (with zero secret-norm tail), a uniform mask `a`, input error `v` from `inErrLaw`, and active
   rotation keys from `benesRotKeyLaw`; encrypt `u`, evaluate `homBenesPerm`, decrypt, and return
   `true` iff any slot differs from `expected`.
3. **General, sub-Gaussian, shift-failure, and existential permutation theorems**:
   - `succProbability_{bgv,bfv}BenesPermDecodeErrorGame_le`: union bounds charging only `δ_in` and
     the active bits `BenesActiveBit enc`, guarding `hq` on `enc ≠ [] →`.
   - `succProbability_{bgv,bfv}BenesPermDecodeErrorGame_le_of_subgaussian`: independent
     sub-Gaussian coefficient specializations via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
   - `succProbability_{bgv,bfv}BenesPermDecodeErrorGame_shift_eq_one`: exact `= 1` failure under
     `BGV.phase_encrypt_add_shift` (no divisibility assumption on `q`; `hne` forces `t ∤ q`) or a
     `BFV.delta`-scaled shift.
   - `exists_{bgv,bfv}BenesPermDecodeErrorGame_le_of_subgaussian`: for any
     `π : Equiv.Perm (Fin (2 ^ (m - 1)))`, yields an encoded network `enc` of length
     `2 * (m - 1) - 1` (depending only on `(m, t, ζ, hprim, π)`) satisfying the sub-Gaussian
     decoding-error bound across both rows (`card (BenesActiveBit enc) ≤ m - 1`).

## Scope

* All games reuse `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean`
  (`toOuterMeasure_pi_scaledKskLaw_bind_le`) and
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean` (`toOuterMeasure_polyOfCoeffLaw_le`),
  with zero `PMF.pure false` short-circuits and zero secret-norm assumptions on `sRLWELaw`.
* Inactive-regime guards: `BenesActiveBit enc` is empty when `enc = []` or `m = 1`, so rotation
  key tails drop to `0` automatically; `hq` is guarded on `enc ≠ [] →` (and on `m ≠ 1 →` in
  `exists_*_le_of_subgaussian`). When `enc = []`, decrypting the untouched ciphertext still
  requires `hdec` and `hin`/`hsub_in`.
* **Total-division convention:** all `*_le_of_subgaussian` theorems accept `σ_* : ℝ≥0` with no
  positivity side condition; at `σ = 0`, Lean's division-by-zero convention evaluates
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial upper bound.
* In `exists_{bgv,bfv}BenesPermDecodeErrorGame_le_of_subgaussian`, the active-bit key law still
  samples only bits appearing in `enc`, and inactive bit positions in the underlying existential
  decryption theorem are filled purely in the proof with zero-error `kskEncrypt` keys.
* Computational RLWE/KDM security, Waksman fixed-switch savings, independent per-row permutations,
  and asymptotic runtime claims are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.BenesActiveBit`: subtype of bit indices `r : Fin (m - 1)` used
  by at least one layer in `enc`.
* `Cslib.Crypto.RLWE.SlotBatching.BenesRotKeys`: named bundle of forward (`rotFwd`) and backward
  (`rotBwd`) Beneš rotation-key families.
* `Cslib.Crypto.RLWE.SlotBatching.benesRotKeyLaw`: `c`-scaled product law over active forward and
  backward rotation keys (`c = t` for BGV, `c = 1` for BFV), filling inactive slots with zero keys.
* `Cslib.Crypto.RLWE.SlotBatching.bgvBenesPermDecodeErrorGame`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvBenesPermDecodeErrorGame`: secret-bound-free decoding-error
  `Game`s for packed BGV and BFV `homBenesPerm`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.toOuterMeasure_benesRotKeyLaw_bind_le`: generic active-bit tail
  union bound for `benesRotKeyLaw`.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvBenesPermDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvBenesPermDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvBenesPermDecodeErrorGame_shift_eq_one`: BGV
  union bound, sub-Gaussian tail, and exact `= 1` noise-shift failure theorems.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvBenesPermDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvBenesPermDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvBenesPermDecodeErrorGame_shift_eq_one`: BFV
  union bound, sub-Gaussian tail, and exact `= 1` noise-shift failure theorems.
* `Cslib.Crypto.RLWE.SlotBatching.exists_bgvBenesPermDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.exists_bfvBenesPermDecodeErrorGame_le_of_subgaussian`:
  existential arbitrary-permutation sub-Gaussian decoding-error bounds for BGV and BFV.

## References

Background references only.

* [V. E. Beneš, *Optimal Rearrangeable Multistage Connecting Networks*][Benes1964], Bell System
  Technical Journal 43(4), pp. 1641–1656, 1964.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], Advances in Cryptology –
  CRYPTO 2014, Part I, LNCS 8616, Springer, 2014, pp. 554–571.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
* [A. Waksman, *A Permutation Network*][Waksman1968], Journal of the ACM 15(1), pp. 159–163,
  1968.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open Probability ProbabilityTheory
open scoped BigOperators NNReal

/-! ### 1. Active-Bit Rotation-Key Law and Decoding-Error Games -/

/-- Bit indices `r : Fin (m - 1)` occurring in at least one switching layer of `enc`; empty when
`enc = []` or `m = 1`. -/
abbrev BenesActiveBit {m : ℕ} (enc : List (BenesEncodedLayer m)) : Type :=
  {r : Fin (m - 1) // ∃ E ∈ enc, E.bit = r}

/-- Named bundle of forward (`+2 ^ r`) and backward (`2 ^ (m - 1) - 2 ^ r`) rotation-key families
for `homBenesPerm`. -/
structure BenesRotKeys (m q ℓ : ℕ) where
  /-- Forward rotation keys (`τ_{5 ^ (2 ^ r)}`). -/
  rotFwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ
  /-- Backward rotation keys (`τ_{5 ^ (2 ^ (m - 1) - 2 ^ r)}`). -/
  rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ

/-- Product distribution over forward (`5 ^ (2 ^ r)`) and backward (`5 ^ (2 ^ (m - 1) - 2 ^ r)`)
`c`-scaled rotation keys (`c = t` for BGV, `c = 1` for BFV) restricted to `BenesActiveBit enc`,
filling inactive bit slots deterministically with zero keys. -/
@[expose] noncomputable def benesRotKeyLaw {m q : ℕ} [NeZero q] (b ℓ c : ℕ)
    (enc : List (BenesEncodedLayer m)) (s : Negacyclic (ZMod q) (2 ^ m))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (BenesRotKeys m q ℓ) := do
  let fwd ← Probability.PMF.pi fun r : BenesActiveBit enc =>
    kskLaw ℓ b ((fwdErrLaw r).map fun e => castPoly (q := q) ((c : ℤ) • e)) s
      (galoisAutomorph (5 ^ (2 ^ r.val.val)) (Odd.pow odd_five) s)
  let bwd ← Probability.PMF.pi fun r : BenesActiveBit enc =>
    kskLaw ℓ b ((bwdErrLaw r).map fun e => castPoly (q := q) ((c : ℤ) • e)) s
      (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val.val)) (Odd.pow odd_five) s)
  pure ⟨fun r => if h : ∃ E ∈ enc, E.bit = r then fwd ⟨r, h⟩ else ⟨fun _ => ⟨0, 0⟩⟩,
    fun r => if h : ∃ E ∈ enc, E.bit = r then bwd ⟨r, h⟩ else ⟨fun _ => ⟨0, 0⟩⟩⟩

/-- Secret-bound-free decoding-error `Game` for packed BGV `homBenesPerm`: samples `s` from
`sRLWELaw`, a uniform mask `a`, input error `v`, and `t`-scaled active rotation keys from
`benesRotKeyLaw`, returning `true` iff decoding differs from `expected`. -/
@[expose] noncomputable def bgvBenesPermDecodeErrorGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ)
    (enc : List (BenesEncodedLayer m))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m)))
    (u expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v ← inErrLaw
  let keys ← benesRotKeyLaw b ℓ t enc s fwdErrLaw bwdErrLaw
  let ct := BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)
  let out := homBenesPerm b keys.rotFwd keys.rotBwd enc ct
  pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t s out) ≠ expected))

/-- Secret-bound-free decoding-error `Game` for packed BFV `homBenesPerm`: samples `s` from
`sRLWELaw`, a uniform mask `a`, input error `v`, and unscaled (`c = 1`) active rotation keys from
`benesRotKeyLaw`, returning `true` iff decoding differs from `expected`. -/
@[expose] noncomputable def bfvBenesPermDecodeErrorGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ)
    (enc : List (BenesEncodedLayer m))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m)))
    (u expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v ← inErrLaw
  let keys ← benesRotKeyLaw b ℓ 1 enc s fwdErrLaw bwdErrLaw
  let ct := BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)
  let out := homBenesPerm b keys.rotFwd keys.rotBwd enc ct
  pure (decide (batchEquiv hm ζ hprim (BFV.decrypt t s out) ≠ expected))

/-! ### 2. Generic Active-Bit Key-Law and Game Union Bounds -/

/-- Generic outer-measure union bound for any continuation sampling `keys : BenesRotKeys m q ℓ`
from `benesRotKeyLaw`: charges only the active bit indices `BenesActiveBit enc` (zero when
`enc = []` or `m = 1`). -/
theorem toOuterMeasure_benesRotKeyLaw_bind_le {β : Type*} {m q : ℕ} [NeZero q]
    (b ℓ c B_ksk : ℕ) (enc : List (BenesEncodedLayer m)) (s : Negacyclic (ZMod q) (2 ^ m))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m)))
    (δ_fwd δ_bwd : BenesActiveBit enc → ℝ≥0)
    (hfwd : ∀ r, (fwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_fwd r)
    (hbwd : ∀ r, (bwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_bwd r)
    (ev : Set β) (cont : BenesRotKeys m q ℓ → PMF β)
    {errRest : ℝ≥0}
    (hgood : ∀ rotFwd rotBwd,
      (∀ E ∈ enc, ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) s) (rotFwd E.bit)
          (fun k => (c : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ (B_ksk : ℤ)) →
      (∀ E ∈ enc, ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) s)
          (rotBwd E.bit) (fun k => (c : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ (B_ksk : ℤ)) →
      (cont ⟨rotFwd, rotBwd⟩).toOuterMeasure ev ≤ errRest) :
    ((benesRotKeyLaw b ℓ c enc s fwdErrLaw bwdErrLaw).bind cont).toOuterMeasure ev ≤
      ((∑ r : BenesActiveBit enc, (ℓ : ℝ≥0) * δ_fwd r) +
        (∑ r : BenesActiveBit enc, (ℓ : ℝ≥0) * δ_bwd r) + errRest : ℝ≥0) := by
  simp only [benesRotKeyLaw, pmf_norm, add_assoc]
  refine toOuterMeasure_pi_scaledKskLaw_bind_le (q := fun _ => q) (ℓ := fun _ => ℓ)
    (fun _ => b) c B_ksk fwdErrLaw (fun _ => s)
    (fun r => galoisAutomorph (5 ^ (2 ^ r.val.val)) (Odd.pow odd_five) s)
    δ_fwd hfwd ev _ fun kf hkf =>
      toOuterMeasure_pi_scaledKskLaw_bind_le (q := fun _ => q) (ℓ := fun _ => ℓ)
        (fun _ => b) c B_ksk bwdErrLaw (fun _ => s)
        (fun r => galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val.val)) (Odd.pow odd_five) s)
        δ_bwd hbwd ev _ fun kb hkb => by
          refine hgood
            (fun r => if h : ∃ E ∈ enc, E.bit = r then kf ⟨r, h⟩ else ⟨fun _ => ⟨0, 0⟩⟩)
            (fun r => if h : ∃ E ∈ enc, E.bit = r then kb ⟨r, h⟩ else ⟨fun _ => ⟨0, 0⟩⟩)
            (fun E hE => ?_) (fun E hE => ?_)
          · rw [dite_eq_left ⟨E, hE, rfl⟩]
            exact hkf ⟨E.bit, ⟨E, hE, rfl⟩⟩
          · rw [dite_eq_left ⟨E, hE, rfl⟩]
            exact hkb ⟨E.bit, ⟨E, hE, rfl⟩⟩

private theorem toOuterMeasure_benesGame_le {m t q b ℓ c B_ksk B_v : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (enc : List (BenesEncodedLayer m))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m)))
    (encFn : Negacyclic (ZMod q) (2 ^ m) → Negacyclic (ZMod q) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → Ciphertext (2 ^ m) q)
    (dec : Negacyclic (ZMod q) (2 ^ m) → Ciphertext (2 ^ m) q → Negacyclic (ZMod t) (2 ^ m))
    (got expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (ev : Set Bool)
    (δ_in : ℝ≥0) (δ_fwd δ_bwd : BenesActiveBit enc → ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_in)
    (hfwd : ∀ r, (fwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_fwd r)
    (hbwd : ∀ r, (bwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_bwd r)
    (hgood : ∀ s a v rotFwd rotBwd,
      (∀ i, |v.coeffs i| ≤ (B_v : ℤ)) →
      (∀ E ∈ enc, ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) s) (rotFwd E.bit)
          (fun k => (c : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ (B_ksk : ℤ)) →
      (∀ E ∈ enc, ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) s)
          (rotBwd E.bit) (fun k => (c : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ (B_ksk : ℤ)) →
      batchEquiv hm ζ hprim (dec s (homBenesPerm b rotFwd rotBwd enc (encFn s a v))) = got)
    (hev : decide (got ≠ expected) ∉ ev) :
    (sRLWELaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        inErrLaw.bind fun v =>
          (benesRotKeyLaw b ℓ c enc s fwdErrLaw bwdErrLaw).bind fun keys =>
            PMF.pure (decide (batchEquiv hm ζ hprim
              (dec s (homBenesPerm b keys.rotFwd keys.rotBwd enc (encFn s a v))) ≠
              expected))).toOuterMeasure
        ev ≤
      (δ_in + (∑ r : BenesActiveBit enc, (ℓ : ℝ≥0) * δ_fwd r) +
        (∑ r : BenesActiveBit enc, (ℓ : ℝ≥0) * δ_bwd r) : ℝ≥0) := by
  refine PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  rw [add_assoc, ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ev _
    fun v _ hv => ?_).trans (add_le_add hin le_rfl)
  refine (toOuterMeasure_benesRotKeyLaw_bind_le b ℓ c B_ksk enc s
    fwdErrLaw bwdErrLaw δ_fwd δ_bwd hfwd hbwd ev _ (errRest := 0) ?_).trans_eq (by rw [add_zero])
  intro rotFwd rotBwd hf hb
  dsimp only
  rw [PMF.toOuterMeasure_pure_apply, hgood s a v rotFwd rotBwd (not_not.mp hv) hf hb,
    ite_eq_right hev, ENNReal.coe_zero]

private theorem homBenesLayer_congr {m q ℓ : ℕ} (b : ℕ) (E : BenesEncodedLayer m)
    (rotFwd₁ rotBwd₁ rotFwd₂ rotBwd₂ : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (hf : rotFwd₁ E.bit = rotFwd₂ E.bit) (hb : rotBwd₁ E.bit = rotBwd₂ E.bit)
    (ct : Ciphertext (2 ^ m) q) :
    homBenesLayer b rotFwd₁ rotBwd₁ E ct = homBenesLayer b rotFwd₂ rotBwd₂ E ct := by
  simp only [homBenesLayer, materializeCiphertext_eq, materializePoly_eq, hf, hb]

private theorem homBenesPerm_congr_active {m q ℓ : ℕ} (b : ℕ)
    (enc : List (BenesEncodedLayer m))
    (rotFwd₁ rotBwd₁ rotFwd₂ rotBwd₂ : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (hfwd : ∀ E ∈ enc, rotFwd₁ E.bit = rotFwd₂ E.bit)
    (hbwd : ∀ E ∈ enc, rotBwd₁ E.bit = rotBwd₂ E.bit)
    (ct : Ciphertext (2 ^ m) q) :
    homBenesPerm b rotFwd₁ rotBwd₁ enc ct = homBenesPerm b rotFwd₂ rotBwd₂ enc ct := by
  induction enc generalizing ct with
  | nil => simp only [homBenesPerm, List.foldl_nil]
  | cons E rest ih =>
    have hstep := homBenesLayer_congr b E rotFwd₁ rotBwd₁ rotFwd₂ rotBwd₂
      (hfwd E (List.mem_cons_self ..)) (hbwd E (List.mem_cons_self ..)) ct
    rw [homBenesPerm, homBenesPerm, List.foldl_cons, List.foldl_cons, hstep, ← homBenesPerm,
      ← homBenesPerm]
    exact ih (fun E' hE' => hfwd E' (List.mem_cons_of_mem _ hE'))
      (fun E' hE' => hbwd E' (List.mem_cons_of_mem _ hE')) _

private theorem exists_benesPerm_extended_ksk {m q ℓ c B_ksk : ℕ} (b : ℕ)
    (enc : List (BenesEncodedLayer m)) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (hf : ∀ E ∈ enc, ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) s) (rotFwd E.bit)
        (fun k => (c : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ (B_ksk : ℤ))
    (hb : ∀ E ∈ enc, ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) s)
        (rotBwd E.bit) (fun k => (c : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ rf rb : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ,
      (∀ ct, homBenesPerm b rotFwd rotBwd enc ct = homBenesPerm b rf rb enc ct) ∧
      (∀ r : Fin (m - 1), ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rf r)
          (fun k => (c : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ (B_ksk : ℤ)) ∧
      (∀ r : Fin (m - 1), ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
          (rb r) (fun k => (c : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ (B_ksk : ℤ)) := by
  let ext (s' : Fin (m - 1) → Negacyclic (ZMod q) (2 ^ m))
      (rot : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (r : Fin (m - 1)) :=
    if ∃ E ∈ enc, E.bit = r then rot r else kskEncrypt b s (s' r) 0 0
  have hext (s' : Fin (m - 1) → Negacyclic (ZMod q) (2 ^ m))
      (rot : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
      (hrot : ∀ E ∈ enc, ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (s' E.bit) (rot E.bit) (fun k => (c : ℤ) • e k) ∧
          ∀ k i, |(e k).coeffs i| ≤ (B_ksk : ℤ)) :
      (∀ E ∈ enc, rot E.bit = ext s' rot E.bit) ∧
      (∀ r : Fin (m - 1), ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (s' r) (ext s' rot r) (fun k => (c : ℤ) • e k) ∧
          ∀ k i, |(e k).coeffs i| ≤ (B_ksk : ℤ)) :=
    ⟨fun E hE => by
       dsimp only [ext]
       rw [ite_eq_left ⟨E, hE, rfl⟩],
     fun r => by
       by_cases hr : ∃ E ∈ enc, E.bit = r
       · obtain ⟨E, hE, hrE⟩ := hr
         subst hrE
         dsimp only [ext]
         rw [ite_eq_left ⟨E, hE, rfl⟩]
         exact hrot E hE
       · refine ⟨0, ?_, fun _ _ => by simp⟩
         dsimp only [ext]
         rw [ite_eq_right hr]
         have h0 : (fun k : Fin ℓ => (c : ℤ) • (0 : Fin ℓ → Negacyclic ℤ (2 ^ m)) k) = 0 :=
           funext fun _ => by simp
         rw [h0]
         exact isKSK_kskEncrypt b s (s' r) 0 0⟩
  obtain ⟨hfeq, hfk⟩ :=
    hext (fun r => galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) rotFwd hf
  obtain ⟨hbeq, hbk⟩ :=
    hext (fun r => galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s) rotBwd hb
  exact ⟨_, _, homBenesPerm_congr_active b enc rotFwd rotBwd _ _ hfeq hbeq, hfk, hbk⟩

/-! ### 3. BGV Beneš Permutation Failure Theorems -/

/-- General tail union bound for `bgvBenesPermDecodeErrorGame`: charges `δ_in` and only the
active bits `BenesActiveBit enc`, guarding `hq` on `enc ≠ [] →`. -/
theorem succProbability_bgvBenesPermDecodeErrorGame_le {m t q b ℓ B_ksk B_d B_e : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (cfg : List (BenesLayer (m - 1))) (enc : List (BenesEncodedLayer m))
    (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b))
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * ((3 * 2 ^ m * B_d) ^ enc.length * (t / 2 + t * B_e) +
        benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) enc.length * t) < q)
    (δ_in : ℝ≥0) (δ_fwd δ_bwd : BenesActiveBit enc → ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_e : ℤ)} ≤ δ_in)
    (hfwd : ∀ r, (fwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_fwd r)
    (hbwd : ∀ r, (bwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_bwd r) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    Game.succProbability (bgvBenesPermDecodeErrorGame hm ζ hprim b ℓ enc sRLWELaw inErrLaw
      fwdErrLaw bwdErrLaw u
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))) ≤
      δ_in + (∑ r : BenesActiveBit enc, (ℓ : ℝ≥0) * δ_fwd r) +
        (∑ r : BenesActiveBit enc, (ℓ : ℝ≥0) * δ_bwd r) := by
  intro _ hh
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bgvBenesPermDecodeErrorGame, pmf_norm] using
    toOuterMeasure_benesGame_le (c := t) (B_ksk := B_ksk) (B_v := B_e) hm ζ hprim enc
      sRLWELaw inErrLaw fwdErrLaw bwdErrLaw
      (fun s a v => BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u))
      (BGV.decrypt t)
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))
      _ {true} δ_in δ_fwd δ_bwd hin hfwd hbwd
      (fun s a v rotFwd rotBwd hv hf hb => funext fun row => funext fun col =>
        bgv_batchEquiv_decrypt_homBenesPerm hm ζ hprim cfg enc hrel hq s rotFwd rotBwd hf hb hmask
          _ _ u (BGV.phase_encrypt t s a v _)
          (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
          (BGV.abs_encrypt_phase_le _ hv) hdec row col) (by simp)

/-- Sub-Gaussian specialization for `bgvBenesPermDecodeErrorGame` via
`RLWE.toOuterMeasure_polyOfCoeffLaw_le` (no positivity guard on `σ_*`). -/
theorem succProbability_bgvBenesPermDecodeErrorGame_le_of_subgaussian
    {m t q b ℓ B_ksk B_d B_e : ℕ} [Fact t.Prime]
    {Ω_in Ω_fwd Ω_bwd : Type*} [Finite Ω_in] [Finite Ω_fwd] [Finite Ω_bwd]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_fwd] [MeasurableSingletonClass Ω_fwd]
    [MeasurableSpace Ω_bwd] [MeasurableSingletonClass Ω_bwd]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (cfg : List (BenesLayer (m - 1))) (enc : List (BenesEncodedLayer m))
    (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b))
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_fwd : BenesActiveBit enc → Fin (2 ^ m) → PMF Ω_fwd) (val_fwd : Ω_fwd → ℤ) (σ_fwd : ℝ≥0)
    (hsub_fwd :
      ∀ j r, HasSubgaussianMGF (fun x => (val_fwd x : ℝ)) (σ_fwd ^ 2) (μ_fwd j r).toMeasure)
    (μ_bwd : BenesActiveBit enc → Fin (2 ^ m) → PMF Ω_bwd) (val_bwd : Ω_bwd → ℤ) (σ_bwd : ℝ≥0)
    (hsub_bwd :
      ∀ j r, HasSubgaussianMGF (fun x => (val_bwd x : ℝ)) (σ_bwd ^ 2) (μ_bwd j r).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * ((3 * 2 ^ m * B_d) ^ enc.length * (t / 2 + t * B_e) +
        benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) enc.length * t) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    Game.succProbability (bgvBenesPermDecodeErrorGame hm ζ hprim b ℓ enc sRLWELaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
      (fun j => (Probability.PMF.pi (μ_fwd j)).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_fwd (ω r))
      (fun j => (Probability.PMF.pi (μ_bwd j)).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_bwd (ω r))
      u (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))) ≤
      tail B_e σ_in + (Fintype.card (BenesActiveBit enc) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_fwd) +
        (Fintype.card (BenesActiveBit enc) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_bwd) := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    succProbability_bgvBenesPermDecodeErrorGame_le hm ζ hprim cfg enc hrel hq hmask sRLWELaw
      _ _ _ u hdec _ (fun _ => _) (fun _ => _)
      (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_e hsub_in)
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_fwd j) val_fwd σ_fwd B_ksk (hsub_fwd j))
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_bwd j) val_bwd σ_bwd B_ksk (hsub_bwd j))

/-- Exact `= 1` failure probability for `bgvBenesPermDecodeErrorGame` when shifting `inErrLaw` by
`((q / t : ℕ) : ℤ) • uShift` (`‖uShift‖_∞ ≤ 1`), with no divisibility assumption on `q`
(`hne` forces `t ∤ q`). -/
theorem succProbability_bgvBenesPermDecodeErrorGame_shift_eq_one {m t q b ℓ B_ksk B_d B_e : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (cfg : List (BenesLayer (m - 1))) (enc : List (BenesEncodedLayer m))
    (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b))
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (uShift : Negacyclic ℤ (2 ^ m))
    (huShift : ∀ i, |uShift.coeffs i| ≤ 1)
    (hne :
      let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
      let u' := fun row col =>
        u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col
      (fun row col =>
        benesPermEval cfg (fun j => u' row ((finCongr hh).symm j)) (finCongr hh col)) ≠
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col)))
    (hdec : 2 * ((3 * 2 ^ m * B_d) ^ enc.length * (t / 2 + t * B_e + q % t) +
        benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) enc.length * t) < q)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_e : ℤ)} ≤ 0)
    (hfwd : ∀ r, (fwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hbwd : ∀ r, (bwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    Game.succProbability (bgvBenesPermDecodeErrorGame hm ζ hprim b ℓ enc sRLWELaw
      (inErrLaw.map (· + ((q / t : ℕ) : ℤ) • uShift)) fwdErrLaw bwdErrLaw u
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))) = 1 := by
  intro _ hh
  let u' := fun row col =>
    u row col - (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row col
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvBenesPermDecodeErrorGame, pmf_norm, PMF.bind_map, Function.comp_def, mul_zero,
    Finset.sum_const_zero, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_benesGame_le (c := t) (B_ksk := B_ksk) (B_v := B_e) hm ζ hprim enc
      sRLWELaw inErrLaw fwdErrLaw bwdErrLaw
      (fun s a v => BGV.encrypt t s a (v + ((q / t : ℕ) : ℤ) • uShift)
        ((batchEquiv hm ζ hprim).symm u))
      (BGV.decrypt t)
      (fun row col =>
        benesPermEval cfg (fun j => u' row ((finCongr hh).symm j)) (finCongr hh col))
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))
      {false} 0 (fun _ => 0) (fun _ => 0) hin hfwd hbwd
      (fun s a v rotFwd rotBwd hv hf hb => funext fun row => funext fun col => by
        obtain ⟨hph, hmod, hbd⟩ := BGV.phase_encrypt_add_shift s a v uShift hv huShift
          ((batchEquiv hm ζ hprim).symm u)
        have hmu : castPoly (q := t) _ = (batchEquiv hm ζ hprim).symm u' :=
          hmod.trans ((batchEquiv hm ζ hprim).injective (by
            ext r c
            simp only [RingEquiv.apply_symm_apply, map_sub, Pi.sub_apply, u']
            rw [Nat.cast_smul_eq_nsmul (ZMod t), map_nsmul, Pi.smul_apply, Pi.smul_apply,
              nsmul_eq_mul]))
        exact bgv_batchEquiv_decrypt_homBenesPerm hm ζ hprim cfg enc hrel hq s rotFwd rotBwd
          hf hb hmask _ _ u' hph hmu hbd hdec row col)
      (by
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not]
        exact hne)

/-! ### 4. BFV Beneš Permutation Failure Theorems -/

/-- General tail union bound for `bfvBenesPermDecodeErrorGame`: charges `δ_in` and only the
active bits `BenesActiveBit enc`, guarding `hq` on `enc ≠ [] →`. -/
theorem succProbability_bfvBenesPermDecodeErrorGame_le {m t q b ℓ B_ksk B_d B_v : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (cfg : List (BenesLayer (m - 1))) (enc : List (BenesEncodedLayer m))
    (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b))
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m)))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * ((3 * 2 ^ m * B_d) ^ enc.length * B_v +
        benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) enc.length) +
        (q % t) * ((3 * 2 ^ m * B_d) ^ enc.length * (t - 1))) < q)
    (δ_in : ℝ≥0) (δ_fwd δ_bwd : BenesActiveBit enc → ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_in)
    (hfwd : ∀ r, (fwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_fwd r)
    (hbwd : ∀ r, (bwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_bwd r) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    Game.succProbability (bfvBenesPermDecodeErrorGame hm ζ hprim b ℓ enc sRLWELaw inErrLaw
      fwdErrLaw bwdErrLaw u
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))) ≤
      δ_in + (∑ r : BenesActiveBit enc, (ℓ : ℝ≥0) * δ_fwd r) +
        (∑ r : BenesActiveBit enc, (ℓ : ℝ≥0) * δ_bwd r) := by
  intro _ hh
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bfvBenesPermDecodeErrorGame, pmf_norm] using
    toOuterMeasure_benesGame_le (c := 1) (B_ksk := B_ksk) (B_v := B_v) hm ζ hprim enc
      sRLWELaw inErrLaw fwdErrLaw bwdErrLaw
      (fun s a v => BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u))
      (BFV.decrypt t)
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))
      _ {true} δ_in δ_fwd δ_bwd hin hfwd hbwd
      (fun s a v rotFwd rotBwd hv hf hb => funext fun row => funext fun col =>
        bfv_batchEquiv_decrypt_homBenesPerm hm ζ hprim cfg enc hrel hq s rotFwd rotBwd
          (fun E hE => by simpa only [Nat.cast_one, one_zsmul] using hf E hE)
          (fun E hE => by simpa only [Nat.cast_one, one_zsmul] using hb E hE)
          hmask _ u v (BFV.phase_encrypt t s a v _) hv hdec row col) (by simp)

/-- Sub-Gaussian specialization for `bfvBenesPermDecodeErrorGame` via
`RLWE.toOuterMeasure_polyOfCoeffLaw_le` (no positivity guard on `σ_*`). -/
theorem succProbability_bfvBenesPermDecodeErrorGame_le_of_subgaussian
    {m t q b ℓ B_ksk B_d B_v : ℕ} [Fact t.Prime]
    {Ω_in Ω_fwd Ω_bwd : Type*} [Finite Ω_in] [Finite Ω_fwd] [Finite Ω_bwd]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_fwd] [MeasurableSingletonClass Ω_fwd]
    [MeasurableSpace Ω_bwd] [MeasurableSingletonClass Ω_bwd]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (cfg : List (BenesLayer (m - 1))) (enc : List (BenesEncodedLayer m))
    (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b))
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_fwd : BenesActiveBit enc → Fin (2 ^ m) → PMF Ω_fwd) (val_fwd : Ω_fwd → ℤ) (σ_fwd : ℝ≥0)
    (hsub_fwd :
      ∀ j r, HasSubgaussianMGF (fun x => (val_fwd x : ℝ)) (σ_fwd ^ 2) (μ_fwd j r).toMeasure)
    (μ_bwd : BenesActiveBit enc → Fin (2 ^ m) → PMF Ω_bwd) (val_bwd : Ω_bwd → ℤ) (σ_bwd : ℝ≥0)
    (hsub_bwd :
      ∀ j r, HasSubgaussianMGF (fun x => (val_bwd x : ℝ)) (σ_bwd ^ 2) (μ_bwd j r).toMeasure)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * ((3 * 2 ^ m * B_d) ^ enc.length * B_v +
        benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) enc.length) +
        (q % t) * ((3 * 2 ^ m * B_d) ^ enc.length * (t - 1))) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    Game.succProbability (bfvBenesPermDecodeErrorGame hm ζ hprim b ℓ enc sRLWELaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
      (fun j => (Probability.PMF.pi (μ_fwd j)).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_fwd (ω r))
      (fun j => (Probability.PMF.pi (μ_bwd j)).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_bwd (ω r))
      u (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))) ≤
      tail B_v σ_in + (Fintype.card (BenesActiveBit enc) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_fwd) +
        (Fintype.card (BenesActiveBit enc) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_bwd) := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    succProbability_bfvBenesPermDecodeErrorGame_le hm ζ hprim cfg enc hrel hq hmask sRLWELaw
      _ _ _ u hdec _ (fun _ => _) (fun _ => _)
      (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_v hsub_in)
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_fwd j) val_fwd σ_fwd B_ksk (hsub_fwd j))
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_bwd j) val_bwd σ_bwd B_ksk (hsub_bwd j))

/-- Exact `= 1` failure probability for `bfvBenesPermDecodeErrorGame` under the `BFV.delta`-scaled
input error shift `Δ • (plainLift m' - plainLift m)` when the permuted output differs. -/
theorem succProbability_bfvBenesPermDecodeErrorGame_shift_eq_one {m t q b ℓ B_ksk B_d B_v : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (cfg : List (BenesLayer (m - 1))) (enc : List (BenesEncodedLayer m))
    (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b))
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (fwdErrLaw bwdErrLaw : BenesActiveBit enc → PMF (Negacyclic ℤ (2 ^ m)))
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hne :
      let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
      (fun row col =>
        benesPermEval cfg (fun j => u' row ((finCongr hh).symm j)) (finCongr hh col)) ≠
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col)))
    (hdec : 2 * (t * ((3 * 2 ^ m * B_d) ^ enc.length * B_v +
        benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) enc.length) +
        (q % t) * ((3 * 2 ^ m * B_d) ^ enc.length * (t - 1))) < q)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ 0)
    (hfwd : ∀ r, (fwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hbwd : ∀ r, (bwdErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    let shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) •
      (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
        BFV.plainLift ((batchEquiv hm ζ hprim).symm u))
    Game.succProbability (bfvBenesPermDecodeErrorGame hm ζ hprim b ℓ enc sRLWELaw
      (inErrLaw.map (shift + ·)) fwdErrLaw bwdErrLaw u
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))) = 1 := by
  intro _ hh
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bfvBenesPermDecodeErrorGame, pmf_norm, PMF.bind_map, Function.comp_def, mul_zero,
    Finset.sum_const_zero, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_benesGame_le (c := 1) (B_ksk := B_ksk) (B_v := B_v) hm ζ hprim enc
      sRLWELaw inErrLaw fwdErrLaw bwdErrLaw
      (fun s a v => BFV.encrypt t s a ((BFV.delta q t : ℤ) •
        (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
          BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + v) ((batchEquiv hm ζ hprim).symm u))
      (BFV.decrypt t)
      (fun row col =>
        benesPermEval cfg (fun j => u' row ((finCongr hh).symm j)) (finCongr hh col))
      (fun row col =>
        benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col))
      {false} 0 (fun _ => 0) (fun _ => 0) hin hfwd hbwd
      (fun s a v rotFwd rotBwd hv hf hb => funext fun row => funext fun col => by
        have henc : BFV.encrypt t s a ((BFV.delta q t : ℤ) •
            (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
              BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + v)
            ((batchEquiv hm ζ hprim).symm u) =
            BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u') := by
          simp only [BFV.encrypt]
          congr 3
          rw [smul_sub]
          abel
        rw [henc]
        exact bfv_batchEquiv_decrypt_homBenesPerm hm ζ hprim cfg enc hrel hq s rotFwd rotBwd
          (fun E hE => by simpa only [Nat.cast_one, one_zsmul] using hf E hE)
          (fun E hE => by simpa only [Nat.cast_one, one_zsmul] using hb E hE)
          hmask _ u' v (BFV.phase_encrypt t s a v _) hv hdec row col)
      (by
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not]
        exact hne)

/-! ### 5. Existential Arbitrary-Permutation Sub-Gaussian Corollaries -/

private theorem toOuterMeasure_benesGame_le_of_subgaussian_card {m t q b ℓ c B_ksk B_v : ℕ}
    [Fact t.Prime] [NeZero q]
    {Ω_in Ω_fwd Ω_bwd : Type*} [Finite Ω_in] [Finite Ω_fwd] [Finite Ω_bwd]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_fwd] [MeasurableSingletonClass Ω_fwd]
    [MeasurableSpace Ω_bwd] [MeasurableSingletonClass Ω_bwd]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (enc : List (BenesEncodedLayer m))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_fwd : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_fwd) (val_fwd : Ω_fwd → ℤ) (σ_fwd : ℝ≥0)
    (hsub_fwd :
      ∀ j r, HasSubgaussianMGF (fun x => (val_fwd x : ℝ)) (σ_fwd ^ 2) (μ_fwd j r).toMeasure)
    (μ_bwd : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_bwd) (val_bwd : Ω_bwd → ℤ) (σ_bwd : ℝ≥0)
    (hsub_bwd :
      ∀ j r, HasSubgaussianMGF (fun x => (val_bwd x : ℝ)) (σ_bwd ^ 2) (μ_bwd j r).toMeasure)
    (encFn : Negacyclic (ZMod q) (2 ^ m) → Negacyclic (ZMod q) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → Ciphertext (2 ^ m) q)
    (dec : Negacyclic (ZMod q) (2 ^ m) → Ciphertext (2 ^ m) q → Negacyclic (ZMod t) (2 ^ m))
    (expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hgood : ∀ s a v rotFwd rotBwd,
      (∀ i, |v.coeffs i| ≤ (B_v : ℤ)) →
      (∀ r : Fin (m - 1), ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotFwd r)
          (fun k => (c : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ (B_ksk : ℤ)) →
      (∀ r : Fin (m - 1), ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
          (rotBwd r) (fun k => (c : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ (B_ksk : ℤ)) →
      batchEquiv hm ζ hprim (dec s (homBenesPerm b rotFwd rotBwd enc (encFn s a v))) = expected) :
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (sRLWELaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r)).bind
          fun v =>
            (benesRotKeyLaw b ℓ c enc s
              (fun j => (Probability.PMF.pi (μ_fwd j.val)).map fun ω =>
                Negacyclic.ofCoeffs fun r => val_fwd (ω r))
              (fun j => (Probability.PMF.pi (μ_bwd j.val)).map fun ω =>
                Negacyclic.ofCoeffs fun r => val_bwd (ω r))).bind fun keys =>
              PMF.pure (decide (batchEquiv hm ζ hprim
                (dec s (homBenesPerm b keys.rotFwd keys.rotBwd enc (encFn s a v))) ≠
                expected))).toOuterMeasure {true} ≤
      (tail B_v σ_in + ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_fwd) +
        ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_bwd) : ℝ≥0) := by
  intro tail
  have hcard : Fintype.card (BenesActiveBit enc) ≤ m - 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun r : Fin (m - 1) =>
      ∃ E ∈ enc, E.bit = r)
  have hbase := toOuterMeasure_benesGame_le (b := b) (ℓ := ℓ) (c := c) (B_ksk := B_ksk)
    (B_v := B_v) hm ζ hprim enc sRLWELaw _ _ _ encFn dec expected expected {true}
    (tail B_v σ_in) (fun _ => tail B_ksk σ_fwd) (fun _ => tail B_ksk σ_bwd)
    (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_v hsub_in)
    (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_fwd j.val) val_fwd σ_fwd B_ksk (hsub_fwd j.val))
    (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_bwd j.val) val_bwd σ_bwd B_ksk (hsub_bwd j.val))
    (fun s a v rotFwd rotBwd hv hf hb => by
      obtain ⟨rf, rb, hcongr, hfk, hbk⟩ :=
        exists_benesPerm_extended_ksk b enc s rotFwd rotBwd hf hb
      rw [hcongr]
      exact hgood s a v rf rb hv hfk hbk) (by simp)
  have hle : tail B_v σ_in +
      (∑ _ : BenesActiveBit enc, (ℓ : ℝ≥0) * tail B_ksk σ_fwd) +
      (∑ _ : BenesActiveBit enc, (ℓ : ℝ≥0) * tail B_ksk σ_bwd) ≤
      tail B_v σ_in + ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_fwd) +
        ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_bwd) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  exact hbase.trans (ENNReal.coe_le_coe.mpr hle)

/-- **Existential BGV permutation failure bound**: for every column permutation
`π : Equiv.Perm (Fin (2 ^ (m - 1)))`, there exists an encoded Beneš network `enc` of length
`2 * (m - 1) - 1` (depending only on `(m, t, ζ, hprim, π)`) satisfying the sub-Gaussian
decoding-error bound across both rows (`card (BenesActiveBit enc) ≤ m - 1`). -/
theorem exists_bgvBenesPermDecodeErrorGame_le_of_subgaussian {m t : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (π : Equiv.Perm (Fin (2 ^ (m - 1)))) :
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    ∃ enc : List (BenesEncodedLayer m), enc.length = 2 * (m - 1) - 1 ∧
      ∀ {q b ℓ B_ksk B_e : ℕ} {Ω_in Ω_fwd Ω_bwd : Type*}
        [Finite Ω_in] [Finite Ω_fwd] [Finite Ω_bwd]
        [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
        [MeasurableSpace Ω_fwd] [MeasurableSingletonClass Ω_fwd]
        [MeasurableSpace Ω_bwd] [MeasurableSingletonClass Ω_bwd],
        (m ≠ 1 → q ≤ 2 ^ (ℓ * b)) →
        ∀ (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
          (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0),
          (∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure) →
          ∀ (μ_fwd : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_fwd) (val_fwd : Ω_fwd → ℤ) (σ_fwd : ℝ≥0),
            (∀ j r,
              HasSubgaussianMGF (fun x => (val_fwd x : ℝ)) (σ_fwd ^ 2) (μ_fwd j r).toMeasure) →
            ∀ (μ_bwd : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_bwd) (val_bwd : Ω_bwd → ℤ)
              (σ_bwd : ℝ≥0),
              (∀ j r,
                HasSubgaussianMGF (fun x => (val_bwd x : ℝ)) (σ_bwd ^ 2) (μ_bwd j r).toMeasure) →
              ∀ (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
                (hdec : 2 * ((3 * 2 ^ m * (t / 2)) ^ (2 * (m - 1) - 1) * (t / 2 + t * B_e) +
                    benesKsBound (2 ^ m) (t / 2) (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)
                      (2 * (m - 1) - 1) * t) < q),
                let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
                Game.succProbability (bgvBenesPermDecodeErrorGame hm ζ hprim b ℓ enc sRLWELaw
                  ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
                  (fun j => (Probability.PMF.pi (μ_fwd j.val)).map fun ω =>
                    Negacyclic.ofCoeffs fun r => val_fwd (ω r))
                  (fun j => (Probability.PMF.pi (μ_bwd j.val)).map fun ω =>
                    Negacyclic.ofCoeffs fun r => val_bwd (ω r))
                  u (fun row col => u row ((finCongr hh).symm (π (finCongr hh col))))) ≤
                  tail B_e σ_in + ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_fwd) +
                    ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_bwd) := by
  intro hh _
  obtain ⟨enc, hlen, heval⟩ := exists_homBenesPerm_bgv_decrypt hm ζ hprim π
  refine ⟨enc, hlen, fun hq sRLWELaw μ_in val_in σ_in hsub_in μ_fwd val_fwd σ_fwd hsub_fwd
    μ_bwd val_bwd σ_bwd hsub_bwd u hdec => Game.succProbability_le_of_toOuterMeasure_true_le ?_⟩
  let _ : NeZero _ := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  simpa only [bgvBenesPermDecodeErrorGame, pmf_norm] using
    toOuterMeasure_benesGame_le_of_subgaussian_card (b := _) (ℓ := _) (c := t)
      (B_ksk := _) (B_v := _) hm ζ hprim enc sRLWELaw
      μ_in val_in σ_in hsub_in μ_fwd val_fwd σ_fwd hsub_fwd μ_bwd val_bwd σ_bwd hsub_bwd
      (fun s a v => BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)) (BGV.decrypt t) _
      fun s a v rf rb hv hfk hbk => funext fun row => funext fun col =>
        heval hq s rf rb hfk hbk _ _ u (BGV.phase_encrypt t s a v _)
          (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
          (BGV.abs_encrypt_phase_le _ hv) hdec row col

/-- **Existential BFV permutation failure bound**: for every column permutation
`π : Equiv.Perm (Fin (2 ^ (m - 1)))`, there exists an encoded Beneš network `enc` of length
`2 * (m - 1) - 1` (depending only on `(m, t, ζ, hprim, π)`) satisfying the sub-Gaussian
decoding-error bound across both rows (`card (BenesActiveBit enc) ≤ m - 1`). -/
theorem exists_bfvBenesPermDecodeErrorGame_le_of_subgaussian {m t : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (π : Equiv.Perm (Fin (2 ^ (m - 1)))) :
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    ∃ enc : List (BenesEncodedLayer m), enc.length = 2 * (m - 1) - 1 ∧
      ∀ {q b ℓ B_ksk B_v : ℕ} {Ω_in Ω_fwd Ω_bwd : Type*}
        [Finite Ω_in] [Finite Ω_fwd] [Finite Ω_bwd]
        [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
        [MeasurableSpace Ω_fwd] [MeasurableSingletonClass Ω_fwd]
        [MeasurableSpace Ω_bwd] [MeasurableSingletonClass Ω_bwd],
        (m ≠ 1 → q ≤ 2 ^ (ℓ * b)) →
        ∀ (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
          (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0),
          (∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure) →
          ∀ (μ_fwd : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_fwd) (val_fwd : Ω_fwd → ℤ) (σ_fwd : ℝ≥0),
            (∀ j r,
              HasSubgaussianMGF (fun x => (val_fwd x : ℝ)) (σ_fwd ^ 2) (μ_fwd j r).toMeasure) →
            ∀ (μ_bwd : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_bwd) (val_bwd : Ω_bwd → ℤ)
              (σ_bwd : ℝ≥0),
              (∀ j r,
                HasSubgaussianMGF (fun x => (val_bwd x : ℝ)) (σ_bwd ^ 2) (μ_bwd j r).toMeasure) →
              ∀ (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
                (hdec : 2 * (t * ((3 * 2 ^ m * (t / 2)) ^ (2 * (m - 1) - 1) * B_v +
                    benesKsBound (2 ^ m) (t / 2) (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)
                      (2 * (m - 1) - 1)) +
                    (q % t) * ((3 * 2 ^ m * (t / 2)) ^ (2 * (m - 1) - 1) * (t - 1))) < q),
                let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
                Game.succProbability (bfvBenesPermDecodeErrorGame hm ζ hprim b ℓ enc sRLWELaw
                  ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
                  (fun j => (Probability.PMF.pi (μ_fwd j.val)).map fun ω =>
                    Negacyclic.ofCoeffs fun r => val_fwd (ω r))
                  (fun j => (Probability.PMF.pi (μ_bwd j.val)).map fun ω =>
                    Negacyclic.ofCoeffs fun r => val_bwd (ω r))
                  u (fun row col => u row ((finCongr hh).symm (π (finCongr hh col))))) ≤
                  tail B_v σ_in + ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_fwd) +
                    ((m - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_bwd) := by
  intro hh _
  obtain ⟨enc, hlen, heval⟩ := exists_homBenesPerm_bfv_decrypt hm ζ hprim π
  refine ⟨enc, hlen, fun hq sRLWELaw μ_in val_in σ_in hsub_in μ_fwd val_fwd σ_fwd hsub_fwd
    μ_bwd val_bwd σ_bwd hsub_bwd u hdec => Game.succProbability_le_of_toOuterMeasure_true_le ?_⟩
  let _ : NeZero _ := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  simpa only [bfvBenesPermDecodeErrorGame, pmf_norm] using
    toOuterMeasure_benesGame_le_of_subgaussian_card (b := _) (ℓ := _) (c := 1)
      (B_ksk := _) (B_v := _) hm ζ hprim enc sRLWELaw
      μ_in val_in σ_in hsub_in μ_fwd val_fwd σ_fwd hsub_fwd μ_bwd val_bwd σ_bwd hsub_bwd
      (fun s a v => BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)) (BFV.decrypt t) _
      fun s a v rf rb hv hfk hbk => funext fun row => funext fun col =>
        heval hq s rf rb
          (fun r => by simpa only [Nat.cast_one, one_zsmul] using hfk r)
          (fun r => by simpa only [Nat.cast_one, one_zsmul] using hbk r)
          _ u v (BFV.phase_encrypt t s a v _) hv hdec row col

/-! ### 6. Non-Degenerate and Boundary Closed Witnesses -/

private def witBenesL0 : BenesLayer 2 := ⟨1, ![true, false, true, false]⟩
private def witBenesL1 : BenesLayer 2 := ⟨0, ![false, false, true, true]⟩
private def witBenesL2 : BenesLayer 2 := ⟨1, ![false, true, false, true]⟩

private def witBenesE0 : BenesEncodedLayer 3 :=
  ⟨1, Negacyclic.ofCoeffs ![-8, 0, -7, 0, 0, 0, 7, 0],
      Negacyclic.ofCoeffs ![-4, -1, -5, 7, 0, -7, 5, 1],
      Negacyclic.ofCoeffs ![-4, 1, -5, -7, 0, 7, 5, -1]⟩

private def witBenesE1 : BenesEncodedLayer 3 :=
  ⟨0, Negacyclic.ofCoeffs ![-8, -8, 0, 6, 0, -6, 0, 8],
      Negacyclic.ofCoeffs ![-4, 1, -5, -7, 0, 7, 5, -1],
      Negacyclic.ofCoeffs ![-4, 7, 5, 1, 0, -1, -5, -7]⟩

private def witBenesE2 : BenesEncodedLayer 3 :=
  ⟨1, Negacyclic.ofCoeffs ![-8, 0, 7, 0, 0, 0, -7, 0],
      Negacyclic.ofCoeffs ![-4, -7, 5, -1, 0, 1, -5, 7],
      Negacyclic.ofCoeffs ![-4, 7, 5, 1, 0, -1, -5, -7]⟩

private def witBenesU : Fin 2 → Fin 4 → ZMod 17 := ![![1, 2, 3, 4], ![5, 6, 7, 8]]

private def witBenesU' : Fin 2 → Fin 4 → ZMod 17 := ![![2, 2, 3, 4], ![5, 6, 7, 8]]

private def witBenesCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witBenesCoinLaw : PMF (Negacyclic ℤ (2 ^ 3)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => witBenesCoin (ω r)

private theorem witBenes_hprim :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide : 17 ≠ 2) (by decide)

private theorem witBenes_hrel :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    List.Forall₂ (IsBenesMaskTriple (m := 3) (by decide) 3 witBenes_hprim)
      [witBenesL0, witBenesL1, witBenesL2] [witBenesE0, witBenesE1, witBenesE2] := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  all_goals
    refine ⟨rfl, ?_, ?_, ?_⟩
    all_goals
      intro row col
      simp only [batchEquiv_apply, negacyclicCRTEquiv_apply, castPoly, coeffs_mapPoly,
        Int.coe_castRingHom, slotIndex_val]
      revert row col
      decide

private theorem witBenes_hmask :
    ∀ E ∈ ([witBenesE0, witBenesE1, witBenesE2] : List (BenesEncodedLayer 3)),
      (∀ i, |E.stayPt.coeffs i| ≤ (8 : ℕ)) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ (8 : ℕ)) ∧
        (∀ i, |E.bwdPt.coeffs i| ≤ (8 : ℕ)) := fun E hE => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩

private theorem witBenes_tail_le :
    (Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ) ≤ 1 / 1048576 := by
  have hexp : Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 24 :=
    Real.exp_le_half_pow 24 (by norm_num)
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at hexp ⊢
  linarith

private theorem witBenes_coin_tail_zero :
    witBenesCoinLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (6 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  refine hbad fun i => ?_
  dsimp only [witBenesCoin, Negacyclic.coeffs_ofCoeffs]
  cases ω i
  · decide
  · decide

-- W1a-1: Closed `< 1` sub-Gaussian witnesses (`σ = 1`, fair `±1` coins, `m = 3, t = 17, ζ = 3`,
-- `q = 2 ^ 48, b = 4, ℓ = 12, B = 6`, non-cyclic `π = ![2, 0, 3, 1]`) for BGV and BFV games.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hh : 2 ^ 3 / 2 = 2 ^ (3 - 1) := by decide
    let exp := fun row col =>
      benesPermEval [witBenesL0, witBenesL1, witBenesL2]
        (fun j => witBenesU row ((finCongr hh).symm j)) (finCongr hh col)
    (bgvBenesPermDecodeErrorGame (m := 3) (q := 2 ^ 48) (by decide) 3 witBenes_hprim 4 12
      [witBenesE0, witBenesE1, witBenesE2] (PMF.uniformOfFintype _) witBenesCoinLaw
      (fun _ => witBenesCoinLaw) (fun _ => witBenesCoinLaw) witBenesU exp).succProbability < 1 ∧
    (bfvBenesPermDecodeErrorGame (m := 3) (q := 2 ^ 48) (by decide) 3 witBenes_hprim 4 12
      [witBenesE0, witBenesE1, witBenesE2] (PMF.uniformOfFintype _) witBenesCoinLaw
      (fun _ => witBenesCoinLaw) (fun _ => witBenesCoinLaw) witBenesU exp).succProbability < 1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hh exp
  have hsub : ∀ r : Fin (2 ^ 3),
      HasSubgaussianMGF (fun x => (witBenesCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hcard : Fintype.card (BenesActiveBit [witBenesE0, witBenesE1, witBenesE2]) ≤ 2 := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun r : Fin 2 =>
      ∃ E ∈ [witBenesE0, witBenesE1, witBenesE2], E.bit = r)
  have hdec_g : 2 * ((3 * 2 ^ 3 * 8) ^ 3 * (17 / 2 + 17 * 6) +
      benesKsBound (2 ^ 3) 8 (12 * 2 ^ 3 * (2 ^ 4 - 1) * 6) 3 * 17) < 2 ^ 48 := by
    unfold benesKsBound
    decide
  have hdec_f : 2 * (17 * ((3 * 2 ^ 3 * 8) ^ 3 * 6 +
      benesKsBound (2 ^ 3) 8 (12 * 2 ^ 3 * (2 ^ 4 - 1) * 6) 3) +
      (2 ^ 48 % 17) * ((3 * 2 ^ 3 * 8) ^ 3 * (17 - 1))) < 2 ^ 48 := by
    unfold benesKsBound
    decide
  have hlt (x : ℝ≥0) (hx : (x : ℝ) < 1) : x < 1 := by exact_mod_cast hx
  have ht := witBenes_tail_le
  have hc : (Fintype.card (BenesActiveBit [witBenesE0, witBenesE1, witBenesE2]) : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  refine ⟨?_, ?_⟩
  · have h := succProbability_bgvBenesPermDecodeErrorGame_le_of_subgaussian
      (m := 3) (q := 2 ^ 48) (b := 4) (ℓ := 12) (B_ksk := 6) (B_d := 8) (B_e := 6)
      (by decide) 3 witBenes_hprim [witBenesL0, witBenesL1, witBenesL2]
      [witBenesE0, witBenesE1, witBenesE2] witBenes_hrel (fun _ => by decide) witBenes_hmask
      (PMF.uniformOfFintype _) _ witBenesCoin 1 hsub (fun _ _ => _) witBenesCoin 1 (fun _ => hsub)
      (fun _ _ => _) witBenesCoin 1 (fun _ => hsub) witBenesU hdec_g
    refine lt_of_le_of_lt h (hlt _ ?_)
    push_cast
    nlinarith
  · have h := succProbability_bfvBenesPermDecodeErrorGame_le_of_subgaussian
      (m := 3) (q := 2 ^ 48) (b := 4) (ℓ := 12) (B_ksk := 6) (B_d := 8) (B_v := 6)
      (by decide) 3 witBenes_hprim [witBenesL0, witBenesL1, witBenesL2]
      [witBenesE0, witBenesE1, witBenesE2] witBenes_hrel (fun _ => by decide) witBenes_hmask
      (PMF.uniformOfFintype _) _ witBenesCoin 1 hsub (fun _ _ => _) witBenesCoin 1 (fun _ => hsub)
      (fun _ _ => _) witBenesCoin 1 (fun _ => hsub) witBenesU hdec_f
    refine lt_of_le_of_lt h (hlt _ ?_)
    push_cast
    nlinarith

-- W1a-2: Closed `< 1` existential arbitrary-permutation witnesses (`π = ![2, 0, 3, 1]`, `m = 3`,
-- `t = 17, q = 2 ^ 48, b = 4, ℓ = 12, B = 6, σ = 1`) for BGV and BFV.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hh : 2 ^ 3 / 2 = 2 ^ (3 - 1) := by decide
    let πE : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
    (∃ enc : List (BenesEncodedLayer 3), enc.length = 3 ∧
      Game.succProbability (bgvBenesPermDecodeErrorGame (m := 3) (q := 2 ^ 48) (by decide) 3
        witBenes_hprim 4 12 enc (PMF.uniformOfFintype _) witBenesCoinLaw
        (fun _ => witBenesCoinLaw) (fun _ => witBenesCoinLaw) witBenesU
        (fun row col => witBenesU row ((finCongr hh).symm (πE (finCongr hh col))))) < 1) ∧
    (∃ enc : List (BenesEncodedLayer 3), enc.length = 3 ∧
      Game.succProbability (bfvBenesPermDecodeErrorGame (m := 3) (q := 2 ^ 48) (by decide) 3
        witBenes_hprim 4 12 enc (PMF.uniformOfFintype _) witBenesCoinLaw
        (fun _ => witBenesCoinLaw) (fun _ => witBenesCoinLaw) witBenesU
        (fun row col => witBenesU row ((finCongr hh).symm (πE (finCongr hh col))))) < 1) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hh πE
  have hsub : ∀ r : Fin (2 ^ 3),
      HasSubgaussianMGF (fun x => (witBenesCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hdec_g : 2 * ((3 * 2 ^ 3 * (17 / 2)) ^ (2 * (3 - 1) - 1) * (17 / 2 + 17 * 6) +
      benesKsBound (2 ^ 3) (17 / 2) (12 * 2 ^ 3 * (2 ^ 4 - 1) * 6) (2 * (3 - 1) - 1) * 17) <
      2 ^ 48 := by
    unfold benesKsBound
    decide
  have hdec_f : 2 * (17 * ((3 * 2 ^ 3 * (17 / 2)) ^ (2 * (3 - 1) - 1) * 6 +
      benesKsBound (2 ^ 3) (17 / 2) (12 * 2 ^ 3 * (2 ^ 4 - 1) * 6) (2 * (3 - 1) - 1)) +
      (2 ^ 48 % 17) * ((3 * 2 ^ 3 * (17 / 2)) ^ (2 * (3 - 1) - 1) * (17 - 1))) < 2 ^ 48 := by
    unfold benesKsBound
    decide
  have hlt (x : ℝ≥0) (hx : (x : ℝ) < 1) : x < 1 := by exact_mod_cast hx
  have ht := witBenes_tail_le
  refine ⟨?_, ?_⟩
  · obtain ⟨enc, hlen, h⟩ := exists_bgvBenesPermDecodeErrorGame_le_of_subgaussian
      (m := 3) (by decide) 3 witBenes_hprim πE
    have hb := h (q := 2 ^ 48) (b := 4) (ℓ := 12) (B_ksk := 6) (B_e := 6)
      (fun _ => by decide) (PMF.uniformOfFintype _)
      (fun _ => PMF.uniformOfFintype Bool) witBenesCoin 1 hsub
      (fun _ _ => PMF.uniformOfFintype Bool) witBenesCoin 1 (fun _ => hsub)
      (fun _ _ => PMF.uniformOfFintype Bool) witBenesCoin 1 (fun _ => hsub) witBenesU hdec_g
    refine ⟨enc, hlen, lt_of_le_of_lt hb (hlt _ ?_)⟩
    push_cast
    linarith
  · obtain ⟨enc, hlen, h⟩ := exists_bfvBenesPermDecodeErrorGame_le_of_subgaussian
      (m := 3) (by decide) 3 witBenes_hprim πE
    have hb := h (q := 2 ^ 48) (b := 4) (ℓ := 12) (B_ksk := 6) (B_v := 6)
      (fun _ => by decide) (PMF.uniformOfFintype _)
      (fun _ => PMF.uniformOfFintype Bool) witBenesCoin 1 hsub
      (fun _ _ => PMF.uniformOfFintype Bool) witBenesCoin 1 (fun _ => hsub)
      (fun _ _ => PMF.uniformOfFintype Bool) witBenesCoin 1 (fun _ => hsub) witBenesU hdec_f
    refine ⟨enc, hlen, lt_of_le_of_lt hb (hlt _ ?_)⟩
    push_cast
    linarith

-- W1b: Closed exact `= 1` noise-shift failure witnesses for BGV and BFV (`m = 3, t = 17`,
-- `q = 2 ^ 48, q % 17 = 1, b = 4, ℓ = 12, B = 6`, fair `±1` coin base errors).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hh : 2 ^ 3 / 2 = 2 ^ (3 - 1) := by decide
    let exp := fun row col =>
      benesPermEval [witBenesL0, witBenesL1, witBenesL2]
        (fun j => witBenesU row ((finCongr hh).symm j)) (finCongr hh col)
    let bfvShift : Negacyclic ℤ (2 ^ 3) := (BFV.delta (2 ^ 48) 17 : ℤ) •
      (BFV.plainLift ((batchEquiv (by decide) 3 witBenes_hprim).symm witBenesU') -
        BFV.plainLift ((batchEquiv (by decide) 3 witBenes_hprim).symm witBenesU))
    (bgvBenesPermDecodeErrorGame (m := 3) (q := 2 ^ 48) (by decide) 3 witBenes_hprim 4 12
      [witBenesE0, witBenesE1, witBenesE2] (PMF.uniformOfFintype _)
      (witBenesCoinLaw.map (· + ((2 ^ 48 / 17 : ℕ) : ℤ) • 1))
      (fun _ => witBenesCoinLaw) (fun _ => witBenesCoinLaw) witBenesU exp).succProbability = 1 ∧
    (bfvBenesPermDecodeErrorGame (m := 3) (q := 2 ^ 48) (by decide) 3 witBenes_hprim 4 12
      [witBenesE0, witBenesE1, witBenesE2] (PMF.uniformOfFintype _)
      (witBenesCoinLaw.map (bfvShift + ·))
      (fun _ => witBenesCoinLaw) (fun _ => witBenesCoinLaw) witBenesU exp).succProbability = 1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hh exp bfvShift
  have hdec_g : 2 * ((3 * 2 ^ 3 * 8) ^ 3 * (17 / 2 + 17 * 6 + 2 ^ 48 % 17) +
      benesKsBound (2 ^ 3) 8 (12 * 2 ^ 3 * (2 ^ 4 - 1) * 6) 3 * 17) < 2 ^ 48 := by
    unfold benesKsBound
    decide
  have hdec_f : 2 * (17 * ((3 * 2 ^ 3 * 8) ^ 3 * 6 +
      benesKsBound (2 ^ 3) 8 (12 * 2 ^ 3 * (2 ^ 4 - 1) * 6) 3) +
      (2 ^ 48 % 17) * ((3 * 2 ^ 3 * 8) ^ 3 * (17 - 1))) < 2 ^ 48 := by
    unfold benesKsBound
    decide
  have hbgv_ne :
      let u' := fun row col => witBenesU row col -
        ((2 ^ 48 : ℕ) : ZMod 17) * batchEquiv (m := 3) (by decide) 3 witBenes_hprim
          (castPoly (q := 17) (1 : Negacyclic ℤ 8)) row col
      (fun row col => benesPermEval [witBenesL0, witBenesL1, witBenesL2]
        (fun j => u' row ((finCongr hh).symm j)) (finCongr hh col)) ≠ exp := by
    intro u' heq
    have h0 := congrFun (congrFun heq 0) ⟨0, by decide⟩
    simp only [u', exp, map_one, Pi.one_apply] at h0
    revert h0
    decide
  have hbfv_ne :
      (fun row col => benesPermEval [witBenesL0, witBenesL1, witBenesL2]
        (fun j => witBenesU' row ((finCongr hh).symm j)) (finCongr hh col)) ≠ exp := by
    decide
  exact ⟨succProbability_bgvBenesPermDecodeErrorGame_shift_eq_one
      (m := 3) (q := 2 ^ 48) (b := 4) (ℓ := 12) (B_ksk := 6) (B_d := 8) (B_e := 6)
      (by decide) 3 witBenes_hprim [witBenesL0, witBenesL1, witBenesL2]
      [witBenesE0, witBenesE1, witBenesE2] witBenes_hrel (fun _ => by decide) witBenes_hmask
      (PMF.uniformOfFintype _) witBenesCoinLaw _ _ witBenesU 1 Negacyclic.abs_one_coeffs_le
      hbgv_ne hdec_g witBenes_coin_tail_zero (fun _ => witBenes_coin_tail_zero)
      (fun _ => witBenes_coin_tail_zero),
    succProbability_bfvBenesPermDecodeErrorGame_shift_eq_one
      (m := 3) (q := 2 ^ 48) (b := 4) (ℓ := 12) (B_ksk := 6) (B_d := 8) (B_v := 6)
      (by decide) 3 witBenes_hprim [witBenesL0, witBenesL1, witBenesL2]
      [witBenesE0, witBenesE1, witBenesE2] witBenes_hrel (fun _ => by decide) witBenes_hmask
      (PMF.uniformOfFintype _) witBenesCoinLaw _ _ witBenesU witBenesU'
      hbfv_ne hdec_f witBenes_coin_tail_zero (fun _ => witBenes_coin_tail_zero)
      (fun _ => witBenes_coin_tail_zero)⟩

-- W2: Closed boundary witnesses at `enc = []` for both `m = 3` and `m = 1` (`b = 0, ℓ = 0`,
-- empty sums with constant-one tail functions collapsing cleanly to `≤ 0`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim1 : IsPrimitiveRoot (4 : ZMod 17) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let u1 : Fin 2 → Fin 1 → ZMod 17 := fun _ _ => 1
    let coin1 : PMF (Negacyclic ℤ (2 ^ 1)) :=
      (Probability.PMF.pi fun _ : Fin (2 ^ 1) => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun r => witBenesCoin (ω r)
    Game.succProbability (bgvBenesPermDecodeErrorGame (m := 3) (q := 2 ^ 10) (by decide) 3
      witBenes_hprim 0 0 [] (PMF.uniformOfFintype _) witBenesCoinLaw
      (fun r => (List.not_mem_nil r.property.choose_spec.left).elim)
      (fun r => (List.not_mem_nil r.property.choose_spec.left).elim) witBenesU witBenesU) ≤ 0 ∧
    Game.succProbability (bfvBenesPermDecodeErrorGame (m := 1) (q := 2 ^ 10) (by decide) 4 hprim1
      0 0 [] (PMF.uniformOfFintype _) coin1 (fun r => r.val.elim0) (fun r => r.val.elim0)
      u1 u1) ≤ 0 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim1 u1 coin1
  have hc1 : coin1.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (1 : ℤ)} ≤ 0 := by
    rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    refine hbad fun i => ?_
    dsimp only [witBenesCoin, Negacyclic.coeffs_ofCoeffs]
    cases ω i
    · decide
    · decide
  have hc3 : witBenesCoinLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (6 : ℤ)} ≤ 0 :=
    witBenes_coin_tail_zero
  refine ⟨?_, ?_⟩
  · have h := succProbability_bgvBenesPermDecodeErrorGame_le
      (m := 3) (q := 2 ^ 10) (b := 0) (ℓ := 0) (B_ksk := 0) (B_d := 0) (B_e := 6)
      (by decide) 3 witBenes_hprim [] [] .nil (fun h => absurd rfl h)
      (fun _ h => (List.not_mem_nil h).elim) (PMF.uniformOfFintype _) witBenesCoinLaw
      (fun r => (List.not_mem_nil r.property.choose_spec.left).elim)
      (fun r => (List.not_mem_nil r.property.choose_spec.left).elim) witBenesU
      (by
        simp only [List.length_nil, pow_zero, one_mul, benesKsBound]
        decide)
      0 (fun _ => 1) (fun _ => 1) hc3
      (fun r => (List.not_mem_nil r.property.choose_spec.left).elim)
      (fun r => (List.not_mem_nil r.property.choose_spec.left).elim)
    simpa only [benesPermEval, Equiv.symm_apply_apply, zero_add,
      Finset.sum_eq_zero (fun (r : BenesActiveBit ([] : List (BenesEncodedLayer 3))) _ =>
        (List.not_mem_nil r.property.choose_spec.left).elim), add_zero] using h
  · have h := succProbability_bfvBenesPermDecodeErrorGame_le
      (m := 1) (q := 2 ^ 10) (b := 0) (ℓ := 0) (B_ksk := 0) (B_d := 0) (B_v := 1)
      (by decide) 4 hprim1 [] [] .nil (fun h => absurd rfl h)
      (fun _ h => (List.not_mem_nil h).elim) (PMF.uniformOfFintype _) coin1
      (fun r => r.val.elim0) (fun r => r.val.elim0) u1
      (by
        simp only [List.length_nil, pow_zero, one_mul, benesKsBound]
        decide)
      0 (fun _ => 1) (fun _ => 1) hc1 (fun r => r.val.elim0) (fun r => r.val.elim0)
    simpa only [benesPermEval, Equiv.symm_apply_apply, zero_add,
      Finset.sum_eq_zero (fun (r : BenesActiveBit ([] : List (BenesEncodedLayer 1))) _ =>
        r.val.elim0), add_zero] using h

end Cslib.Crypto.RLWE.SlotBatching
