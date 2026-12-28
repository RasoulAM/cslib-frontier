/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.MatMul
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
# Probabilistic Decoding-Error Games for Packed BGV and BFV Matrix Multiplication

Extends `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/MatMul.lean` with probabilistic
decoding-error games, tail-union bounds, sub-Gaussian coefficient specializations, and exact `= 1`
true-target noise-shift failure theorems for depth-1 packed square matrix multiplication
(`slotMatMulBGV` and `slotMatMulBFV`) over the `2 × (2 ^ m / 2)` CRT slot layout (`batchEquiv`)
(background: [JiangKimLauterSong2018], [BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012],
[GentryHaleviSmart2012], [SmartVercauteren2014], [Hoeffding1963], [Vershynin2018]):

1. **Active nonzero rotation-offset key law** (`SlotMatMulActiveRot`, `SlotMatMulKeys`,
   `slotMatMulKeyLaw`, `toOuterMeasure_slotMatMulKeyLaw_bind_le`): samples `c`-scaled rotation keys
   (`c = t` for BGV, `c = 1` for BFV) only over active nonzero offsets
   `δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)` with `δ.val ≠ 0` (empty when `m = 1, r = 1`),
   filling inactive and `δ = 0` slots with zero keys, together with a single relinearization key
   `rlk` (`s → s ^ 2`).
2. **Decoding-error games** (`bgvSlotMatMulDecodeErrorGame`, `bfvSlotMatMulDecodeErrorGame`):
   sample the secret key (`sRLWELaw`), active rotation keys and relinearization key from
   `slotMatMulKeyLaw`, two independent uniform masks `(aA, aB)`, and input errors `(eA, eB)`;
   encrypt `A, B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t)`, evaluate `slotMatMulBGV` or
   `slotMatMulBFV`, decrypt, and return `true` iff the decoded slot vector differs from `expected`.
3. **General, sub-Gaussian, and shift-failure theorems**:
   - `succProbability_{bgv,bfv}SlotMatMulDecodeErrorGame_le`: tail-union bounds charging `δ_A`,
     `δ_B`, active nonzero rotation-key tails, `ℓ * δ_rlk`, and (for BFV) `δ_s`.
   - `succProbability_{bgv,bfv}SlotMatMulDecodeErrorGame_le_of_subgaussian`: independent
     sub-Gaussian coefficient specializations via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
   - `succProbability_{bgv,bfv}SlotMatMulDecodeErrorGame_shift_eq_one`: exact `= 1` true-target
     noise-shift failure via `BGV.phase_encrypt_add_shift` (no divisibility assumption on `q`;
     `hne` forces `t ∤ q`) and `BFV.phase_encrypt_add_shift` (`BFV.delta`-scaled shift `A ↦ A'`).

## Scope

* All games reuse `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean`
  (`toOuterMeasure_pi_scaledKskLaw_bind_le` and `toOuterMeasure_scaledKskLaw_bind_le`) and
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean` (`toOuterMeasure_polyOfCoeffLaw_le`),
  with zero `PMF.pure false` short-circuits.
* `bgvSlotMatMulDecodeErrorGame` is secret-bound-free (arbitrary `PMF (Negacyclic (ZMod q) (2 ^ m))`
  with zero secret-norm tail), whereas `bfvSlotMatMulDecodeErrorGame` samples an integer secret
  `s : Negacyclic ℤ (2 ^ m)` and charges `δ_s` because `BFV.mul` depends on `‖s‖_∞`.
* `[NeZero q]` is required by `slotMatMulKeyLaw` and both games, and is derived from the
  unconditional `hdec : ... < q` hypothesis in all six failure theorems. `hq_decomp` and `δ_rlk`
  remain unguarded because the depth-1 relinearization step runs even at `m = 1, r = 1`.
* `SlotMatMulActiveRot hr` is empty at `m = 1, r = 1`, so the rotation-key tail sum collapses to
  `0` automatically.
* **Total-division convention:** both `*_le_of_subgaussian` theorems accept `σ_* : ℝ≥0` with no
  positivity side condition; at `σ = 0`, Lean's division-by-zero convention evaluates
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial upper bound.
* For BGV exact shift failure (`succProbability_bgvSlotMatMulDecodeErrorGame_shift_eq_one`), there
  is no divisibility assumption on `q`; `hne` forces `t ∤ q` because `(q : ZMod t) = 0` leaves
  `A' = A`.
* Computational RLWE/KDM security, baby-step/giant-step decomposition inside sparse diagonal
  stages, rectangular/padded packing, and asymptotic runtime claims are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.SlotMatMulActiveRot`: subtype of active nonzero rotation
  offsets in `castDiags hr (sigmaDiags r ∪ tauDiags r)`.
* `Cslib.Crypto.RLWE.SlotBatching.SlotMatMulKeys`: named bundle of rotation keys (`rotKeys`) and
  relinearization key (`rlk`) for `slotMatMulBGV` and `slotMatMulBFV`.
* `Cslib.Crypto.RLWE.SlotBatching.slotMatMulKeyLaw`: `c`-scaled product law over active nonzero
  rotation keys and `rlk` (`c = t` for BGV, `c = 1` for BFV).
* `Cslib.Crypto.RLWE.SlotBatching.bgvSlotMatMulDecodeErrorGame`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvSlotMatMulDecodeErrorGame`: decoding-error `Game`s for packed
  depth-1 BGV and BFV square matrix multiplication.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.toOuterMeasure_slotMatMulKeyLaw_bind_le`: generic active-offset
  tail-union bound for `slotMatMulKeyLaw`.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvSlotMatMulDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvSlotMatMulDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvSlotMatMulDecodeErrorGame_shift_eq_one`: BGV
  union bound, sub-Gaussian tail, and exact `= 1` true-target noise-shift failure theorems.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvSlotMatMulDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvSlotMatMulDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvSlotMatMulDecodeErrorGame_shift_eq_one`: BFV
  union bound, sub-Gaussian tail, and exact `= 1` true-target noise-shift failure theorems.

## References

Background references only.

* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], CCS 2018, pp. 1209–1222.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014, pp. 57–81.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS
open Probability ProbabilityTheory
open scoped BigOperators NNReal

/-! ### 1. Active Nonzero Rotation-Offset Key Law and Decoding-Error Games -/

/-- Active nonzero rotation offsets `δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)` with
`δ.val ≠ 0`; empty when `m = 1, r = 1`. -/
abbrev SlotMatMulActiveRot {m r : ℕ} (hr : r * r = 2 ^ m / 2) : Type :=
  {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0}

/-- Named bundle of rotation keys (`rotKeys`) and relinearization key (`rlk`) for `slotMatMulBGV`
and `slotMatMulBFV`. -/
structure SlotMatMulKeys (m q ℓ : ℕ) where
  /-- Rotation keys for Galois automorphisms `τ_{5 ^ δ}`. -/
  rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ
  /-- Relinearization key switching `s ^ 2` back to `s`. -/
  rlk : KeySwitchKey (2 ^ m) q ℓ

/-- Product distribution over `c`-scaled rotation keys restricted to `SlotMatMulActiveRot hr`
(filling inactive and `δ = 0` slots deterministically with zero keys) and a single `c`-scaled
relinearization key `rlk` (`s → s ^ 2`). -/
@[expose] noncomputable def slotMatMulKeyLaw {m r q : ℕ} [NeZero q] (b ℓ c : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (SlotMatMulKeys m q ℓ) := do
  let rot ← Probability.PMF.pi fun δ : SlotMatMulActiveRot hr =>
    kskLaw ℓ b ((rotErrLaws δ).map fun e => castPoly (q := q) ((c : ℤ) • e)) s
      (galoisAutomorph (5 ^ δ.val.val) (Odd.pow odd_five) s)
  let rlk ← kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((c : ℤ) • e)) s (s ^ 2)
  pure ⟨fun δ =>
    if h : δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0 then rot ⟨δ, h⟩
    else ⟨fun _ => ⟨0, 0⟩⟩, rlk⟩

/-- Secret-bound-free decoding-error `Game` for packed depth-1 BGV matrix multiplication: samples
`s` from `sRLWELaw`, keys from `slotMatMulKeyLaw` (`c = t`), independent uniform masks `(aA, aB)`,
and errors `(eA, eB)`; encrypts `(A, B)`, runs `slotMatMulBGV`, and returns `true` iff decoding
differs from `expected`. -/
@[expose] noncomputable def bgvSlotMatMulDecodeErrorGame {m t q r : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ : ℕ) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errALaw errBLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let keys ← slotMatMulKeyLaw b ℓ t hr s rotErrLaws rlkErrLaw
  let aA ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let aB ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let eA ← errALaw
  let eB ← errBLaw
  let ctA := BGV.encrypt t s aA eA
    ((batchEquiv hm ζ hprim).symm fun row => matToVec (A row) ∘ (finCongr hr).symm)
  let ctB := BGV.encrypt t s aB eB
    ((batchEquiv hm ζ hprim).symm fun row => matToVec (B row) ∘ (finCongr hr).symm)
  let out := slotMatMulBGV hm hr ζ hprim b keys.rotKeys keys.rlk ctA ctB
  pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t s out) ≠ expected))

/-- Decoding-error `Game` for packed depth-1 BFV matrix multiplication: samples integer secret `s`
from `sRLWELaw`, unscaled (`c = 1`) keys from `slotMatMulKeyLaw` under `castPoly s`, independent
uniform masks `(aA, aB)`, and errors `(eA, eB)`; encrypts `(A, B)`, runs `slotMatMulBFV`, and
returns `true` iff decoding differs from `expected`. -/
@[expose] noncomputable def bfvSlotMatMulDecodeErrorGame {m t q r : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ : ℕ) (sRLWELaw : PMF (Negacyclic ℤ (2 ^ m)))
    (errALaw errBLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let keys ← slotMatMulKeyLaw b ℓ 1 hr (castPoly s) rotErrLaws rlkErrLaw
  let aA ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let aB ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let eA ← errALaw
  let eB ← errBLaw
  let ctA := BFV.encrypt t (castPoly s) aA eA
    ((batchEquiv hm ζ hprim).symm fun row => matToVec (A row) ∘ (finCongr hr).symm)
  let ctB := BFV.encrypt t (castPoly s) aB eB
    ((batchEquiv hm ζ hprim).symm fun row => matToVec (B row) ∘ (finCongr hr).symm)
  let out := slotMatMulBFV hm hr ζ hprim b keys.rotKeys keys.rlk ctA ctB
  pure (decide (batchEquiv hm ζ hprim (BFV.decrypt t (castPoly s) out) ≠ expected))

/-! ### 2. Generic Active-Offset Key-Law and Game Union Bounds -/

/-- Generic outer-measure union bound for any continuation sampling `keys : SlotMatMulKeys m q ℓ`
from `slotMatMulKeyLaw`: charges only the active nonzero offsets `SlotMatMulActiveRot hr` (zero
when `m = 1, r = 1`) plus `ℓ * δ_rlk`. -/
theorem toOuterMeasure_slotMatMulKeyLaw_bind_le {β : Type*} {m r q : ℕ} [NeZero q]
    (b ℓ c B_ksk : ℕ) (hr : r * r = 2 ^ m / 2) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (δ_rot : SlotMatMulActiveRot hr → ℝ≥0) (δ_rlk : ℝ≥0)
    (hrot : ∀ δ, (rotErrLaws δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot δ)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (ev : Set β) (cont : SlotMatMulKeys m q ℓ → PMF β) {errRest : ℝ≥0}
    (hgood : ∀ rotKeys rlk,
      (∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), δ.val ≠ 0 →
        ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK b s (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) s) (rotKeys δ)
            (fun j => (c : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ (B_ksk : ℤ)) →
      (∃ e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (s ^ 2) rlk (fun j => (c : ℤ) • e_rlk j) ∧
          ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      (cont ⟨rotKeys, rlk⟩).toOuterMeasure ev ≤ errRest) :
    ((slotMatMulKeyLaw b ℓ c hr s rotErrLaws rlkErrLaw).bind cont).toOuterMeasure ev ≤
      ((∑ δ : SlotMatMulActiveRot hr, (ℓ : ℝ≥0) * δ_rot δ) + (ℓ : ℝ≥0) * δ_rlk +
        errRest : ℝ≥0) := by
  simp only [slotMatMulKeyLaw, pmf_norm, add_assoc]
  refine toOuterMeasure_pi_scaledKskLaw_bind_le (q := fun _ => q) (ℓ := fun _ => ℓ)
    (fun _ => b) c B_ksk rotErrLaws (fun _ => s)
    (fun δ => galoisAutomorph (5 ^ δ.val.val) (Odd.pow odd_five) s) δ_rot hrot ev _
    fun rot hrot_ok =>
      toOuterMeasure_scaledKskLaw_bind_le c rlkErrLaw s (s ^ 2) hrlk ev _ fun rlk hrlk_ok =>
        hgood
          (fun δ => if h : δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0
            then rot ⟨δ, h⟩ else ⟨fun _ => ⟨0, 0⟩⟩)
          rlk
          (fun δ hmem hne => by
            rw [dite_eq_left ⟨hmem, hne⟩]
            exact hrot_ok ⟨δ, ⟨hmem, hne⟩⟩)
          hrlk_ok

private theorem toOuterMeasure_slotMatMulGame_le {S : Type*} {m t q r b ℓ c B_ksk B_A B_B : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (sLaw : PMF S) (toZMod : S → Negacyclic (ZMod q) (2 ^ m)) (badS : Set S) (δ_s : ℝ≥0)
    (hs : sLaw.toOuterMeasure badS ≤ δ_s)
    (errALaw errBLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (encFnA encFnB : S → Negacyclic (ZMod q) (2 ^ m) → Negacyclic ℤ (2 ^ m) → Ciphertext (2 ^ m) q)
    (evalFn : (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ) → KeySwitchKey (2 ^ m) q ℓ →
      Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q)
    (dec : S → Ciphertext (2 ^ m) q → Negacyclic (ZMod t) (2 ^ m))
    (got expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (ev : Set Bool)
    (δ_A δ_B : ℝ≥0) (δ_rot : SlotMatMulActiveRot hr → ℝ≥0) (δ_rlk : ℝ≥0)
    (hA : errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_A : ℤ)} ≤ δ_A)
    (hB : errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_B : ℤ)} ≤ δ_B)
    (hrot : ∀ δ, (rotErrLaws δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot δ)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (hgood : ∀ s aA aB eA eB rotKeys rlk, s ∉ badS →
      (∀ i, |eA.coeffs i| ≤ (B_A : ℤ)) → (∀ i, |eB.coeffs i| ≤ (B_B : ℤ)) →
      (∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), δ.val ≠ 0 →
        ∃ e_δ : Fin ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK b (toZMod s) (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (toZMod s))
            (rotKeys δ) (fun j => (c : ℤ) • e_δ j) ∧ ∀ j i, |(e_δ j).coeffs i| ≤ (B_ksk : ℤ)) →
      (∃ e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (toZMod s) ((toZMod s) ^ 2) rlk (fun j => (c : ℤ) • e_rlk j) ∧
          ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      batchEquiv hm ζ hprim (dec s (evalFn rotKeys rlk (encFnA s aA eA) (encFnB s aB eB))) = got)
    (hev : decide (got ≠ expected) ∉ ev) :
    (sLaw.bind fun s =>
      (slotMatMulKeyLaw b ℓ c hr (toZMod s) rotErrLaws rlkErrLaw).bind fun keys =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun aA =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun aB =>
            errALaw.bind fun eA =>
              errBLaw.bind fun eB =>
                PMF.pure (decide (batchEquiv hm ζ hprim
                  (dec s (evalFn keys.rotKeys keys.rlk (encFnA s aA eA) (encFnB s aB eB))) ≠
                  expected))).toOuterMeasure ev ≤
      (δ_s + δ_A + δ_B + (∑ δ : SlotMatMulActiveRot hr, (ℓ : ℝ≥0) * δ_rot δ) +
        (ℓ : ℝ≥0) * δ_rlk : ℝ≥0) := by
  have hsum : (δ_s + δ_A + δ_B + (∑ δ : SlotMatMulActiveRot hr, (ℓ : ℝ≥0) * δ_rot δ) +
        (ℓ : ℝ≥0) * δ_rlk : ℝ≥0) =
      δ_s + ((∑ δ : SlotMatMulActiveRot hr, (ℓ : ℝ≥0) * δ_rot δ) + (ℓ : ℝ≥0) * δ_rlk +
        (δ_A + δ_B)) := by abel
  rw [hsum, ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add sLaw _ badS ev _ fun s _ hs_ok => ?_).trans
    (add_le_add hs le_rfl)
  refine toOuterMeasure_slotMatMulKeyLaw_bind_le b ℓ c B_ksk hr (toZMod s)
    rotErrLaws rlkErrLaw δ_rot δ_rlk hrot hrlk ev _ fun rotKeys rlk hrot_ok hrlk_ok => ?_
  refine PMF.toOuterMeasure_bind_le _ _ _ fun aA => PMF.toOuterMeasure_bind_le _ _ _ fun aB => ?_
  rw [ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add errALaw _ {e | ¬ ∀ i, |e.coeffs i| ≤ (B_A : ℤ)} ev _
    fun eA _ heA => ?_).trans (add_le_add hA le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add errBLaw _ {e | ¬ ∀ i, |e.coeffs i| ≤ (B_B : ℤ)} ev 0
    fun eB _ heB => ?_).trans (by
      rw [add_zero]
      exact hB)
  rw [PMF.toOuterMeasure_pure_apply,
    hgood s aA aB eA eB rotKeys rlk hs_ok (not_not.mp heA) (not_not.mp heB) hrot_ok hrlk_ok,
    ite_eq_right hev]

/-! ### 3. BGV Packed Matrix Multiplication Failure Theorems -/

/-- General tail union bound for `bgvSlotMatMulDecodeErrorGame`: derives `NeZero q` from `hdec`
and charges `δ_A`, `δ_B`, active nonzero rotation-key tails, and `ℓ * δ_rlk`. -/
theorem succProbability_bgvSlotMatMulDecodeErrorGame_le {m t q r b ℓ B_ksk B_A B_B : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errALaw errBLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (hdec : 2 * slotMatMulBGVNoise m r t b ℓ B_ksk (t / 2 + t * max B_A B_B) < q)
    (δ_A δ_B : ℝ≥0) (δ_rot : SlotMatMulActiveRot hr → ℝ≥0) (δ_rlk : ℝ≥0)
    (hA : errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_A : ℤ)} ≤ δ_A)
    (hB : errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_B : ℤ)} ≤ δ_B)
    (hrot : ∀ δ, (rotErrLaws δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot δ)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    Game.succProbability (bgvSlotMatMulDecodeErrorGame hm hr ζ hprim b ℓ sRLWELaw
      errALaw errBLaw rotErrLaws rlkErrLaw A B
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm)) ≤
      δ_A + δ_B + (∑ δ : SlotMatMulActiveRot hr, (ℓ : ℝ≥0) * δ_rot δ) + (ℓ : ℝ≥0) * δ_rlk := by
  intro _
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bgvSlotMatMulDecodeErrorGame, pmf_norm, zero_add, id_eq] using
    toOuterMeasure_slotMatMulGame_le (c := t) (B_ksk := B_ksk) (B_A := B_A) (B_B := B_B)
      hm hr ζ hprim sRLWELaw id ∅ 0 (by simp) errALaw errBLaw rotErrLaws rlkErrLaw
      (fun s a e => BGV.encrypt t s a e
        ((batchEquiv hm ζ hprim).symm fun row => matToVec (A row) ∘ (finCongr hr).symm))
      (fun s a e => BGV.encrypt t s a e
        ((batchEquiv hm ζ hprim).symm fun row => matToVec (B row) ∘ (finCongr hr).symm))
      (slotMatMulBGV hm hr ζ hprim b) (BGV.decrypt t)
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm)
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm) {true} δ_A δ_B δ_rot δ_rlk
      hA hB hrot hrlk
      (fun s aA aB eA eB rotKeys rlk _ heA heB hrot_ok ⟨e_rlk, hrlk_ok, he_rlk⟩ =>
        bgv_batchEquiv_decrypt_slotMatMul hm hr ζ hprim b hq_decomp s rotKeys hrot_ok rlk e_rlk
          hrlk_ok he_rlk _ _ _ _ A B (BGV.phase_encrypt t s aA eA _) (BGV.phase_encrypt t s aB eB _)
          (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero,
                RingEquiv.apply_symm_apply])
          (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero,
                RingEquiv.apply_symm_apply])
          (fun i => (BGV.abs_encrypt_phase_le _ heA i).trans (by
            exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left t (Nat.le_max_left B_A B_B)) _))
          (fun i => (BGV.abs_encrypt_phase_le _ heB i).trans (by
            exact_mod_cast Nat.add_le_add_left
              (Nat.mul_le_mul_left t (Nat.le_max_right B_A B_B)) _))
          hdec)
      (by simp)

/-- Sub-Gaussian specialization for `bgvSlotMatMulDecodeErrorGame` via
`RLWE.toOuterMeasure_polyOfCoeffLaw_le` (no positivity guard on `σ_*`). -/
theorem succProbability_bgvSlotMatMulDecodeErrorGame_le_of_subgaussian
    {m t q r b ℓ B_ksk B_A B_B : ℕ} [Fact t.Prime]
    {Ω_A Ω_B Ω_rot Ω_rlk : Type*} [Finite Ω_A] [Finite Ω_B] [Finite Ω_rot] [Finite Ω_rlk]
    [MeasurableSpace Ω_A] [MeasurableSingletonClass Ω_A]
    [MeasurableSpace Ω_B] [MeasurableSingletonClass Ω_B]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_A : Fin (2 ^ m) → PMF Ω_A) (val_A : Ω_A → ℤ) (σ_A : ℝ≥0)
    (hsub_A : ∀ i, HasSubgaussianMGF (fun x => (val_A x : ℝ)) (σ_A ^ 2) (μ_A i).toMeasure)
    (μ_B : Fin (2 ^ m) → PMF Ω_B) (val_B : Ω_B → ℤ) (σ_B : ℝ≥0)
    (hsub_B : ∀ i, HasSubgaussianMGF (fun x => (val_B x : ℝ)) (σ_B ^ 2) (μ_B i).toMeasure)
    (μ_rot : SlotMatMulActiveRot hr → Fin (2 ^ m) → PMF Ω_rot) (val_rot : Ω_rot → ℤ) (σ_rot : ℝ≥0)
    (hsub_rot :
      ∀ δ i, HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot δ i).toMeasure)
    (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (hsub_rlk : ∀ i, HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (hdec : 2 * slotMatMulBGVNoise m r t b ℓ B_ksk (t / 2 + t * max B_A B_B) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    Game.succProbability (bgvSlotMatMulDecodeErrorGame hm hr ζ hprim b ℓ sRLWELaw
      ((Probability.PMF.pi μ_A).map fun ω => Negacyclic.ofCoeffs fun i => val_A (ω i))
      ((Probability.PMF.pi μ_B).map fun ω => Negacyclic.ofCoeffs fun i => val_B (ω i))
      (fun δ => (Probability.PMF.pi (μ_rot δ)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rot (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      A B (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm)) ≤
      tail B_A σ_A + tail B_B σ_B +
        (Fintype.card (SlotMatMulActiveRot hr) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_rot) +
        (ℓ : ℝ≥0) * tail B_ksk σ_rlk := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    succProbability_bgvSlotMatMulDecodeErrorGame_le hm hr ζ hprim hq_decomp sRLWELaw
      _ _ _ _ A B hdec _ _ (fun _ => _) _
      (toOuterMeasure_polyOfCoeffLaw_le μ_A val_A σ_A B_A hsub_A)
      (toOuterMeasure_polyOfCoeffLaw_le μ_B val_B σ_B B_B hsub_B)
      (fun δ => toOuterMeasure_polyOfCoeffLaw_le (μ_rot δ) val_rot σ_rot B_ksk (hsub_rot δ))
      (toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk B_ksk hsub_rlk)

/-- Exact `= 1` true-target failure probability for `bgvSlotMatMulDecodeErrorGame` when shifting
`errALaw` by `((q / t : ℕ) : ℤ) • uShift` (`‖uShift‖_∞ ≤ 1`), with no divisibility assumption on
`q` (`hne` forces `t ∤ q`). -/
theorem succProbability_bgvSlotMatMulDecodeErrorGame_shift_eq_one
    {m t q r b ℓ B_ksk B_A B_B : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errALaw errBLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (A A' B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t)) (uShift : Negacyclic ℤ (2 ^ m))
    (huShift : ∀ i, |uShift.coeffs i| ≤ 1)
    (hA' : ∀ row, matToVec (A' row) ∘ (finCongr hr).symm = fun j =>
      matToVec (A row) ((finCongr hr).symm j) -
        (q : ZMod t) * batchEquiv hm ζ hprim (castPoly (q := t) uShift) row j)
    (hne : (fun row => matToVec (A' row * B row) ∘ (finCongr hr).symm) ≠
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm))
    (hdec : 2 * slotMatMulBGVNoise m r t b ℓ B_ksk (t / 2 + t * max B_A B_B + q % t) < q)
    (hA : errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_A : ℤ)} ≤ 0)
    (hB : errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_B : ℤ)} ≤ 0)
    (hrot : ∀ δ, (rotErrLaws δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    Game.succProbability (bgvSlotMatMulDecodeErrorGame hm hr ζ hprim b ℓ sRLWELaw
      (errALaw.map (· + ((q / t : ℕ) : ℤ) • uShift)) errBLaw rotErrLaws rlkErrLaw A B
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm)) = 1 := by
  intro _
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvSlotMatMulDecodeErrorGame, pmf_norm, PMF.bind_map, Function.comp_def, mul_zero,
    Finset.sum_const_zero, add_zero, ENNReal.coe_zero, id_eq] using
    toOuterMeasure_slotMatMulGame_le (c := t) (B_ksk := B_ksk) (B_A := B_A) (B_B := B_B)
      hm hr ζ hprim sRLWELaw id ∅ 0 (by simp) errALaw errBLaw rotErrLaws rlkErrLaw
      (fun s a e => BGV.encrypt t s a (e + ((q / t : ℕ) : ℤ) • uShift)
        ((batchEquiv hm ζ hprim).symm fun row => matToVec (A row) ∘ (finCongr hr).symm))
      (fun s a e => BGV.encrypt t s a e
        ((batchEquiv hm ζ hprim).symm fun row => matToVec (B row) ∘ (finCongr hr).symm))
      (slotMatMulBGV hm hr ζ hprim b) (BGV.decrypt t)
      (fun row => matToVec (A' row * B row) ∘ (finCongr hr).symm)
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm) {false} 0 0 (fun _ => 0) 0
      hA hB hrot hrlk
      (fun s aA aB eA eB rotKeys rlk _ heA heB hrot_ok ⟨e_rlk, hrlk_ok, he_rlk⟩ => by
        obtain ⟨hphA, hmodA, hbdA⟩ := BGV.phase_encrypt_add_shift s aA eA uShift heA huShift
          ((batchEquiv hm ζ hprim).symm fun row => matToVec (A row) ∘ (finCongr hr).symm)
        refine bgv_batchEquiv_decrypt_slotMatMul hm hr ζ hprim b hq_decomp s rotKeys hrot_ok rlk
          e_rlk hrlk_ok he_rlk _ _ _ _ A' B hphA (BGV.phase_encrypt t s aB eB _) ?_
          (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero,
                RingEquiv.apply_symm_apply])
          (fun i => (hbdA i).trans (by
            exact_mod_cast Nat.add_le_add_right
              (Nat.add_le_add_left (Nat.mul_le_mul_left t (Nat.le_max_left B_A B_B)) _) _))
          (fun i => (BGV.abs_encrypt_phase_le _ heB i).trans (by
            exact_mod_cast (Nat.add_le_add_left
              (Nat.mul_le_mul_left t (Nat.le_max_right B_A B_B)) _).trans (Nat.le_add_right _ _)))
          hdec
        rw [hmodA, map_sub, RingEquiv.apply_symm_apply]
        funext row j
        rw [Pi.sub_apply, Pi.sub_apply, Nat.cast_smul_eq_nsmul (ZMod t), map_nsmul,
          Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, hA']
        rfl)
      (by
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not]
        exact hne)

/-! ### 4. BFV Packed Matrix Multiplication Failure Theorems -/

/-- General tail union bound for `bfvSlotMatMulDecodeErrorGame`: derives `NeZero q` from `hdec`
and charges `δ_s`, `δ_A`, `δ_B`, active nonzero rotation-key tails, and `ℓ * δ_rlk`. -/
theorem succProbability_bfvSlotMatMulDecodeErrorGame_le {m t q r b ℓ B_ksk B_s B_A B_B : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic ℤ (2 ^ m)))
    (errALaw errBLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (hdec : 2 * (t * slotMatMulBFVNoise m r t q b ℓ B_ksk B_s (max B_A B_B) +
      (q % t) * (r * (t - 1))) < q)
    (δ_s δ_A δ_B : ℝ≥0) (δ_rot : SlotMatMulActiveRot hr → ℝ≥0) (δ_rlk : ℝ≥0)
    (hs : sRLWELaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hA : errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_A : ℤ)} ≤ δ_A)
    (hB : errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_B : ℤ)} ≤ δ_B)
    (hrot : ∀ δ, (rotErrLaws δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot δ)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    Game.succProbability (bfvSlotMatMulDecodeErrorGame (q := q) hm hr ζ hprim b ℓ sRLWELaw
      errALaw errBLaw rotErrLaws rlkErrLaw A B
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm)) ≤
      δ_s + δ_A + δ_B + (∑ δ : SlotMatMulActiveRot hr, (ℓ : ℝ≥0) * δ_rot δ) +
        (ℓ : ℝ≥0) * δ_rlk := by
  intro _
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bfvSlotMatMulDecodeErrorGame, pmf_norm] using
    toOuterMeasure_slotMatMulGame_le (c := 1) (B_ksk := B_ksk) (B_A := B_A) (B_B := B_B)
      hm hr ζ hprim sRLWELaw castPoly {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} δ_s hs
      errALaw errBLaw rotErrLaws rlkErrLaw
      (fun s a e => BFV.encrypt t (castPoly s) a e
        ((batchEquiv hm ζ hprim).symm fun row => matToVec (A row) ∘ (finCongr hr).symm))
      (fun s a e => BFV.encrypt t (castPoly s) a e
        ((batchEquiv hm ζ hprim).symm fun row => matToVec (B row) ∘ (finCongr hr).symm))
      (slotMatMulBFV hm hr ζ hprim b) (fun s ct => BFV.decrypt t (castPoly s) ct)
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm)
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm) {true}
      δ_A δ_B δ_rot δ_rlk hA hB hrot hrlk
      (fun s aA aB eA eB rotKeys rlk hs_ok heA heB hrot_ok ⟨e_rlk, hrlk_ok, he_rlk⟩ =>
        bfv_batchEquiv_decrypt_slotMatMul hm hr ζ hprim b hq_decomp s (not_not.mp hs_ok) rotKeys
          (fun δ hmem hne => by simpa only [Nat.cast_one, one_zsmul] using hrot_ok δ hmem hne)
          rlk e_rlk (by simpa only [Nat.cast_one, one_zsmul] using hrlk_ok) he_rlk _ _ A B eA eB
          (BFV.phase_encrypt t (castPoly s) aA eA _) (BFV.phase_encrypt t (castPoly s) aB eB _)
          (fun i => (heA i).trans (by exact_mod_cast Nat.le_max_left B_A B_B))
          (fun i => (heB i).trans (by exact_mod_cast Nat.le_max_right B_A B_B)) hdec)
      (by simp)

/-- Sub-Gaussian specialization for `bfvSlotMatMulDecodeErrorGame` via
`RLWE.toOuterMeasure_polyOfCoeffLaw_le` (no positivity guard on `σ_*`). -/
theorem succProbability_bfvSlotMatMulDecodeErrorGame_le_of_subgaussian
    {m t q r b ℓ B_ksk B_s B_A B_B : ℕ} [Fact t.Prime]
    {Ω_s Ω_A Ω_B Ω_rot Ω_rlk : Type*}
    [Finite Ω_s] [Finite Ω_A] [Finite Ω_B] [Finite Ω_rot] [Finite Ω_rlk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_A] [MeasurableSingletonClass Ω_A]
    [MeasurableSpace Ω_B] [MeasurableSingletonClass Ω_B]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (μ_A : Fin (2 ^ m) → PMF Ω_A) (val_A : Ω_A → ℤ) (σ_A : ℝ≥0)
    (hsub_A : ∀ i, HasSubgaussianMGF (fun x => (val_A x : ℝ)) (σ_A ^ 2) (μ_A i).toMeasure)
    (μ_B : Fin (2 ^ m) → PMF Ω_B) (val_B : Ω_B → ℤ) (σ_B : ℝ≥0)
    (hsub_B : ∀ i, HasSubgaussianMGF (fun x => (val_B x : ℝ)) (σ_B ^ 2) (μ_B i).toMeasure)
    (μ_rot : SlotMatMulActiveRot hr → Fin (2 ^ m) → PMF Ω_rot) (val_rot : Ω_rot → ℤ) (σ_rot : ℝ≥0)
    (hsub_rot :
      ∀ δ i, HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot δ i).toMeasure)
    (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (hsub_rlk : ∀ i, HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (A B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (hdec : 2 * (t * slotMatMulBFVNoise m r t q b ℓ B_ksk B_s (max B_A B_B) +
      (q % t) * (r * (t - 1))) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    Game.succProbability (bfvSlotMatMulDecodeErrorGame (q := q) hm hr ζ hprim b ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_A).map fun ω => Negacyclic.ofCoeffs fun i => val_A (ω i))
      ((Probability.PMF.pi μ_B).map fun ω => Negacyclic.ofCoeffs fun i => val_B (ω i))
      (fun δ => (Probability.PMF.pi (μ_rot δ)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rot (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      A B (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm)) ≤
      tail B_s σ_s + tail B_A σ_A + tail B_B σ_B +
        (Fintype.card (SlotMatMulActiveRot hr) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_rot) +
        (ℓ : ℝ≥0) * tail B_ksk σ_rlk := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    succProbability_bfvSlotMatMulDecodeErrorGame_le hm hr ζ hprim hq_decomp
      _ _ _ _ _ A B hdec _ _ _ (fun _ => _) _
      (toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
      (toOuterMeasure_polyOfCoeffLaw_le μ_A val_A σ_A B_A hsub_A)
      (toOuterMeasure_polyOfCoeffLaw_le μ_B val_B σ_B B_B hsub_B)
      (fun δ => toOuterMeasure_polyOfCoeffLaw_le (μ_rot δ) val_rot σ_rot B_ksk (hsub_rot δ))
      (toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk B_ksk hsub_rlk)

/-- Exact `= 1` true-target failure probability for `bfvSlotMatMulDecodeErrorGame` under the
`BFV.delta`-scaled shift `Δ • plainLift (mA' - mA)` via `BFV.phase_encrypt_add_shift` (explicitly
tracking wrap noise `q % t`). -/
theorem succProbability_bfvSlotMatMulDecodeErrorGame_shift_eq_one
    {m t q r b ℓ B_ksk B_s B_A B_B : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic ℤ (2 ^ m)))
    (errALaw errBLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaws : SlotMatMulActiveRot hr → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (A A' B : Fin 2 → Matrix (Fin r) (Fin r) (ZMod t))
    (hne : (fun row => matToVec (A' row * B row) ∘ (finCongr hr).symm) ≠
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm))
    (hdec : 2 * (t * slotMatMulBFVNoise m r t q b ℓ B_ksk B_s (max (B_A + q % t) B_B) +
      (q % t) * (r * (t - 1))) < q)
    (hs : sRLWELaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ 0)
    (hA : errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_A : ℤ)} ≤ 0)
    (hB : errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_B : ℤ)} ≤ 0)
    (hrot : ∀ δ, (rotErrLaws δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let mA := (batchEquiv hm ζ hprim).symm fun row => matToVec (A row) ∘ (finCongr hr).symm
    let mA' := (batchEquiv hm ζ hprim).symm fun row => matToVec (A' row) ∘ (finCongr hr).symm
    let shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) • BFV.plainLift (mA' - mA)
    Game.succProbability (bfvSlotMatMulDecodeErrorGame (q := q) hm hr ζ hprim b ℓ sRLWELaw
      (errALaw.map (· + shift)) errBLaw rotErrLaws rlkErrLaw A B
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm)) = 1 := by
  intro _ mA mA' shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bfvSlotMatMulDecodeErrorGame, pmf_norm, PMF.bind_map, Function.comp_def, mul_zero,
    Finset.sum_const_zero, add_zero, ENNReal.coe_zero, mA] using
    toOuterMeasure_slotMatMulGame_le (c := 1) (B_ksk := B_ksk) (B_A := B_A) (B_B := B_B)
      hm hr ζ hprim sRLWELaw castPoly {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} 0 hs
      errALaw errBLaw rotErrLaws rlkErrLaw
      (fun s a e => BFV.encrypt t (castPoly s) a (e + shift) mA)
      (fun s a e => BFV.encrypt t (castPoly s) a e
        ((batchEquiv hm ζ hprim).symm fun row => matToVec (B row) ∘ (finCongr hr).symm))
      (slotMatMulBFV hm hr ζ hprim b) (fun s ct => BFV.decrypt t (castPoly s) ct)
      (fun row => matToVec (A' row * B row) ∘ (finCongr hr).symm)
      (fun row => matToVec (A row * B row) ∘ (finCongr hr).symm) {false} 0 0 (fun _ => 0) 0
      hA hB hrot hrlk
      (fun s aA aB eA eB rotKeys rlk hs_ok heA heB hrot_ok ⟨e_rlk, hrlk_ok, he_rlk⟩ => by
        obtain ⟨hphA, hbdA⟩ := BFV.phase_encrypt_add_shift (castPoly s) aA eA heA mA (mA' - mA)
        rw [add_sub_cancel] at hphA
        exact bfv_batchEquiv_decrypt_slotMatMul hm hr ζ hprim b hq_decomp s (not_not.mp hs_ok)
          rotKeys
          (fun δ hmem hne => by simpa only [Nat.cast_one, one_zsmul] using hrot_ok δ hmem hne)
          rlk e_rlk (by simpa only [Nat.cast_one, one_zsmul] using hrlk_ok) he_rlk _ _ A' B _ eB
          hphA (BFV.phase_encrypt t (castPoly s) aB eB _)
          (fun i => (hbdA i).trans (by exact_mod_cast Nat.le_max_left (B_A + q % t) B_B))
          (fun i => (heB i).trans (by exact_mod_cast Nat.le_max_right (B_A + q % t) B_B)) hdec)
      (by
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not]
        exact hne)

/-! ### 5. Non-Degenerate and Boundary Closed Witnesses -/

private def witMatA : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) :=
  ![Matrix.of ![![1, 2], ![3, 4]], Matrix.of ![![2, 0], ![1, 3]]]

private def witMatB : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) :=
  ![Matrix.of ![![0, 1], ![1, 2]], Matrix.of ![![1, 4], ![2, 1]]]

private def witMatA' : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) :=
  fun row => witMatA row - Matrix.of fun _ _ => 1

private def witMatCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witMatCoinLaw : PMF (Negacyclic ℤ (2 ^ 3)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witMatCoin (ω i)

private theorem witMat_hprim :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide : 17 ≠ 2) (by decide)

private theorem witMat_tail_le :
    (Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ) ≤ 1 / 1048576 := by
  have hexp : Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 24 :=
    Real.exp_le_half_pow 24 (by norm_num)
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at hexp ⊢
  linarith

private theorem witMat_coin_tail_zero :
    witMatCoinLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (6 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  refine hbad fun i => ?_
  dsimp only [witMatCoin, Negacyclic.coeffs_ofCoeffs]
  cases ω i
  · decide
  · decide

private theorem witMat_bfv_hdec {B_in : ℕ} (hB : B_in ≤ 7) :
    2 * (17 * slotMatMulBFVNoise 3 2 17 (2 ^ 72) 4 18 6 6 B_in +
      (2 ^ 72 % 17) * (2 * (17 - 1))) < 2 ^ 72 := by
  have hmono : slotMatMulBFVNoise 3 2 17 (2 ^ 72) 4 18 6 6 B_in ≤
      slotMatMulBFVNoise 3 2 17 (2 ^ 72) 4 18 6 6 7 := by
    dsimp only [slotMatMulBFVNoise, BFV.mulNoise, BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
    gcongr
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 17 hmono)
    _)) ?_
  have hmod : 2 ^ 72 % 17 = 1 := by norm_num
  have hfl : ⌊BFV.tensorNoiseBound (2 ^ 3) 17 (2 ^ 72) 6
      (min 2 2 * 2 ^ 3 * (17 / 2) *
          ((2 * 2 - 1) * 2 ^ 3 * (17 / 2) * 7 +
            (2 * 2 - 2) * 2 ^ 3 * (17 / 2) * (18 * 2 ^ 3 * (2 ^ 4 - 1) * 6)) +
        (if 2 ≤ 1 then 0 else 2) * 2 ^ 3 * (17 / 2) * (18 * 2 ^ 3 * (2 ^ 4 - 1) * 6) +
        1 * ((min 2 2 * 2 ^ 3 * (17 / 2) *
          ((2 * 2 - 1) * 2 ^ 3 * (17 / 2) * (17 - 1)) + 17 - 1) / 17))
      (2 ^ 3 * (17 / 2) *
          (2 * 2 ^ 3 * (17 / 2) * 7 +
            (2 - 1) * 2 ^ 3 * (17 / 2) * (18 * 2 ^ 3 * (2 ^ 4 - 1) * 6)) +
        (if 2 ≤ 1 then 0 else 1) * 2 ^ 3 * (17 / 2) * (18 * 2 ^ 3 * (2 ^ 4 - 1) * 6) +
        1 * ((2 ^ 3 * (17 / 2) * (2 * 2 ^ 3 * (17 / 2) * (17 - 1)) + 17 - 1) / 17))⌋₊ ≤
      10 ^ 16 := by
    apply Nat.floor_le_of_le
    norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
  dsimp only [slotMatMulBFVNoise, BFV.mulNoise]
  rw [hmod]
  omega

-- W1a: Closed `< 1` sub-Gaussian witnesses (`σ = 1`, fair `±1` coins, `m = 3, r = 2, t = 17`,
-- `ζ = 3, q = 2 ^ 72, q % 17 = 1, b = 4, ℓ = 18, B = 6`, non-commuting `2 × 2` matrices) for BGV
-- and BFV.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let exp := fun row => matToVec (witMatA row * witMatB row) ∘
      (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
    witMatA 0 * witMatB 0 ≠ witMatB 0 * witMatA 0 ∧
    (bgvSlotMatMulDecodeErrorGame (m := 3) (q := 2 ^ 72) (r := 2) (by decide) rfl 3 witMat_hprim
      4 18 (PMF.uniformOfFintype _) witMatCoinLaw witMatCoinLaw (fun _ => witMatCoinLaw)
      witMatCoinLaw witMatA witMatB exp).succProbability < 1 ∧
    (bfvSlotMatMulDecodeErrorGame (m := 3) (q := 2 ^ 72) (r := 2) (by decide) rfl 3 witMat_hprim
      4 18 witMatCoinLaw witMatCoinLaw witMatCoinLaw (fun _ => witMatCoinLaw)
      witMatCoinLaw witMatA witMatB exp).succProbability < 1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro exp
  have hnc : witMatA 0 * witMatB 0 ≠ witMatB 0 * witMatA 0 := by
    intro h
    have h00 := congrArg (fun M => M 0 0) h
    simp only [witMatA, witMatB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    exact absurd h00 (by decide)
  have hsub : ∀ i : Fin (2 ^ 3),
      HasSubgaussianMGF (fun x => (witMatCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hcard : Fintype.card (SlotMatMulActiveRot (m := 3) (r := 2) rfl) ≤ 4 :=
    (Fintype.card_subtype_le _).trans (by decide)
  have hlt (x : ℝ≥0) (hx : (x : ℝ) < 1) : x < 1 := by exact_mod_cast hx
  have ht := witMat_tail_le
  have hc : (Fintype.card (SlotMatMulActiveRot (m := 3) (r := 2) rfl) : ℝ) ≤ 4 := by
    exact_mod_cast hcard
  refine ⟨hnc, ?_, ?_⟩
  · have h := succProbability_bgvSlotMatMulDecodeErrorGame_le_of_subgaussian
      (m := 3) (q := 2 ^ 72) (r := 2) (b := 4) (ℓ := 18) (B_ksk := 6) (B_A := 6) (B_B := 6)
      (by decide) rfl 3 witMat_hprim (by decide) (PMF.uniformOfFintype _)
      _ witMatCoin 1 hsub _ witMatCoin 1 hsub (fun _ _ => _) witMatCoin 1 (fun _ => hsub)
      _ witMatCoin 1 hsub witMatA witMatB (by norm_num [slotMatMulBGVNoise])
    refine lt_of_le_of_lt h (hlt _ ?_)
    push_cast
    nlinarith
  · have h := succProbability_bfvSlotMatMulDecodeErrorGame_le_of_subgaussian
      (m := 3) (q := 2 ^ 72) (r := 2) (b := 4) (ℓ := 18) (B_ksk := 6) (B_s := 6) (B_A := 6)
      (B_B := 6) (by decide) rfl 3 witMat_hprim (by decide)
      _ witMatCoin 1 hsub _ witMatCoin 1 hsub _ witMatCoin 1 hsub
      (fun _ _ => _) witMatCoin 1 (fun _ => hsub) _ witMatCoin 1 hsub witMatA witMatB
      (witMat_bfv_hdec (by decide))
    refine lt_of_le_of_lt h (hlt _ ?_)
    push_cast
    nlinarith

-- W1b: Closed exact `= 1` true-target noise-shift failure witnesses for BGV and BFV (`m = 3`,
-- `r = 2, t = 17, q = 2 ^ 72, q % 17 = 1, b = 4, ℓ = 18, B = 6`, fair `±1` coin base errors).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let exp := fun row => matToVec (witMatA row * witMatB row) ∘
      (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
    let mA := (batchEquiv (m := 3) (by decide) 3 witMat_hprim).symm
      fun row => matToVec (witMatA row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
    let mA' := (batchEquiv (m := 3) (by decide) 3 witMat_hprim).symm
      fun row => matToVec (witMatA' row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm
    let bfvShift : Negacyclic ℤ (2 ^ 3) := (BFV.delta (2 ^ 72) 17 : ℤ) • BFV.plainLift (mA' - mA)
    (bgvSlotMatMulDecodeErrorGame (m := 3) (q := 2 ^ 72) (r := 2) (by decide) rfl 3 witMat_hprim
      4 18 (PMF.uniformOfFintype _) (witMatCoinLaw.map (· + ((2 ^ 72 / 17 : ℕ) : ℤ) • 1))
      witMatCoinLaw (fun _ => witMatCoinLaw) witMatCoinLaw witMatA witMatB exp).succProbability =
      1 ∧
    (bfvSlotMatMulDecodeErrorGame (m := 3) (q := 2 ^ 72) (r := 2) (by decide) rfl 3 witMat_hprim
      4 18 witMatCoinLaw (witMatCoinLaw.map (· + bfvShift)) witMatCoinLaw (fun _ => witMatCoinLaw)
      witMatCoinLaw witMatA witMatB exp).succProbability = 1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro exp mA mA' bfvShift
  have hne : (fun row => matToVec (witMatA' row * witMatB row) ∘
      (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm) ≠ exp := by
    intro h
    have h0 := congrFun (congrFun h 0) ⟨0, by decide⟩
    simp only [exp, witMatA', witMatA, witMatB, Function.comp_apply, matToVec,
      Matrix.cons_val_zero] at h0
    revert h0
    decide
  have hA' : ∀ row, matToVec (witMatA' row) ∘ (finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm = fun j =>
      matToVec (witMatA row) ((finCongr (rfl : 2 * 2 = 2 ^ 3 / 2)).symm j) -
        ((2 ^ 72 : ℕ) : ZMod 17) *
          batchEquiv (m := 3) (by decide) 3 witMat_hprim (castPoly (q := 17) (1 : Negacyclic ℤ 8))
            row j := by
    intro row
    funext j
    simp only [Function.comp_apply, witMatA', map_one, Pi.one_apply, mul_one, matToVec]
    have hq17 : ((2 ^ 72 : ℕ) : ZMod 17) = 1 := by decide
    rw [hq17, Matrix.transpose_sub, Matrix.vec_sub]
    rfl
  exact ⟨succProbability_bgvSlotMatMulDecodeErrorGame_shift_eq_one
      (m := 3) (q := 2 ^ 72) (r := 2) (b := 4) (ℓ := 18) (B_ksk := 6) (B_A := 6) (B_B := 6)
      (by decide) rfl 3 witMat_hprim (by decide) (PMF.uniformOfFintype _)
      witMatCoinLaw witMatCoinLaw (fun _ => witMatCoinLaw) witMatCoinLaw witMatA witMatA' witMatB
      1 Negacyclic.abs_one_coeffs_le hA' hne (by norm_num [slotMatMulBGVNoise])
      witMat_coin_tail_zero witMat_coin_tail_zero (fun _ => witMat_coin_tail_zero)
      witMat_coin_tail_zero,
    succProbability_bfvSlotMatMulDecodeErrorGame_shift_eq_one
      (m := 3) (q := 2 ^ 72) (r := 2) (b := 4) (ℓ := 18) (B_ksk := 6) (B_s := 6) (B_A := 6)
      (B_B := 6) (by decide) rfl 3 witMat_hprim (by decide)
      witMatCoinLaw witMatCoinLaw witMatCoinLaw (fun _ => witMatCoinLaw) witMatCoinLaw
      witMatA witMatA' witMatB hne (witMat_bfv_hdec (by decide))
      witMat_coin_tail_zero witMat_coin_tail_zero witMat_coin_tail_zero
      (fun _ => witMat_coin_tail_zero) witMat_coin_tail_zero⟩

private theorem witMat_rotEmpty (δ : SlotMatMulActiveRot (m := 1) (r := 1) rfl) : False :=
  δ.property.right (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ δ.val.isLt))

-- W2: Closed boundary witnesses at `m = 1, r = 1, t = 5, ζ = 2, q = 2 ^ 24, b = 4, ℓ = 6, B = 1`
-- (`SlotMatMulActiveRot` empty, empty rotation sum with constant-one tail function collapsing to
-- `≤ 0` for BGV and BFV).
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim1 : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let coin1 : PMF (Negacyclic ℤ (2 ^ 1)) :=
      (Probability.PMF.pi fun _ : Fin (2 ^ 1) => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun i => witMatCoin (ω i)
    let A1 : Fin 2 → Matrix (Fin 1) (Fin 1) (ZMod 5) := ![Matrix.of ![![2]], Matrix.of ![![3]]]
    let B1 : Fin 2 → Matrix (Fin 1) (Fin 1) (ZMod 5) := ![Matrix.of ![![4]], Matrix.of ![![1]]]
    let exp1 := fun row => matToVec (A1 row * B1 row) ∘
      (finCongr (rfl : 1 * 1 = 2 ^ 1 / 2)).symm
    Game.succProbability (bgvSlotMatMulDecodeErrorGame (m := 1) (q := 2 ^ 24) (r := 1) le_rfl rfl
      2 hprim1 4 6 (PMF.uniformOfFintype _) coin1 coin1
      (fun δ => (witMat_rotEmpty δ).elim) coin1 A1 B1 exp1) ≤ 0 ∧
    Game.succProbability (bfvSlotMatMulDecodeErrorGame (m := 1) (q := 2 ^ 24) (r := 1) le_rfl rfl
      2 hprim1 4 6 coin1 coin1 coin1
      (fun δ => (witMat_rotEmpty δ).elim) coin1 A1 B1 exp1) ≤ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim1 coin1 A1 B1 exp1
  have hc1 : coin1.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (1 : ℤ)} ≤ 0 := by
    rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    refine hbad fun i => ?_
    dsimp only [witMatCoin, Negacyclic.coeffs_ofCoeffs]
    cases ω i
    · decide
    · decide
  have hdec_f : 2 * (5 * slotMatMulBFVNoise 1 1 5 (2 ^ 24) 4 6 1 1 1 +
      (2 ^ 24 % 5) * (1 * (5 - 1))) < 2 ^ 24 := by
    have hmod : 2 ^ 24 % 5 = 1 := by norm_num
    have hfl : ⌊BFV.tensorNoiseBound (2 ^ 1) 5 (2 ^ 24) 1
        (min 1 2 * 2 ^ 1 * (5 / 2) *
            ((2 * 1 - 1) * 2 ^ 1 * (5 / 2) * 1 +
              (2 * 1 - 2) * 2 ^ 1 * (5 / 2) * (6 * 2 ^ 1 * (2 ^ 4 - 1) * 1)) +
          (if 1 ≤ 1 then 0 else 2) * 2 ^ 1 * (5 / 2) * (6 * 2 ^ 1 * (2 ^ 4 - 1) * 1) +
          1 * ((min 1 2 * 2 ^ 1 * (5 / 2) *
            ((2 * 1 - 1) * 2 ^ 1 * (5 / 2) * (5 - 1)) + 5 - 1) / 5))
        (2 ^ 1 * (5 / 2) *
            (1 * 2 ^ 1 * (5 / 2) * 1 +
              (1 - 1) * 2 ^ 1 * (5 / 2) * (6 * 2 ^ 1 * (2 ^ 4 - 1) * 1)) +
          (if 1 ≤ 1 then 0 else 1) * 2 ^ 1 * (5 / 2) * (6 * 2 ^ 1 * (2 ^ 4 - 1) * 1) +
          1 * ((2 ^ 1 * (5 / 2) * (1 * 2 ^ 1 * (5 / 2) * (5 - 1)) + 5 - 1) / 5))⌋₊ ≤
        10 ^ 5 := by
      apply Nat.floor_le_of_le
      norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
    dsimp only [slotMatMulBFVNoise, BFV.mulNoise]
    rw [hmod]
    omega
  refine ⟨?_, ?_⟩
  · have h := succProbability_bgvSlotMatMulDecodeErrorGame_le
      (m := 1) (q := 2 ^ 24) (r := 1) (b := 4) (ℓ := 6) (B_ksk := 1) (B_A := 1) (B_B := 1)
      le_rfl rfl 2 hprim1 (by decide) (PMF.uniformOfFintype _) coin1 coin1
      (fun δ => (witMat_rotEmpty δ).elim) coin1 A1 B1
      (by norm_num [slotMatMulBGVNoise]) 0 0 (fun _ => 1) 0 hc1 hc1
      (fun δ => (witMat_rotEmpty δ).elim) hc1
    simpa only [zero_add, add_zero, mul_zero,
      Finset.sum_eq_zero (fun (δ : SlotMatMulActiveRot (m := 1) (r := 1) rfl) _ =>
        (witMat_rotEmpty δ).elim)] using h
  · have h := succProbability_bfvSlotMatMulDecodeErrorGame_le
      (m := 1) (q := 2 ^ 24) (r := 1) (b := 4) (ℓ := 6) (B_ksk := 1) (B_s := 1) (B_A := 1)
      (B_B := 1) le_rfl rfl 2 hprim1 (by decide) coin1 coin1 coin1
      (fun δ => (witMat_rotEmpty δ).elim) coin1 A1 B1 hdec_f
      0 0 0 (fun _ => 1) 0 hc1 hc1 hc1
      (fun δ => (witMat_rotEmpty δ).elim) hc1
    simpa only [zero_add, add_zero, mul_zero,
      Finset.sum_eq_zero (fun (δ : SlotMatMulActiveRot (m := 1) (r := 1) rfl) _ =>
        (witMat_rotEmpty δ).elim)] using h

end Cslib.Crypto.RLWE.SlotBatching
