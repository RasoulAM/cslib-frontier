/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ConjugateInvariant
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Noise-Failure Games for Conjugate-Invariant CKKS

Probabilistic approximate decryption-error games and sub-Gaussian tail bounds built on
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ConjugateInvariant.lean` (background:
[KimSong2019], [CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Compact conjugate-invariant key-switching law (`ciKskLaw`,
   `toOuterMeasure_ciKskLaw_bind_le`)**: samples compact `2 ^ m`-coefficient uniform masks and
   `Fin (2 ^ m) → ℤ` error vectors lifted via `ciPack (2 ^ m)`, reusing `ciEncrypt` and
   `phase_ciEncrypt` from `CslibFrontier/Crypto/Computational/RLWE/CKKS/ConjugateInvariant.lean`
   and guaranteeing exact `IsConjInvariant` and vanishing middle coefficient on every supported
   key entry, error polynomial, and ciphertext (including for even moduli `q`).
2. **Multiplication, relinearization, and rescaling game (`ciMulRescaleFailureGame`)**: samples a
   compact secret, a conjugate-invariant relinearization key from `ciKskLaw`, fresh compact masks,
   and compact input errors around `ciEncode m Δ x₁` and `ciEncode m Δ x₂`, failing if any of the
   `2 ^ m` real slots of `ciDecrypt m Δ_out s` deviates from `x₁ j * x₂ j` by strictly more than
   `ε_target`. Proves general tail, sub-Gaussian, and exact `= 1` shifted-error failure theorems.
3. **Slot-rotation game (`ciRotateFailureGame`)**: samples a compact secret, a conjugate-invariant
   rotation key for `τ_{5 ^ r}`, a fresh compact mask, and a compact input error, failing if any
   real slot deviates from the cyclically rotated vector `x ((j + r) % 2 ^ m)` by strictly more
   than `ε_target`. Proves general tail, sub-Gaussian, and exact `= 1` shifted-error failure
   theorems.
4. **Standard-to-conjugate-invariant conversion game (`stdToCIFailureGame`)**: samples a compact
   secret, a full `Negacyclic (ZMod q) (2 ^ (m + 1))` uniform mask, and a full integer error around
   `encode (m := m + 1) _ Δ z`, applies `stdToCI`, and fails if any real slot deviates from
   `2 * (z j).re` by strictly more than `ε_target`. Proves general tail, sub-Gaussian, and exact
   `= 1` shifted-error failure theorems.

## Scope

* Concrete probabilistic failure games and union bounds over the exact `2 ^ m`-real-slot
  conjugate-invariant CKKS operations in
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/ConjugateInvariant.lean`, valid for all `m : ℕ`
  (including `m = 0`, which still carries `2 ^ 0 = 1` real slot) and arbitrary moduli `q`
  (including even `q`). No computational security reductions or asymptotic runtime claims are
  proved.
* Total-division convention: the sub-Gaussian theorems impose no positivity hypothesis on `σ_*`.
  At `σ_* = 0`, Lean's division by zero gives `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`,
  yielding the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* In `toOuterMeasure_ciKskLaw_bind_le`, the key error tail hypothesis is guarded on
  `ℓ ≠ 0 → q ≠ 1 →` (empty keys satisfy `IsKSK` vacuously at `ℓ = 0`, and `ZMod 1` collapses
  every key to `0` at `q = 1`), with RHS `((if q ≠ 1 then (ℓ : ℝ≥0) * δ else 0) + errRest : ℝ≥0)`.
* In `ciMulRescaleFailureGame`, `hnowrap` forces `q' ≥ 3` (hence `0 < q'` and `0 < Δ_out` from
  `0 < Δ` and `hstep`), while `q = 1` remains reachable; at `q = 1`, `ciMulRescale` returns
  `⟨0, 0⟩` and `ciDecrypt` returns `0` independently of `s`, `rlk`, `ct₁`, and `ct₂`. The secret,
  key, and input error-law hypotheses are therefore guarded on `q ≠ 1 →` in `_le`,
  `_le_of_subgaussian` (with RHS collapsing to `0` at `q = 1`), and `_eq_one` (which requires no
  `q ≠ 1` assumption; `q ≠ 1` with `q ≤ 2 ^ (ℓ * b)` forces `ℓ ≠ 0` and `b ≠ 0`).
  In `ciRotateFailureGame` and `stdToCIFailureGame`, `hnowrap` forces `q ≥ 2` and `q ≥ 5`
  respectively, so `q ≠ 1` holds automatically.
* The exact `= 1` failure theorems shift an input error law by a constant scalar
  `Pi.single 0 shift` (or `shift • 1` for `stdToCI`) so that every real slot moves by
  `shift / Δ` (or `2 * shift / Δ`).
* In `stdToCIFailureGame`, `stdToCI` projects onto `2 * (z j).re` and cancels imaginary parts, so
  `hM` bounds only `|(z j).re|` (or `|(z j).re + shift / Δ|` in `_eq_one`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ciKskLaw`: conjugate-invariant base-`2 ^ b` key-switching key law
  sampling compact uniform masks and compact errors lifted via `ciPack (2 ^ m)`.
* `Cslib.Crypto.RLWE.CKKS.ciMulRescaleFailureGame`: failure game for `ciMulRescale`.
* `Cslib.Crypto.RLWE.CKKS.ciRotateFailureGame`: failure game for `ciRotate`.
* `Cslib.Crypto.RLWE.CKKS.stdToCIFailureGame`: failure game for `stdToCI`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_ciKskLaw_bind_le`: tail union bound for `ciKskLaw`
  exposing `IsKSK` with `IsConjInvariant` and vanishing middle coefficient on key masks and errors.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ciMulRescaleFailureGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ciMulRescaleFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ciMulRescaleFailureGame_eq_one`: general, sub-Gaussian,
  and exact `= 1` failure bounds for `ciMulRescaleFailureGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ciRotateFailureGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ciRotateFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ciRotateFailureGame_eq_one`: general, sub-Gaussian, and
  exact `= 1` failure bounds for `ciRotateFailureGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_stdToCIFailureGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_stdToCIFailureGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_stdToCIFailureGame_eq_one`: general, sub-Gaussian, and
  exact `= 1` failure bounds for `stdToCIFailureGame`.

## References

Background references only.

* [D. Kim and Y. Song, *Approximate Homomorphic Encryption over the Conjugate-Invariant
  Ring*][KimSong2019], ICISC 2018, LNCS 11396, pp. 85–102.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics,
  vol. 47, Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Compact Helpers and Conjugate-Invariant Key-Switching Law -/

private theorem ciPack_single_zero {m : ℕ} (shift : ℤ) :
    (ciPack (2 ^ m) (Pi.single ⟨0, Nat.two_pow_pos m⟩ shift) : Negacyclic ℤ (2 ^ (m + 1))) =
      shift • (1 : Negacyclic ℤ (2 ^ (m + 1))) := by
  ext i
  have hlt := i.isLt
  have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hpos := Nat.two_pow_pos m
  have hi : i.val < 2 ^ m * 2 := by omega
  change (ciPack (2 ^ m) (Pi.single ⟨0, hpos⟩ shift)).coeffs ⟨i.val, hi⟩ =
    shift * if i.val = 0 then 1 else 0
  simp only [ciPack_coeffs]
  by_cases h0 : i.val = 0
  · have hltm : i.val < 2 ^ m := by omega
    rw [dite_eq_left hltm, show (⟨i.val, hltm⟩ : Fin (2 ^ m)) = ⟨0, hpos⟩ from Fin.ext h0,
      Pi.single_eq_same, ite_eq_left h0, mul_one]
  · rw [ite_eq_right h0, mul_zero]
    split_ifs with h1 _h2
    · rw [Pi.single_apply, ite_eq_right (fun h => h0 (congrArg Fin.val h))]
    · rfl
    · have hne : (⟨2 ^ m * 2 - i.val, by omega⟩ : Fin (2 ^ m)) ≠ ⟨0, hpos⟩ := fun h => by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      rw [Pi.single_apply, ite_eq_right hne, neg_zero]

private theorem ciPack_shift_decomp {m : ℕ} (shift : ℤ) (e : Fin (2 ^ m) → ℤ) :
    let j₀ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
    let lhs : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e
    let rhs : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) (e - Pi.single j₀ shift)
    lhs = rhs + shift • (1 : Negacyclic ℤ (2 ^ (m + 1))) := by
  intro j₀ lhs rhs
  let shVec : Fin (2 ^ m) → ℤ := Pi.single j₀ shift
  let shP : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) shVec
  have h1 : e = (e - shVec) + shVec := by simp
  have hadd : (ciPack (2 ^ m) ((e - shVec) + shVec) : Negacyclic ℤ (2 ^ (m + 1))) = rhs + shP :=
    ciPack_add (2 ^ m) (e - shVec) shVec
  rw [show lhs = (ciPack (2 ^ m) ((e - shVec) + shVec) : Negacyclic ℤ (2 ^ (m + 1))) from
    congrArg (fun f : Fin (2 ^ m) → ℤ => (ciPack (2 ^ m) f : Negacyclic ℤ (2 ^ (m + 1)))) h1,
    hadd, show shP = shift • (1 : Negacyclic ℤ (2 ^ (m + 1))) from ciPack_single_zero shift]

private theorem norm_embedInt_ciPack_le {m B : ℕ} (e : Fin (2 ^ m) → ℤ)
    (he : ∀ i, |e i| ≤ (B : ℤ)) (j : Fin (2 ^ (m + 1) / 2)) :
    ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciPack (2 ^ m) e) j‖ ≤
      ((2 ^ (m + 1) : ℕ) : ℝ) * (B : ℝ) :=
  norm_embedInt_le (pow_ne_zero (m + 1) two_ne_zero) (ciPack (2 ^ m) e)
    (fun i => by exact_mod_cast abs_ciPack_coeffs_le e B he i) j

private theorem ciEncode_shift_embed_le {m : ℕ} {Δ : ℝ} (hΔ : Δ ≠ 0) (x : Fin (2 ^ m) → ℝ)
    (shift : ℤ) (e : Negacyclic ℤ (2 ^ (m + 1))) {B : ℝ}
    (he : ∀ j : Fin (2 ^ (m + 1) / 2), ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) e j‖ ≤ B)
    (j : Fin (2 ^ (m + 1) / 2)) :
    let j0 : Fin (2 ^ m) := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt
      (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩
    ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) ((ciEncode m Δ x + shift • 1) + e) j -
      (Δ : ℂ) * ((x j0 + (shift : ℝ) / Δ : ℝ) : ℂ)‖ ≤
      ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 + B := by
  intro j0
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hsh := real_shift_slot_eq (m := m + 1) (Δ := Δ)
    (fun k => x ⟨k.val, Nat.lt_of_lt_of_eq k.isLt
      (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩) shift j
  have hrew : embedInt (pow_ne_zero (m + 1) two_ne_zero) ((ciEncode m Δ x + shift • 1) + e) j -
      (Δ : ℂ) * ((x j0 + (shift : ℝ) / Δ : ℝ) : ℂ) =
      embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x + e) j - (Δ : ℂ) * (x j0 : ℂ) := by
    rw [← hsh, mul_add, mul_inv_cancel_left₀ hΔC]
    simp only [map_add, Pi.add_apply]
    ring
  rw [hrew]
  exact norm_embedInt_ciEncode_add_le Δ x e he j

private theorem toOuterMeasure_ciCompactSubgaussian_le {m B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Fin (2 ^ m) → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ i).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω i => val (ω i)).toOuterMeasure
        {e | ¬ ∀ i : Fin (2 ^ m), |e i| ≤ (B : ℤ)} ≤
      (((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) : ℝ≥0) := by
  have h := Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
    (fun ω i => val (ω i)) {e | ¬ ∀ i : Fin (2 ^ m), |e i| ≤ (B : ℤ)} (fun _ hω => hω)
  simpa only [Fintype.card_fin, Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]
    using h

private theorem toOuterMeasure_ciCompact_guard_le {m q B : ℕ} {β : Type*}
    (errLaw : PMF (Fin (2 ^ m) → ℤ)) (ev : Set β) (cont : (Fin (2 ^ m) → ℤ) → PMF β)
    {δ errRest : ℝ≥0}
    (herr : q ≠ 1 → errLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B : ℤ)} ≤ δ)
    (hgood : ∀ e : Fin (2 ^ m) → ℤ, (q ≠ 1 → ∀ i, |e i| ≤ (B : ℤ)) →
      (cont e).toOuterMeasure ev ≤ errRest) :
    (errLaw.bind cont).toOuterMeasure ev ≤ ((if q ≠ 1 then δ else 0) + errRest : ℝ≥0) := by
  have h := ThresholdFHE.toOuterMeasure_guard_bind_le errLaw cont (q = 1)
    (fun e => ∀ i, |e i| ≤ (B : ℤ)) δ errRest ev herr (fun e he => hgood e he)
  by_cases hq1 : q = 1
  · simpa only [hq1, ↓reduceIte, ne_eq, not_true_eq_false, zero_add] using h
  · simpa only [hq1, ↓reduceIte, ne_eq, not_false_eq_true] using h

private theorem negacyclic_zmod_one_eq {d : ℕ} (a b : Negacyclic (ZMod 1) d) : a = b := by
  ext i
  exact Subsingleton.elim _ _

/-- Distribution of a conjugate-invariant base-`2 ^ b` key-switching key encrypting
`2 ^ (j * b) • s_in` under compact secret `s : Fin (2 ^ m) → ℤ`: each gadget row draws a fresh
compact uniform mask `a : Fin (2 ^ m) → ZMod q` and a compact error `e : Fin (2 ^ m) → ℤ`,
lifting both via `ciPack (2 ^ m)` so every mask and error satisfies `IsConjInvariant` with
vanishing middle coefficient. -/
@[expose] noncomputable def ciKskLaw {m q : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (errLaw : PMF (Fin (2 ^ m) → ℤ)) (s : Fin (2 ^ m) → ℤ)
    (s_in : Negacyclic (ZMod q) (2 ^ (m + 1))) : PMF (KeySwitchKey (2 ^ (m + 1)) q ℓ) :=
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  (Probability.PMF.pi fun j : Fin ℓ => do
    let a ← PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)
    let e ← errLaw
    let aP : Negacyclic (ZMod q) (2 ^ (m + 1)) := ciPack (2 ^ m) a
    return (aP, aP * sQ + (2 ^ (j.val * b) : ZMod q) • s_in +
      castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) e))).map fun f =>
    ⟨fun j => ⟨(f j).1, (f j).2⟩⟩

private theorem toOuterMeasure_ciKskLaw_bad_le {m q ℓ b B : ℕ} [NeZero q]
    (errLaw : PMF (Fin (2 ^ m) → ℤ)) (s : Fin (2 ^ m) → ℤ)
    (s_in : Negacyclic (ZMod q) (2 ^ (m + 1))) {δ : ℝ≥0}
    (herr : errLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B : ℤ)} ≤ δ) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    let mid : Fin (2 ^ (m + 1)) := ⟨2 ^ m, by
      rw [pow_succ']
      have := Nat.two_pow_pos m
      omega⟩
    (ciKskLaw ℓ b errLaw s s_in).toOuterMeasure
      {ksk | ¬ ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)),
        IsKSK b (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) s_in ksk e ∧
        (∀ j, IsConjInvariant hd (ksk.entries j).mask ∧ (ksk.entries j).mask.coeffs mid = 0) ∧
        (∀ j, IsConjInvariant hd (e j)) ∧
        ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ≤ (((ℓ : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
  intro hd mid
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  let bad (j : Fin ℓ) : Set (Negacyclic (ZMod q) (2 ^ (m + 1)) ×
      Negacyclic (ZMod q) (2 ^ (m + 1))) :=
    {p | ¬ ∃ e : Negacyclic ℤ (2 ^ (m + 1)),
      (⟨p.1, p.2⟩ : Ciphertext (2 ^ (m + 1)) q).phase sQ =
        (2 ^ (j.val * b) : ZMod q) • s_in + castPoly e ∧
      IsConjInvariant hd p.1 ∧ p.1.coeffs mid = 0 ∧
      IsConjInvariant hd e ∧ ∀ i, |e.coeffs i| ≤ (B : ℤ)}
  rw [ciKskLaw, PMF.toOuterMeasure_map_apply]
  have hsub : (fun f : Fin ℓ → Negacyclic (ZMod q) (2 ^ (m + 1)) ×
        Negacyclic (ZMod q) (2 ^ (m + 1)) =>
      (⟨fun j => ⟨(f j).1, (f j).2⟩⟩ : KeySwitchKey (2 ^ (m + 1)) q ℓ)) ⁻¹'
      {ksk | ¬ ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)),
        IsKSK b sQ s_in ksk e ∧
        (∀ j, IsConjInvariant hd (ksk.entries j).mask ∧ (ksk.entries j).mask.coeffs mid = 0) ∧
        (∀ j, IsConjInvariant hd (e j)) ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ⊆
      {f | ∃ j, f j ∈ bad j} := fun f hf => by
    by_contra hnone
    have hall : ∀ j, f j ∉ bad j := fun j hj => hnone ⟨j, hj⟩
    choose e hph hci hmid he_ci hbd using fun j => not_not.mp (hall j)
    exact hf ⟨e, hph, fun j => ⟨hci j, hmid j⟩, he_ci, hbd⟩
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ bad).trans ?_)
  have hcoord (j : Fin ℓ) :
      ((PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).bind fun a =>
        errLaw.bind fun e =>
          let aP : Negacyclic (ZMod q) (2 ^ (m + 1)) := ciPack (2 ^ m) a
          PMF.pure (aP, aP * sQ + (2 ^ (j.val * b) : ZMod q) • s_in +
            castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) e))).toOuterMeasure (bad j) ≤ δ :=
    PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le errLaw _ (fun e => ∀ i, |e i| ≤ (B : ℤ)) (bad j)
        (err := 0) herr fun e he => by
          let aP : Negacyclic (ZMod q) (2 ^ (m + 1)) := ciPack (2 ^ m) a
          let eP : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e
          have hmem : (aP, aP * sQ + (2 ^ (j.val * b) : ZMod q) • s_in +
              castPoly (d := 2 ^ (m + 1)) eP) ∉ bad j :=
            not_not.mpr ⟨eP, by
              change aP * sQ + (2 ^ (j.val * b) : ZMod q) • s_in +
                castPoly (d := 2 ^ (m + 1)) eP - aP * sQ = _
              rw [add_assoc, add_sub_cancel_left],
              isConjInvariant_ciPack (Nat.two_pow_pos m).ne' a,
              ciPack_coeffs_mid (Nat.two_pow_pos m).ne' a,
              isConjInvariant_ciPack (Nat.two_pow_pos m).ne' e,
              abs_ciPack_coeffs_le e B he⟩
          have hpure : (PMF.pure (aP, aP * sQ + (2 ^ (j.val * b) : ZMod q) • s_in +
              castPoly (d := 2 ^ (m + 1)) eP)).toOuterMeasure (bad j) = 0 := by
            rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hmem]
          exact hpure.le).trans_eq (by simp)
  calc ∑ j : Fin ℓ, _ ≤ ∑ _j : Fin ℓ, (δ : ℝ≥0∞) := Finset.sum_le_sum fun j _ => hcoord j
    _ = (((ℓ : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.coe_mul, ENNReal.coe_natCast]

/-- Outer-measure tail union bound for a continuation sampling a conjugate-invariant key-switching
key from `ciKskLaw`: exposes `IsKSK` together with `IsConjInvariant` and vanishing middle
coefficient on every key mask and integer error vector, guarding `herr` on `ℓ ≠ 0 → q ≠ 1 →`
(empty keys satisfy `IsKSK` vacuously at `ℓ = 0`, and `ZMod 1` collapses every key to `0` at
`q = 1`). -/
theorem toOuterMeasure_ciKskLaw_bind_le {β : Type*} {m q ℓ b B : ℕ} [NeZero q]
    (errLaw : PMF (Fin (2 ^ m) → ℤ)) (s : Fin (2 ^ m) → ℤ)
    (s_in : Negacyclic (ZMod q) (2 ^ (m + 1))) {δ : ℝ≥0}
    (herr : ℓ ≠ 0 → q ≠ 1 → errLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B : ℤ)} ≤ δ)
    (ev : Set β) (cont : KeySwitchKey (2 ^ (m + 1)) q ℓ → PMF β) {errRest : ℝ≥0}
    (hgood : ∀ ksk,
      (∃ e : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)),
        IsKSK b (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) s_in ksk e ∧
        (∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (ksk.entries j).mask ∧
          (ksk.entries j).mask.coeffs
            ⟨2 ^ m, by
              rw [pow_succ']
              have := Nat.two_pow_pos m
              omega⟩ = 0) ∧
        (∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e j)) ∧
        ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)) →
      (cont ksk).toOuterMeasure ev ≤ errRest) :
    ((ciKskLaw ℓ b errLaw s s_in).bind cont).toOuterMeasure ev ≤
      ((if q ≠ 1 then (ℓ : ℝ≥0) * δ else 0) + errRest : ℝ≥0) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    exact (PMF.toOuterMeasure_bind_le _ _ ev fun ksk =>
      hgood ksk ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0⟩).trans_eq (by simp)
  · by_cases hq1 : q = 1
    · subst hq1
      exact (PMF.toOuterMeasure_bind_le _ _ ev fun ksk =>
        hgood ksk ⟨fun _ => 0, fun _ => negacyclic_zmod_one_eq _ _,
          fun _ => ⟨negacyclic_zmod_one_eq _ _, Subsingleton.elim _ _⟩,
          fun _ => isConjInvariant_zero _, fun _ _ => by simp⟩).trans_eq (by simp)
    · rw [ite_eq_left hq1, ENNReal.coe_add]
      exact (PMF.toOuterMeasure_bind_le_add _ _ _ ev (errRest : ℝ≥0∞) fun ksk _ hk =>
        hgood ksk (not_not.mp hk)).trans
        (add_le_add (toOuterMeasure_ciKskLaw_bad_le errLaw s s_in (herr hℓ hq1)) le_rfl)

/-! ### 2. Conjugate-Invariant Multiplication and Rescaling Failure Game -/

/-- Probabilistic failure game for compact conjugate-invariant CKKS multiplication, relinearization,
and rescaling (`ciMulRescale`): samples a compact secret `s`, a conjugate-invariant
relinearization key `rlk` from `ciKskLaw`, fresh compact uniform masks `(a₁, a₂)`, and compact
errors `(e₁, e₂)` around `ciEncode m Δ x₁` and `ciEncode m Δ x₂`, returning `true` iff some real
slot of `ciDecrypt m Δ_out s` deviates from `x₁ j * x₂ j` by strictly more than `ε_target`. -/
@[expose] noncomputable def ciMulRescaleFailureGame {m : ℕ} (q q' b ℓ : ℕ) [NeZero q]
    (Δ Δ_out ε_target : ℝ)
    (secretLaw rlkErrLaw errLaw₁ errLaw₂ : PMF (Fin (2 ^ m) → ℤ))
    (x₁ x₂ : Fin (2 ^ m) → ℝ) : Game := do
  let s ← secretLaw
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  let rlk ← ciKskLaw ℓ b rlkErrLaw s (sQ ^ 2)
  let a₁ ← PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)
  let e₁ ← errLaw₁
  let a₂ ← PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)
  let e₂ ← errLaw₂
  let ct₁ := ciEncrypt s a₁ (ciEncode m Δ x₁) (ciPack (2 ^ m) e₁)
  let ct₂ := ciEncrypt s a₂ (ciEncode m Δ x₂) (ciPack (2 ^ m) e₂)
  let out := ciMulRescale q q' b ℓ rlk ct₁ ct₂
  return @decide (∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ_out s out j - x₁ j * x₂ j|)
    (Classical.propDecidable _)

private theorem ciMulRescale_dec_le {m q q' b ℓ B_s B_ksk B_e₁ B_e₂ : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ Δ_out M₁ M₂ : ℝ} (hΔ : 0 < Δ)
    (hstep : Δ_out = ((q' : ℝ) / (q : ℝ)) * Δ ^ 2)
    (s : Fin (2 ^ m) → ℤ) (hs : ∀ i, |s i| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hrlk : IsKSK b (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s))
      ((castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) ^ 2) rlk e_rlk)
    (hrlk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (rlk.entries j).mask ∧
      (rlk.entries j).mask.coeffs
        ⟨2 ^ m, by
          rw [pow_succ']
          have := Nat.two_pow_pos m
          omega⟩ = 0)
    (he_rlk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_rlk j))
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ))
    (ct₁ ct₂ : CICiphertext m q) (v₁ v₂ : Negacyclic ℤ (2 ^ (m + 1)))
    (x₁_eff x₂ : Fin (2 ^ m) → ℝ)
    (hph₁ : (ciToRLWE ct₁).phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) v₁)
    (hph₂ : (ciToRLWE ct₂).phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) v₂)
    (hv₁_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) v₁)
    (hv₂_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) v₂)
    (hM₁ : ∀ j, |x₁_eff j| ≤ M₁) (hM₂ : ∀ j, |x₂ j| ≤ M₂)
    (hE₁ : ∀ j : Fin (2 ^ (m + 1) / 2),
      ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) v₁ j -
        (Δ : ℂ) * (x₁_eff ⟨j.val, Nat.lt_of_lt_of_eq j.isLt
          (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℂ)‖ ≤
      ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 + ((2 ^ (m + 1) : ℕ) : ℝ) * (B_e₁ : ℝ))
    (hE₂ : ∀ j : Fin (2 ^ (m + 1) / 2),
      ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) v₂ j -
        (Δ : ℂ) * (x₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt
          (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℂ)‖ ≤
      ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 + ((2 ^ (m + 1) : ℕ) : ℝ) * (B_e₂ : ℝ))
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      Δ_out * (M₁ * M₂) + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) < (q' : ℝ) / 2) (j : Fin (2 ^ m)) :
    let dR : ℝ := (2 ^ (m + 1) : ℕ)
    let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
    let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
    let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
    |ciDecrypt m Δ_out s (ciMulRescale q q' b ℓ rlk ct₁ ct₂) j - x₁_eff j * x₂ j| ≤
      (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) / Δ_out := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let dR : ℝ := (2 ^ (m + 1) : ℕ)
  let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
  let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
  let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
  let E_mul : ℝ := ((q' : ℝ) / (q : ℝ)) *
    (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
      dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
    (dR / 2) * (1 + dR * (B_s : ℝ))
  let j0 : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ j0)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ j0)
  have hq'_pos : (0 : ℝ) < q' := by
    have hdR_pos : 0 < dR := by positivity
    have hE_pos : 0 < E_mul := by positivity
    have hΔo_nn : 0 ≤ Δ_out := by
      rw [hstep]
      positivity
    have hnw' : Δ_out * (M₁ * M₂) + E_mul < (q' : ℝ) / 2 := hnowrap
    linarith [hnw', mul_nonneg hΔo_nn (mul_nonneg hM₁_nn hM₂_nn)]
  have hΔo_pos : 0 < Δ_out := by
    rw [hstep]
    have : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    positivity
  obtain ⟨v', _, hv'_ph, hv'_bd⟩ := ciMulRescale_phase_and_error_le b ℓ B_ksk B_s hq hΔ.le hstep
    s hs rlk e_rlk hrlk hrlk_ci he_rlk he_rlk_ci ct₁ ct₂ v₁ v₂
    (fun k => (x₁_eff ⟨k.val, Nat.lt_of_lt_of_eq k.isLt
      (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℂ))
    (fun k => (x₂ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt
      (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℂ))
    hph₁ hph₂ hv₁_ci hv₂_ci
    (fun k => by simpa [Complex.norm_real, Real.norm_eq_abs] using hM₁ _)
    (fun k => by simpa [Complex.norm_real, Real.norm_eq_abs] using hM₂ _) hE₁ hE₂
  have hE (k : Fin (2 ^ (m + 1) / 2)) :
      ‖embedInt hd v' k - (Δ_out : ℂ) *
        ((x₁_eff ⟨k.val, Nat.lt_of_lt_of_eq k.isLt
          (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ *
          x₂ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt
            (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℝ) : ℂ)‖ ≤
        E_mul := by simpa only [Complex.ofReal_mul] using hv'_bd k
  have hnw : ∀ i : Fin (2 ^ (m + 1)), |(v'.coeffs i : ℝ)| < (q' : ℝ) / 2 := fun i =>
    (abs_coeffs_int_le_of_approx (m := m + 1) (Nat.succ_pos m) hΔo_pos.le v'
      (fun k => ((x₁_eff ⟨k.val, Nat.lt_of_lt_of_eq k.isLt
        (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ *
        x₂ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt
          (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℝ) : ℂ))
      (fun k => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM₁ _) (hM₂ _) (abs_nonneg _) hM₁_nn) hE i).trans_lt hnowrap
  exact ciDecrypt_error_le hΔo_pos s (ciMulRescale q q' b ℓ rlk ct₁ ct₂) v'
    (fun k => x₁_eff k * x₂ k) hv'_ph hnw j
    (hE ⟨j.val, by
      rw [pow_succ', Nat.mul_div_right _ (by decide)]
      exact j.isLt⟩)

private theorem ciMulRescale_q1_eq_zero {m q' b ℓ : ℕ} (rlk : KeySwitchKey (2 ^ (m + 1)) 1 ℓ)
    (ct₁ ct₂ : CICiphertext m 1) :
    ciMulRescale 1 q' b ℓ rlk ct₁ ct₂ = ⟨0, 0⟩ := by
  have hms (x : ZMod 1) : ZMod.modulusSwitch q' x = 0 := by
    rw [Subsingleton.elim x 0]
    simp [ZMod.modulusSwitch]
  refine CICiphertext.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (Vector.getElem_ofFn i.isLt).trans (hms _)
  · exact (Vector.getElem_ofFn i.isLt).trans (hms _)

private theorem q'_and_Δout_pos {m q q' b ℓ B_s B_ksk B_e₁ B_e₂ : ℕ} [NeZero q]
    {Δ Δ_out M₁ M₂ : ℝ} (hΔ : 0 < Δ) (hstep : Δ_out = ((q' : ℝ) / (q : ℝ)) * Δ ^ 2)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      Δ_out * (M₁ * M₂) + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) < (q' : ℝ) / 2) :
    0 < q' ∧ 0 < Δ_out := by
  let dR : ℝ := (2 ^ (m + 1) : ℕ)
  let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
  let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
  let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
  let E_mul : ℝ := ((q' : ℝ) / (q : ℝ)) *
    (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
      dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
    (dR / 2) * (1 + dR * (B_s : ℝ))
  have hdR_pos : 0 < dR := by positivity
  have hE_pos : 0 < E_mul := by positivity
  have hΔo_nn : 0 ≤ Δ_out := by
    rw [hstep]
    positivity
  have hq'_pos_r : (0 : ℝ) < q' := by
    have hnw' : Δ_out * (M₁ * M₂) + E_mul < (q' : ℝ) / 2 := hnowrap
    linarith [hnw', mul_nonneg hΔo_nn (mul_nonneg hM₁ hM₂)]
  refine ⟨Nat.cast_pos.mp hq'_pos_r, ?_⟩
  rw [hstep]
  have : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  positivity

private theorem ciDecrypt_zero_ct {m q : ℕ} (hq : 0 < q) {Δ : ℝ} (hΔ : 0 < Δ)
    (s : Fin (2 ^ m) → ℤ) (j : Fin (2 ^ m)) :
    ciDecrypt m Δ s (⟨0, 0⟩ : CICiphertext m q) j = 0 := by
  have h0 : (ciPack (2 ^ m) (0 : Fin (2 ^ m) → ZMod q) :
      Negacyclic (ZMod q) (2 ^ (m + 1))) = 0 := by
    ext i
    simp [ciPack_coeffs]
  have hph : (ciToRLWE (⟨0, 0⟩ : CICiphertext m q)).phase
      (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) = castPoly (q := q) 0 := by
    rw [map_zero]
    have hsub : (ciToRLWE (⟨0, 0⟩ : CICiphertext m q)).phase
        (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) =
        (0 : Negacyclic (ZMod q) (2 ^ (m + 1))) -
          (0 : Negacyclic (ZMod q) (2 ^ (m + 1))) *
            castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s) :=
      congrArg₂ (· - ·) h0 (congrArg (· * _) h0)
    exact hsub.trans (by simp)
  have hnw : ∀ i : Fin (2 ^ (m + 1)), |((0 : Negacyclic ℤ (2 ^ (m + 1))).coeffs i : ℝ)| <
      (q : ℝ) / 2 := fun i => by
    have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    simp [hqr]
  have hle := ciDecrypt_error_le (B := 0) hΔ s (⟨0, 0⟩ : CICiphertext m q) 0 (fun _ => 0) hph hnw
    j (by simp)
  exact abs_eq_zero.mp (le_antisymm (by simpa using hle) (abs_nonneg _))

private theorem ciDecrypt_q1_eq_zero_secret {m q' b ℓ : ℕ} (hq' : 0 < q') {Δ : ℝ} (hΔ : 0 < Δ)
    (s : Fin (2 ^ m) → ℤ) (rlk : KeySwitchKey (2 ^ (m + 1)) 1 ℓ)
    (ct₁ ct₂ : CICiphertext m 1) (j : Fin (2 ^ m)) :
    ciDecrypt m Δ s (ciMulRescale 1 q' b ℓ rlk ct₁ ct₂) j =
      ciDecrypt m Δ 0 (ciMulRescale 1 q' b ℓ rlk ct₁ ct₂) j := by
  rw [ciMulRescale_q1_eq_zero, ciDecrypt_zero_ct hq' hΔ s j, ciDecrypt_zero_ct hq' hΔ 0 j]

private theorem ciMulRescale_good_cont_le {m q q' b ℓ B_s B_ksk B_e₁ B_e₂ : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ Δ_out ε_target M₁ M₂ : ℝ} (hΔ : 0 < Δ)
    (hstep : Δ_out = ((q' : ℝ) / (q : ℝ)) * Δ ^ 2)
    (x₁ x₂ : Fin (2 ^ m) → ℝ) (hM₁ : ∀ j, |x₁ j| ≤ M₁) (hM₂ : ∀ j, |x₂ j| ≤ M₂)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      Δ_out * (M₁ * M₂) + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) < (q' : ℝ) / 2)
    (hε :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) / Δ_out ≤ ε_target)
    (s : Fin (2 ^ m) → ℤ) (hs_ok : ∀ i, |s i| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hk_ok : IsKSK b (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s))
      ((castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) ^ 2) rlk e_rlk)
    (hk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (rlk.entries j).mask ∧
      (rlk.entries j).mask.coeffs
        ⟨2 ^ m, by
          rw [pow_succ']
          have := Nat.two_pow_pos m
          omega⟩ = 0)
    (he_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_rlk j))
    (he_bd : ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ))
    (a₁ a₂ : Fin (2 ^ m) → ZMod q) (e₁ e₂ : Fin (2 ^ m) → ℤ)
    (he₁ : q ≠ 1 → ∀ i, |e₁ i| ≤ (B_e₁ : ℤ))
    (he₂ : q ≠ 1 → ∀ i, |e₂ i| ≤ (B_e₂ : ℤ)) :
    ¬ ∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ_out s
      (ciMulRescale q q' b ℓ rlk (ciEncrypt s a₁ (ciEncode m Δ x₁) (ciPack (2 ^ m) e₁))
        (ciEncrypt s a₂ (ciEncode m Δ x₂) (ciPack (2 ^ m) e₂))) j - x₁ j * x₂ j| := by
  have hdec (e₁' e₂' : Fin (2 ^ m) → ℤ) (hb₁ : ∀ i, |e₁' i| ≤ (B_e₁ : ℤ))
      (hb₂ : ∀ i, |e₂' i| ≤ (B_e₂ : ℤ)) (j : Fin (2 ^ m)) :=
    let e₁P : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e₁'
    let e₂P : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e₂'
    (ciMulRescale_dec_le hq hΔ hstep s hs_ok rlk e_rlk hk_ok hk_ci he_ci he_bd
      (ciEncrypt s a₁ (ciEncode m Δ x₁) e₁P) (ciEncrypt s a₂ (ciEncode m Δ x₂) e₂P)
      (ciEncode m Δ x₁ + e₁P) (ciEncode m Δ x₂ + e₂P) x₁ x₂
      (phase_ciEncrypt s a₁ _ _ (isConjInvariant_ciEncode m Δ x₁)
        (isConjInvariant_ciPack (R := ℤ) (Nat.two_pow_pos m).ne' e₁'))
      (phase_ciEncrypt s a₂ _ _ (isConjInvariant_ciEncode m Δ x₂)
        (isConjInvariant_ciPack (R := ℤ) (Nat.two_pow_pos m).ne' e₂'))
      (isConjInvariant_add (isConjInvariant_ciEncode m Δ x₁)
        (isConjInvariant_ciPack (R := ℤ) (Nat.two_pow_pos m).ne' e₁'))
      (isConjInvariant_add (isConjInvariant_ciEncode m Δ x₂)
        (isConjInvariant_ciPack (R := ℤ) (Nat.two_pow_pos m).ne' e₂'))
      hM₁ hM₂
      (norm_embedInt_ciEncode_add_le Δ x₁ _ (norm_embedInt_ciPack_le e₁' hb₁))
      (norm_embedInt_ciEncode_add_le Δ x₂ _ (norm_embedInt_ciPack_le e₂' hb₂))
      hnowrap j).trans hε
  rintro ⟨j, hj⟩
  by_cases hq1 : q = 1
  · subst hq1
    have heq (x : Fin (2 ^ m) → ℝ) (a : Fin (2 ^ m) → ZMod 1) (e : Fin (2 ^ m) → ℤ) :
        ciEncrypt s a (ciEncode m Δ x) (ciPack (2 ^ m) e) =
          ciEncrypt s a (ciEncode m Δ x) (ciPack (2 ^ m) 0) :=
      CICiphertext.ext (funext fun _ => Subsingleton.elim _ _)
        (funext fun _ => Subsingleton.elim _ _)
    rw [heq x₁ a₁ e₁, heq x₂ a₂ e₂] at hj
    exact (hdec 0 0 (fun _ => by simp) (fun _ => by simp) j).not_gt hj
  · exact (hdec e₁ e₂ (he₁ hq1) (he₂ hq1) j).not_gt hj

/-- General tail-bound theorem for `ciMulRescaleFailureGame`: guards `hs`, `hrlk`, `h₁`, and `h₂`
on `q ≠ 1 →` (at `q = 1`, `ciMulRescale` collapses to `⟨0, 0⟩` and `ciDecrypt` to `0`
independently of `s`, `rlk`, `ct₁`, and `ct₂`, so the RHS collapses to `0`), deriving `0 < q'` and
`0 < Δ_out` from `hΔ`, `hstep`, and `hnowrap`. -/
theorem succProbability_ciMulRescaleFailureGame_le {m q q' b ℓ B_s B_ksk B_e₁ B_e₂ : ℕ}
    [NeZero q] (hq : q ≤ 2 ^ (ℓ * b)) {Δ Δ_out ε_target M₁ M₂ : ℝ} (hΔ : 0 < Δ)
    (hstep : Δ_out = ((q' : ℝ) / (q : ℝ)) * Δ ^ 2)
    (secretLaw rlkErrLaw errLaw₁ errLaw₂ : PMF (Fin (2 ^ m) → ℤ))
    (x₁ x₂ : Fin (2 ^ m) → ℝ) (hM₁ : ∀ j, |x₁ j| ≤ M₁) (hM₂ : ∀ j, |x₂ j| ≤ M₂)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      Δ_out * (M₁ * M₂) + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) < (q' : ℝ) / 2)
    (hε :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) / Δ_out ≤ ε_target)
    {δ_s δ_rlk δ₁ δ₂ : ℝ≥0}
    (hs : q ≠ 1 → secretLaw.toOuterMeasure {s | ¬ ∀ i, |s i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hrlk : q ≠ 1 → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (h₁ : q ≠ 1 → errLaw₁.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_e₁ : ℤ)} ≤ δ₁)
    (h₂ : q ≠ 1 → errLaw₂.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_e₂ : ℤ)} ≤ δ₂) :
    (ciMulRescaleFailureGame q q' b ℓ Δ Δ_out ε_target secretLaw rlkErrLaw errLaw₁ errLaw₂
      x₁ x₂).succProbability ≤
      if q ≠ 1 then δ_s + (ℓ : ℝ≥0) * δ_rlk + δ₁ + δ₂ else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  dsimp only [ciMulRescaleFailureGame]
  by_cases hq1 : q = 1
  · subst hq1
    rw [ite_eq_right (not_not.mpr rfl)]
    let j0 : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
    obtain ⟨hq'_pos, hΔo_pos⟩ := q'_and_Δout_pos hΔ hstep ((abs_nonneg _).trans (hM₁ j0))
      ((abs_nonneg _).trans (hM₂ j0)) hnowrap
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e₂ => ?_
    have hno : ¬ ∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ_out s
        (ciMulRescale 1 q' b ℓ rlk (ciEncrypt s a₁ (ciEncode m Δ x₁) (ciPack (2 ^ m) e₁))
          (ciEncrypt s a₂ (ciEncode m Δ x₂) (ciPack (2 ^ m) e₂))) j - x₁ j * x₂ j| := by
      rintro ⟨j, hj⟩
      rw [ciDecrypt_q1_eq_zero_secret hq'_pos hΔo_pos, ciMulRescale_q1_eq_zero] at hj
      have h0 := ciMulRescale_good_cont_le hq hΔ hstep x₁ x₂ hM₁ hM₂ hnowrap hε 0
        (fun _ => by simp) rlk (fun _ => 0) (fun _ => negacyclic_zmod_one_eq _ _)
        (fun _ => ⟨negacyclic_zmod_one_eq _ _, Subsingleton.elim _ _⟩)
        (fun _ => isConjInvariant_zero _) (fun _ _ => by simp) a₁ a₂ 0 0
        (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      exact h0 ⟨j, by rwa [ciMulRescale_q1_eq_zero]⟩
    simp [hno]
  · rw [ite_eq_left hq1]
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le secretLaw _ (fun s => ∀ i, |s i| ≤ (B_s : ℤ))
      {true} (hs hq1) (err := (ℓ : ℝ≥0) * δ_rlk + (δ₁ + δ₂)) fun s hs_ok =>
      (toOuterMeasure_ciKskLaw_bind_le rlkErrLaw s _ (fun _ _ => hrlk hq1) {true} _
        (errRest := δ₁ + δ₂)
        (fun rlk ⟨e_rlk, hk_ok, hk_ci, he_ci, he_bd⟩ =>
          PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
          (toOuterMeasure_ciCompact_guard_le errLaw₁ {true} _ h₁ (errRest := δ₂)
            fun e₁ he₁ => PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
              (toOuterMeasure_ciCompact_guard_le errLaw₂ {true} _ h₂ (errRest := 0)
                fun e₂ he₂ => by
                  have hno := ciMulRescale_good_cont_le hq hΔ hstep x₁ x₂ hM₁ hM₂ hnowrap hε
                    s hs_ok rlk e_rlk hk_ok hk_ci he_ci he_bd a₁ a₂ e₁ e₂ he₁ he₂
                  simp [hno]).trans_eq (by simp [hq1])).trans_eq
            (by simp [hq1]))).trans_eq (by simp [hq1])).trans_eq
      (by simp [add_assoc])

/-- Sub-Gaussian specialization of `succProbability_ciMulRescaleFailureGame_le` for compact
independent `Fin (2 ^ m)` coordinate laws. -/
theorem succProbability_ciMulRescaleFailureGame_le_of_subgaussian
    {m q q' b ℓ B_s B_ksk B_e₁ B_e₂ : ℕ} [NeZero q]
    {Ω_s Ω_rlk Ω₁ Ω₂ : Type*} [Finite Ω_s] [Finite Ω_rlk] [Finite Ω₁] [Finite Ω₂]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ Δ_out ε_target M₁ M₂ : ℝ} (hΔ : 0 < Δ)
    (hstep : Δ_out = ((q' : ℝ) / (q : ℝ)) * Δ ^ 2)
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ)
    (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ)
    (μ₁ : Fin (2 ^ m) → PMF Ω₁) (val₁ : Ω₁ → ℤ)
    (μ₂ : Fin (2 ^ m) → PMF Ω₂) (val₂ : Ω₂ → ℤ)
    (σ_s σ_rlk σ₁ σ₂ : ℝ≥0)
    (hsub_s : q ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_rlk : q ≠ 1 → ∀ i,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (hsub₁ : q ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ i).toMeasure)
    (hsub₂ : q ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ i).toMeasure)
    (x₁ x₂ : Fin (2 ^ m) → ℝ) (hM₁ : ∀ j, |x₁ j| ≤ M₁) (hM₂ : ∀ j, |x₂ j| ≤ M₂)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      Δ_out * (M₁ * M₂) + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) < (q' : ℝ) / 2)
    (hε :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) / Δ_out ≤ ε_target) :
    ((ciMulRescaleFailureGame q q' b ℓ Δ Δ_out ε_target
      ((Probability.PMF.pi μ_s).map fun ω i => val_s (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω i => val_rlk (ω i))
      ((Probability.PMF.pi μ₁).map fun ω i => val₁ (ω i))
      ((Probability.PMF.pi μ₂).map fun ω i => val₂ (ω i))
      x₁ x₂).succProbability) ≤
      if q ≠ 1 then
        ((2 ^ m : ℕ) : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (ℓ : ℝ≥0) * (((2 ^ m : ℕ) : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        ((2 ^ m : ℕ) : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-((B_e₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2))) +
        ((2 ^ m : ℕ) : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-((B_e₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))
      else 0 := by
  have hs (hq1 : q ≠ 1) :=
    toOuterMeasure_ciCompactSubgaussian_le (B := B_s) μ_s val_s σ_s (hsub_s hq1)
  have hrlk (hq1 : q ≠ 1) :=
    toOuterMeasure_ciCompactSubgaussian_le (B := B_ksk) μ_rlk val_rlk σ_rlk (hsub_rlk hq1)
  have h₁ (hq1 : q ≠ 1) :=
    toOuterMeasure_ciCompactSubgaussian_le (B := B_e₁) μ₁ val₁ σ₁ (hsub₁ hq1)
  have h₂ (hq1 : q ≠ 1) :=
    toOuterMeasure_ciCompactSubgaussian_le (B := B_e₂) μ₂ val₂ σ₂ (hsub₂ hq1)
  exact succProbability_ciMulRescaleFailureGame_le hq hΔ hstep _ _ _ _ x₁ x₂ hM₁ hM₂ hnowrap hε
    hs hrlk h₁ h₂

private theorem ciMulRescale_shift_fail {m q q' b ℓ B_s B_ksk B_e₁ B_e₂ : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ Δ_out ε_target M₁ M₂ : ℝ} (hΔ : 0 < Δ)
    (hstep : Δ_out = ((q' : ℝ) / (q : ℝ)) * Δ ^ 2)
    (shift : ℤ) (x₁ x₂ : Fin (2 ^ m) → ℝ) (j₀ : Fin (2 ^ m))
    (hM₁ : ∀ j, |x₁ j + (shift : ℝ) / Δ| ≤ M₁) (hM₂ : ∀ j, |x₂ j| ≤ M₂)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      Δ_out * (M₁ * M₂) + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) < (q' : ℝ) / 2)
    (hdev :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      ε_target + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) / Δ_out <
      |(x₁ j₀ + (shift : ℝ) / Δ) * x₂ j₀ - x₁ j₀ * x₂ j₀|)
    (s : Fin (2 ^ m) → ℤ) (hs_ok : ∀ i, |s i| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hk_ok : IsKSK b (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s))
      ((castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) ^ 2) rlk e_rlk)
    (hk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (rlk.entries j).mask ∧
      (rlk.entries j).mask.coeffs
        ⟨2 ^ m, by
          have _h2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
          have := Nat.two_pow_pos m
          omega⟩ = 0)
    (he_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_rlk j))
    (he_bd : ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ))
    (a₁ a₂ : Fin (2 ^ m) → ZMod q) (e₁ e₂ : Fin (2 ^ m) → ℤ)
    (he₁ : ∀ i, |(e₁ - (Pi.single ⟨0, Nat.two_pow_pos m⟩ shift : Fin (2 ^ m) → ℤ)) i| ≤
      (B_e₁ : ℤ))
    (he₂ : ∀ i, |e₂ i| ≤ (B_e₂ : ℤ)) :
    ∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ_out s
      (ciMulRescale q q' b ℓ rlk (ciEncrypt s a₁ (ciEncode m Δ x₁) (ciPack (2 ^ m) e₁))
        (ciEncrypt s a₂ (ciEncode m Δ x₂) (ciPack (2 ^ m) e₂))) j - x₁ j * x₂ j| := by
  let j_sh : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
  let e₀ : Fin (2 ^ m) → ℤ := e₁ - Pi.single j_sh shift
  let e₀P : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e₀
  let e₁P : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e₁
  let e₂P : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e₂
  have heq : e₁P = e₀P + shift • (1 : Negacyclic ℤ (2 ^ (m + 1))) := ciPack_shift_decomp shift e₁
  have hdec := ciMulRescale_dec_le hq hΔ hstep s hs_ok rlk e_rlk hk_ok hk_ci he_ci he_bd
    (ciEncrypt s a₁ (ciEncode m Δ x₁) e₁P) (ciEncrypt s a₂ (ciEncode m Δ x₂) e₂P)
    (ciEncode m Δ x₁ + e₁P) (ciEncode m Δ x₂ + e₂P)
    (fun j => x₁ j + (shift : ℝ) / Δ) x₂
    (phase_ciEncrypt s a₁ _ _ (isConjInvariant_ciEncode m Δ x₁)
      (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' e₁))
    (phase_ciEncrypt s a₂ _ _ (isConjInvariant_ciEncode m Δ x₂)
      (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' e₂))
    (isConjInvariant_add (isConjInvariant_ciEncode m Δ x₁)
      (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' e₁))
    (isConjInvariant_add (isConjInvariant_ciEncode m Δ x₂)
      (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' e₂))
    hM₁ hM₂
    (fun j => by
      rw [heq, ← add_assoc, add_right_comm (ciEncode m Δ x₁) e₀P (shift • 1)]
      exact ciEncode_shift_embed_le hΔ.ne' x₁ shift _ (norm_embedInt_ciPack_le e₀ he₁) j)
    (norm_embedInt_ciEncode_add_le Δ x₂ _ (norm_embedInt_ciPack_le e₂ he₂))
    hnowrap j₀
  let dR : ℝ := (2 ^ (m + 1) : ℕ)
  let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
  let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
  let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
  let δ : ℝ := (((q' : ℝ) / (q : ℝ)) *
    (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
      dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
    (dR / 2) * (1 + dR * (B_s : ℝ))) / Δ_out
  refine ⟨j₀, ?_⟩
  have h1 := norm_sub_triangle_of_lt
    (w := ciDecrypt m Δ_out s (ciMulRescale q q' b ℓ rlk
      (ciEncrypt s a₁ (ciEncode m Δ x₁) e₁P) (ciEncrypt s a₂ (ciEncode m Δ x₂) e₂P)) j₀)
    (target := x₁ j₀ * x₂ j₀) (target' := (x₁ j₀ + (shift : ℝ) / Δ) * x₂ j₀)
    (ε := ε_target) (δ := δ) (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])
  rwa [Real.norm_eq_abs] at h1

/-- Exact `= 1` failure theorem for `ciMulRescaleFailureGame`: shifting `errLaw₁` by the scalar
`Pi.single 0 shift` shifts every real slot of `x₁` by `shift / Δ`, forcing guaranteed failure at
slot `j₀` whenever `ε_target + E_mul' / Δ_out < |(x₁ j₀ + shift / Δ) * x₂ j₀ - x₁ j₀ * x₂ j₀|`.
Holds for all `[NeZero q]` including `q = 1`, where `ciMulRescale` collapses to `⟨0, 0⟩` and
`ciDecrypt` to `0` independently of `s`, `rlk`, `ct₁`, and `ct₂`. -/
theorem succProbability_ciMulRescaleFailureGame_eq_one
    {m q q' b ℓ B_s B_ksk B_e₁ B_e₂ : ℕ} [NeZero q] (hq : q ≤ 2 ^ (ℓ * b))
    {Δ Δ_out ε_target M₁ M₂ : ℝ} (hΔ : 0 < Δ)
    (hstep : Δ_out = ((q' : ℝ) / (q : ℝ)) * Δ ^ 2)
    (secretLaw rlkErrLaw errLaw₁ errLaw₂ : PMF (Fin (2 ^ m) → ℤ))
    (shift : ℤ) (x₁ x₂ : Fin (2 ^ m) → ℝ) (j₀ : Fin (2 ^ m))
    (hs : q ≠ 1 → ∀ s ∈ secretLaw.support, ∀ i, |s i| ≤ (B_s : ℤ))
    (hrlk : q ≠ 1 → ∀ e ∈ rlkErrLaw.support, ∀ i, |e i| ≤ (B_ksk : ℤ))
    (h₁ : q ≠ 1 → ∀ e ∈ errLaw₁.support, ∀ i, |e i| ≤ (B_e₁ : ℤ))
    (h₂ : q ≠ 1 → ∀ e ∈ errLaw₂.support, ∀ i, |e i| ≤ (B_e₂ : ℤ))
    (hM₁ : ∀ j, |x₁ j + (shift : ℝ) / Δ| ≤ M₁) (hM₂ : ∀ j, |x₂ j| ≤ M₂)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      Δ_out * (M₁ * M₂) + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) < (q' : ℝ) / 2)
    (hdev :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      let E₁ : ℝ := E_enc + dR * (B_e₁ : ℝ)
      let E₂ : ℝ := E_enc + dR * (B_e₂ : ℝ)
      ε_target + (((q' : ℝ) / (q : ℝ)) *
        (Δ * M₁ * E₂ + Δ * M₂ * E₁ + E₁ * E₂ +
          dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
        (dR / 2) * (1 + dR * (B_s : ℝ))) / Δ_out <
      |(x₁ j₀ + (shift : ℝ) / Δ) * x₂ j₀ - x₁ j₀ * x₂ j₀|) :
    (ciMulRescaleFailureGame q q' b ℓ Δ Δ_out ε_target secretLaw rlkErrLaw
      (errLaw₁.map (· + Pi.single ⟨0, Nat.two_pow_pos m⟩ shift)) errLaw₂
      x₁ x₂).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  dsimp only [ciMulRescaleFailureGame]
  let shVec : Fin (2 ^ m) → ℤ := Pi.single ⟨0, Nat.two_pow_pos m⟩ shift
  by_cases hq1 : q = 1
  · subst hq1
    obtain ⟨hq'_pos, hΔo_pos⟩ := q'_and_Δout_pos hΔ hstep ((abs_nonneg _).trans (hM₁ j₀))
      ((abs_nonneg _).trans (hM₂ j₀)) hnowrap
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e₂ => ?_
    obtain ⟨j, hj⟩ := ciMulRescale_shift_fail hq hΔ hstep shift x₁ x₂ j₀ hM₁ hM₂ hnowrap hdev
      0 (fun _ => by simp) rlk (fun _ => 0) (fun _ => negacyclic_zmod_one_eq _ _)
      (fun _ => ⟨negacyclic_zmod_one_eq _ _, Subsingleton.elim _ _⟩)
      (fun _ => isConjInvariant_zero _) (fun _ _ => by simp) a₁ a₂ shVec 0
      (fun _ => by
        dsimp only [shVec]
        rw [sub_self, Pi.zero_apply, abs_zero]
        exact Int.natCast_nonneg _)
      (fun _ => by simp)
    have hex : ∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ_out s
        (ciMulRescale 1 q' b ℓ rlk (ciEncrypt s a₁ (ciEncode m Δ x₁) (ciPack (2 ^ m) e₁))
          (ciEncrypt s a₂ (ciEncode m Δ x₂) (ciPack (2 ^ m) e₂))) j - x₁ j * x₂ j| :=
      ⟨j, by
        rw [ciDecrypt_q1_eq_zero_secret hq'_pos hΔo_pos, ciMulRescale_q1_eq_zero]
        rwa [ciMulRescale_q1_eq_zero] at hj⟩
    rw [@decide_eq_true _ (Classical.propDecidable _) hex]
    simp
  · have hS := ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp
      (good := fun s : Fin (2 ^ m) → ℤ => ∀ i, |s i| ≤ (B_s : ℤ)) (hs hq1)
    have hR := ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp
      (good := fun e : Fin (2 ^ m) → ℤ => ∀ i, |e i| ≤ (B_ksk : ℤ)) (hrlk hq1)
    have hE1 := ThresholdFHE.toOuterMeasure_shift_le_zero errLaw₁ shVec (h₁ hq1)
    have hE2 := ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp
      (good := fun e : Fin (2 ^ m) → ℤ => ∀ i, |e i| ≤ (B_e₂ : ℤ)) (h₂ hq1)
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le secretLaw _
      (fun s => ∀ i, |s i| ≤ (B_s : ℤ)) {false} (err := 0) hS fun s hs_ok =>
      (toOuterMeasure_ciKskLaw_bind_le rlkErrLaw s _ (fun _ _ => hR) {false} _ (errRest := 0)
        (fun rlk ⟨e_rlk, hk_ok, hk_ci, he_ci, he_bd⟩ =>
          PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
          (ThresholdFHE.toOuterMeasure_bind_tail_le (errLaw₁.map (· + shVec)) _
            (fun e₁ => ∀ i, |(e₁ - shVec) i| ≤ (B_e₁ : ℤ)) {false} (err := 0) hE1
            fun e₁ he₁ => PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
              (ThresholdFHE.toOuterMeasure_bind_tail_le errLaw₂ _
                (fun e₂ => ∀ i, |e₂ i| ≤ (B_e₂ : ℤ)) {false} (err := 0) hE2
                fun e₂ he₂ => by
                  have hex := ciMulRescale_shift_fail hq hΔ hstep shift x₁ x₂ j₀ hM₁ hM₂ hnowrap
                    hdev s hs_ok rlk e_rlk hk_ok hk_ci he_ci he_bd a₁ a₂ e₁ e₂ he₁ he₂
                  rw [@decide_eq_true _ (Classical.propDecidable _) hex]
                  simp).trans_eq
                (by simp only [add_zero])).trans_eq (by simp only [add_zero]))).trans_eq
        (by simp [hq1])).trans_eq (by simp only [add_zero, ENNReal.coe_zero])

/-! ### 3. Conjugate-Invariant Slot-Rotation Failure Game -/

/-- Probabilistic failure game for compact conjugate-invariant CKKS slot rotation (`ciRotate`):
samples a compact secret `s`, a conjugate-invariant rotation key `rk` for `τ_{5 ^ r}` from
`ciKskLaw`, a fresh compact uniform mask `a`, and a compact error `e` around `ciEncode m Δ x`,
returning `true` iff some real slot of `ciDecrypt m Δ s` deviates from `x ((j + r) % 2 ^ m)` by
strictly more than `ε_target`. -/
@[expose] noncomputable def ciRotateFailureGame {m : ℕ} (q b ℓ r : ℕ) [NeZero q]
    (Δ ε_target : ℝ)
    (secretLaw rkErrLaw errLaw : PMF (Fin (2 ^ m) → ℤ))
    (x : Fin (2 ^ m) → ℝ) : Game := do
  let s ← secretLaw
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  let sRot := galoisAutomorph (5 ^ r) (Odd.pow odd_five) sQ
  let rk ← ciKskLaw ℓ b rkErrLaw s sRot
  let a ← PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)
  let e ← errLaw
  let ct := ciEncrypt s a (ciEncode m Δ x) (ciPack (2 ^ m) e)
  let out := ciRotate b ℓ r rk ct
  return @decide (∃ j : Fin (2 ^ m),
    ε_target < |ciDecrypt m Δ s out j - x ⟨(j.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩|)
    (Classical.propDecidable _)

private theorem ciRotate_hrk_full {m q b ℓ r : ℕ}
    (s : Fin (2 ^ m) → ℤ) (rk : KeySwitchKey (2 ^ (m + 1)) q ℓ)
    (e_rk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hrk : IsKSK b (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s))
      (galoisAutomorph (5 ^ r) (Odd.pow odd_five)
        (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s))) rk e_rk)
    (hrk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (rk.entries j).mask ∧
      (rk.entries j).mask.coeffs
        ⟨2 ^ m, by
          rw [pow_succ']
          have := Nat.two_pow_pos m
          omega⟩ = 0)
    (he_rk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_rk j))
    (k : Fin ℓ) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    let mid : Fin (2 ^ (m + 1)) := ⟨2 ^ m, by
      rw [pow_succ']
      have := Nat.two_pow_pos m
      omega⟩
    IsConjInvariant hd (rk.entries k).mask ∧ IsConjInvariant hd (rk.entries k).body ∧
      (rk.entries k).mask.coeffs mid = 0 ∧ (rk.entries k).body.coeffs mid = 0 := by
  intro hd mid
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  let sRot := galoisAutomorph (5 ^ r) (Odd.pow odd_five) sQ
  have hsQ_ci : IsConjInvariant hd sQ :=
    isConjInvariant_castPoly (q := q) (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' s)
  have hsRot_ci : IsConjInvariant hd sRot := isConjInvariant_galoisAutomorph _ _ hsQ_ci
  have hsQ_mid : sQ.coeffs mid = 0 := by
    change (Int.castRingHom (ZMod q))
      ((ciPack (2 ^ m) s).coeffs ⟨2 ^ m, by
        have := Nat.two_pow_pos m
        omega⟩) = 0
    rw [ciPack_coeffs_mid (Nat.two_pow_pos m).ne' s, map_zero]
  have hsRot_mid : sRot.coeffs mid = 0 :=
    automorph_mid_eq_zero m (5 ^ r) (Odd.pow odd_five) hsQ_mid
  have hbe : (rk.entries k).body =
      (2 ^ (k.val * b) : ZMod q) • sRot + castPoly (e_rk k) + (rk.entries k).mask * sQ :=
    eq_add_of_sub_eq (hrk k)
  let mVec : Fin (2 ^ m) → ZMod q := ciUnpack (2 ^ m) (rk.entries k).mask
  have hms_eq : (rk.entries k).mask * sQ =
      (ciPack (2 ^ m) mVec : Negacyclic (ZMod q) (2 ^ (m + 1))) *
        (ciPack (2 ^ m) (fun i => (s i : ZMod q)) : Negacyclic (ZMod q) (2 ^ (m + 1))) := by
    rw [ciPack_ciUnpack_of_mid (Nat.two_pow_pos m).ne' (hrk_ci k).1 (hrk_ci k).2]
    congr 1
    exact mapPoly_ciPack (Int.castRingHom (ZMod q)) (2 ^ m) s
  have hms_mid : ((ciPack (2 ^ m) mVec : Negacyclic (ZMod q) (2 ^ (m + 1))) *
      (ciPack (2 ^ m) (fun i => (s i : ZMod q)) : Negacyclic (ZMod q) (2 ^ (m + 1)))).coeffs
      mid = 0 :=
    mul_mid_eq_zero m (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' mVec)
      (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' _)
      (ciPack_coeffs_mid (Nat.two_pow_pos m).ne' mVec)
      (ciPack_coeffs_mid (Nat.two_pow_pos m).ne' _)
  have he_mid : (e_rk k).coeffs mid = 0 := by
    have hpk : (ciPack (2 ^ m) (ciUnpack (2 ^ m) (e_rk k)) : Negacyclic ℤ (2 ^ (m + 1))) =
        e_rk k :=
      ciPack_ciUnpack (R := ℤ) (n := 2 ^ m) (Nat.two_pow_pos m).ne' (fun _ hx => by omega)
        (he_rk_ci k)
    rw [← hpk]
    exact ciPack_coeffs_mid (Nat.two_pow_pos m).ne' _
  refine ⟨(hrk_ci k).1, hbe ▸ isConjInvariant_add
    (isConjInvariant_add (isConjInvariant_smul _ hsRot_ci)
      (isConjInvariant_castPoly (he_rk_ci k)))
    (isConjInvariant_mul (hrk_ci k).1 hsQ_ci), (hrk_ci k).2, ?_⟩
  rw [hbe, coeffs_add, coeffs_add, coeffs_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hsRot_mid, mul_zero, zero_add, hms_eq, hms_mid,
    add_zero, castPoly, coeffs_mapPoly, he_mid, map_zero]

private theorem ciRotate_dec_le {m q b ℓ r B_ksk B_e : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ M : ℝ} (hΔ : 0 < Δ)
    (s : Fin (2 ^ m) → ℤ) (rk : KeySwitchKey (2 ^ (m + 1)) q ℓ)
    (e_rk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hrk : IsKSK b (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s))
      (galoisAutomorph (5 ^ r) (Odd.pow odd_five)
        (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s))) rk e_rk)
    (hrk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (rk.entries j).mask ∧
      (rk.entries j).mask.coeffs
        ⟨2 ^ m, by
          rw [pow_succ']
          have := Nat.two_pow_pos m
          omega⟩ = 0)
    (he_rk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_rk j))
    (he_rk : ∀ j i, |(e_rk j).coeffs i| ≤ (B_ksk : ℤ))
    (ct : CICiphertext m q) (msg err : Negacyclic ℤ (2 ^ (m + 1)))
    (x_eff : Fin (2 ^ m) → ℝ)
    (hph : (ciToRLWE ct).phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) (msg + err))
    (hM : ∀ j, |x_eff j| ≤ M)
    (hmsg : ∀ j : Fin (2 ^ (m + 1) / 2),
      ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) msg j -
        (Δ : ℂ) * (x_eff ⟨j.val, Nat.lt_of_lt_of_eq j.isLt
          (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℂ)‖ ≤
      ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2)
    (herr : ∀ j : Fin (2 ^ (m + 1) / 2),
      ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) err j‖ ≤
      ((2 ^ (m + 1) : ℕ) : ℝ) * (B_e : ℝ))
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      Δ * M + (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) < (q : ℝ) / 2)
    (j : Fin (2 ^ m)) :
    let dR : ℝ := (2 ^ (m + 1) : ℕ)
    let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
    |ciDecrypt m Δ s (ciRotate b ℓ r rk ct) j -
      x_eff ⟨(j.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩| ≤
      (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) / Δ := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let dR : ℝ := (2 ^ (m + 1) : ℕ)
  let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
  let E_rot : ℝ := E_enc + dR * (B_e : ℝ) + dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
  have hrk_full := ciRotate_hrk_full s rk e_rk hrk hrk_ci he_rk_ci
  obtain ⟨e_rot, hrot_ph, hrot_msg, hrot_bd⟩ := ciRotate_phase_and_error_le b ℓ r B_ksk hq s rk
    e_rk hrk hrk_full he_rk ct msg err hph herr
  have hE (k : Fin (2 ^ (m + 1) / 2)) :
      ‖embedInt hd (galoisAutomorph (5 ^ r) (Odd.pow odd_five) msg + e_rot) k -
        (Δ : ℂ) * (x_eff ⟨(k.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : ℂ)‖ ≤
        E_rot := by
    let kr : Fin (2 ^ (m + 1) / 2) :=
      ⟨(k.val + r) % (2 ^ (m + 1) / 2), Nat.mod_lt _ (halfDim_pos (Nat.succ_pos m))⟩
    have hidx : (⟨kr.val, Nat.lt_of_lt_of_eq kr.isLt
        (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : Fin (2 ^ m)) =
        ⟨(k.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ :=
      Fin.ext (congrArg ((k.val + r) % ·) (by rw [pow_succ', Nat.mul_div_right _ two_pos]))
    rw [map_add, Pi.add_apply, hrot_msg k, add_sub_right_comm]
    have h1 := hmsg kr
    rw [hidx] at h1
    dsimp only [E_rot, E_enc, dR]
    linarith [norm_add_le (embedInt hd msg kr -
      (Δ : ℂ) * (x_eff ⟨(k.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : ℂ))
      (embedInt hd e_rot k), hrot_bd k]
  have hnw : ∀ i : Fin (2 ^ (m + 1)),
      |((galoisAutomorph (5 ^ r) (Odd.pow odd_five) msg + e_rot).coeffs i : ℝ)| < (q : ℝ) / 2 :=
    fun i => (abs_coeffs_int_le_of_approx (m := m + 1) (Nat.succ_pos m) hΔ.le _
      (fun k => (x_eff ⟨(k.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : ℂ))
      (fun k => by simpa [Complex.norm_real, Real.norm_eq_abs] using hM _) hE i).trans_lt hnowrap
  exact ciDecrypt_error_le hΔ s (ciRotate b ℓ r rk ct) _
    (fun k => x_eff ⟨(k.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩) hrot_ph hnw j
    (hE ⟨j.val, by
      rw [pow_succ', Nat.mul_div_right _ (by decide)]
      exact j.isLt⟩)

/-- General tail-bound theorem for `ciRotateFailureGame`: requires no bound on `secretLaw`. -/
theorem succProbability_ciRotateFailureGame_le {m q b ℓ r B_ksk B_e : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ ε_target M : ℝ} (hΔ : 0 < Δ)
    (secretLaw rkErrLaw errLaw : PMF (Fin (2 ^ m) → ℤ))
    (x : Fin (2 ^ m) → ℝ) (hM : ∀ j, |x j| ≤ M)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      Δ * M + (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) < (q : ℝ) / 2)
    (hε :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) / Δ ≤ ε_target)
    {δ_rk δ_e : ℝ≥0}
    (hrk : rkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_ksk : ℤ)} ≤ δ_rk)
    (he : errLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_e : ℤ)} ≤ δ_e) :
    (ciRotateFailureGame q b ℓ r Δ ε_target secretLaw rkErrLaw errLaw x).succProbability ≤
      (ℓ : ℝ≥0) * δ_rk + δ_e := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  dsimp only [ciRotateFailureGame]
  refine (PMF.toOuterMeasure_bind_le secretLaw _ {true} fun s =>
    toOuterMeasure_ciKskLaw_bind_le rkErrLaw s _ (fun _ _ => hrk) {true} _ (errRest := δ_e)
      fun rk ⟨e_rk, hrk_ok, hrk_ci, he_rk_ci, he_rk_bd⟩ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le errLaw _ (fun e => ∀ i, |e i| ≤ (B_e : ℤ))
          {true} (err := 0) he fun e he_ok => by
            have hmsg : ∀ j : Fin (2 ^ (m + 1) / 2),
                ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x) j -
                  (Δ : ℂ) * (x ⟨j.val, Nat.lt_of_lt_of_eq j.isLt
                    (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℂ)‖ ≤
                  ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 := fun j => by
              simpa only [add_zero] using norm_embedInt_ciEncode_add_le Δ x 0 (B := 0)
                (fun _ => by simp) j
            have hno : ¬ ∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ s
                (ciRotate b ℓ r rk (ciEncrypt s a (ciEncode m Δ x) (ciPack (2 ^ m) e))) j -
                x ⟨(j.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩| := fun ⟨j, hj⟩ =>
              ((ciRotate_dec_le hq hΔ s rk e_rk hrk_ok hrk_ci he_rk_ci he_rk_bd
                (ciEncrypt s a (ciEncode m Δ x) (ciPack (2 ^ m) e))
                (ciEncode m Δ x) (ciPack (2 ^ m) e) x
                (phase_ciEncrypt s a _ _ (isConjInvariant_ciEncode m Δ x)
                  (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' e))
                hM hmsg (norm_embedInt_ciPack_le e he_ok) hnowrap j).trans hε).not_gt hj
            simp [hno]).trans_eq (by simp)).trans ?_
  split_ifs <;> simp

/-- Sub-Gaussian specialization of `succProbability_ciRotateFailureGame_le` for compact
independent `Fin (2 ^ m)` coordinate laws. -/
theorem succProbability_ciRotateFailureGame_le_of_subgaussian
    {m q b ℓ r B_ksk B_e : ℕ} [NeZero q]
    {Ω_rk Ω_e : Type*} [Finite Ω_rk] [Finite Ω_e]
    [MeasurableSpace Ω_rk] [MeasurableSingletonClass Ω_rk]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ ε_target M : ℝ} (hΔ : 0 < Δ)
    (secretLaw : PMF (Fin (2 ^ m) → ℤ))
    (μ_rk : Fin (2 ^ m) → PMF Ω_rk) (val_rk : Ω_rk → ℤ)
    (μ_e : Fin (2 ^ m) → PMF Ω_e) (val_e : Ω_e → ℤ)
    (σ_rk σ_e : ℝ≥0)
    (hsub_rk : ∀ i, HasSubgaussianMGF (fun y => (val_rk y : ℝ)) (σ_rk ^ 2) (μ_rk i).toMeasure)
    (hsub_e : ∀ i, HasSubgaussianMGF (fun y => (val_e y : ℝ)) (σ_e ^ 2) (μ_e i).toMeasure)
    (x : Fin (2 ^ m) → ℝ) (hM : ∀ j, |x j| ≤ M)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      Δ * M + (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) < (q : ℝ) / 2)
    (hε :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) / Δ ≤ ε_target) :
    (ciRotateFailureGame q b ℓ r Δ ε_target secretLaw
      ((Probability.PMF.pi μ_rk).map fun ω i => val_rk (ω i))
      ((Probability.PMF.pi μ_e).map fun ω i => val_e (ω i))
      x).succProbability ≤
      (ℓ : ℝ≥0) * (((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rk : ℝ) ^ 2)))) +
      ((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2))) := by
  have hrk := toOuterMeasure_ciCompactSubgaussian_le (B := B_ksk) μ_rk val_rk σ_rk hsub_rk
  have he := toOuterMeasure_ciCompactSubgaussian_le (B := B_e) μ_e val_e σ_e hsub_e
  exact succProbability_ciRotateFailureGame_le hq hΔ secretLaw _ _ x hM hnowrap hε hrk he

private theorem ciRotate_shift_fail {m q b ℓ r B_ksk B_e : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ ε_target M : ℝ} (hΔ : 0 < Δ)
    (shift : ℤ) (x : Fin (2 ^ m) → ℝ) (hM : ∀ j, |x j + (shift : ℝ) / Δ| ≤ M)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      Δ * M + (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) < (q : ℝ) / 2)
    (hdev :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      ε_target + (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) / Δ < |(shift : ℝ) / Δ|)
    (s : Fin (2 ^ m) → ℤ) (rk : KeySwitchKey (2 ^ (m + 1)) q ℓ)
    (e_rk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hrk_ok : IsKSK b (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s))
      (galoisAutomorph (5 ^ r) (Odd.pow odd_five)
        (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s))) rk e_rk)
    (hrk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (rk.entries j).mask ∧
      (rk.entries j).mask.coeffs
        ⟨2 ^ m, by
          have _h2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
          have := Nat.two_pow_pos m
          omega⟩ = 0)
    (he_rk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_rk j))
    (he_rk_bd : ∀ j i, |(e_rk j).coeffs i| ≤ (B_ksk : ℤ))
    (a : Fin (2 ^ m) → ZMod q) (e : Fin (2 ^ m) → ℤ)
    (he_ok : ∀ i, |(e - (Pi.single ⟨0, Nat.two_pow_pos m⟩ shift : Fin (2 ^ m) → ℤ)) i| ≤
      (B_e : ℤ)) :
    ∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ s
      (ciRotate b ℓ r rk (ciEncrypt s a (ciEncode m Δ x) (ciPack (2 ^ m) e))) j -
      x ⟨(j.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩| := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let j₀ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
  let e₀ : Fin (2 ^ m) → ℤ := e - Pi.single j₀ shift
  let eP : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e
  let e₀P : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) e₀
  have hsum : ciEncode m Δ x + eP =
      (ciEncode m Δ x + shift • (1 : Negacyclic ℤ (2 ^ (m + 1)))) + e₀P := by
    have heq : eP = e₀P + shift • (1 : Negacyclic ℤ (2 ^ (m + 1))) := ciPack_shift_decomp shift e
    rw [heq, ← add_assoc, add_right_comm (ciEncode m Δ x) e₀P (shift • 1)]
  have hmsg : ∀ j : Fin (2 ^ (m + 1) / 2),
      ‖embedInt hd (ciEncode m Δ x + shift • (1 : Negacyclic ℤ (2 ^ (m + 1)))) j -
        (Δ : ℂ) * ((x ⟨j.val, Nat.lt_of_lt_of_eq j.isLt
          (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ +
          (shift : ℝ) / Δ : ℝ) : ℂ)‖ ≤ ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 := fun j => by
    simpa only [add_zero] using ciEncode_shift_embed_le hΔ.ne' x shift 0 (B := 0)
      (fun _ => by simp) j
  have hdec := ciRotate_dec_le hq hΔ s rk e_rk hrk_ok hrk_ci he_rk_ci he_rk_bd
    (ciEncrypt s a (ciEncode m Δ x) eP)
    (ciEncode m Δ x + shift • (1 : Negacyclic ℤ (2 ^ (m + 1)))) e₀P
    (fun j => x j + (shift : ℝ) / Δ)
    (hsum ▸ phase_ciEncrypt s a _ _ (isConjInvariant_ciEncode m Δ x)
      (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' e))
    hM hmsg (norm_embedInt_ciPack_le e₀ he_ok) hnowrap j₀
  let dR : ℝ := (2 ^ (m + 1) : ℕ)
  let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
  let δ : ℝ := (E_enc + dR * (B_e : ℝ) +
    dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) / Δ
  refine ⟨j₀, ?_⟩
  have h1 := norm_sub_triangle_of_lt
    (w := ciDecrypt m Δ s (ciRotate b ℓ r rk (ciEncrypt s a (ciEncode m Δ x) eP)) j₀)
    (target := x ⟨(j₀.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩)
    (target' := x ⟨(j₀.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ + (shift : ℝ) / Δ)
    (ε := ε_target) (δ := δ) (by rwa [Real.norm_eq_abs])
    (by rwa [Real.norm_eq_abs, add_sub_cancel_left])
  rwa [Real.norm_eq_abs] at h1

/-- Exact `= 1` failure theorem for `ciRotateFailureGame`: shifting `errLaw` by
`Pi.single 0 shift` moves every real slot by `shift / Δ`, forcing guaranteed failure at every slot
whenever `ε_target + E_rot / Δ < |shift / Δ|`. -/
theorem succProbability_ciRotateFailureGame_eq_one
    {m q b ℓ r B_ksk B_e : ℕ} [NeZero q] (hq : q ≤ 2 ^ (ℓ * b))
    {Δ ε_target M : ℝ} (hΔ : 0 < Δ)
    (secretLaw rkErrLaw errLaw : PMF (Fin (2 ^ m) → ℤ))
    (shift : ℤ) (x : Fin (2 ^ m) → ℝ) (hM : ∀ j, |x j + (shift : ℝ) / Δ| ≤ M)
    (hrk : ∀ e ∈ rkErrLaw.support, ∀ i, |e i| ≤ (B_ksk : ℤ))
    (he : ∀ e ∈ errLaw.support, ∀ i, |e i| ≤ (B_e : ℤ))
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      Δ * M + (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) < (q : ℝ) / 2)
    (hdev :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      let E_enc : ℝ := ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2
      ε_target + (E_enc + dR * (B_e : ℝ) +
        dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) / Δ < |(shift : ℝ) / Δ|) :
    (ciRotateFailureGame q b ℓ r Δ ε_target secretLaw rkErrLaw
      (errLaw.map (· + Pi.single ⟨0, Nat.two_pow_pos m⟩ shift)) x).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  dsimp only [ciRotateFailureGame]
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let mid : Fin (2 ^ (m + 1)) := ⟨2 ^ m, by
    rw [pow_succ']
    have := Nat.two_pow_pos m
    omega⟩
  let shVec : Fin (2 ^ m) → ℤ := Pi.single ⟨0, Nat.two_pow_pos m⟩ shift
  have hR := ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp
    (good := fun e : Fin (2 ^ m) → ℤ => ∀ i, |e i| ≤ (B_ksk : ℤ)) hrk
  have hE := ThresholdFHE.toOuterMeasure_shift_le_zero errLaw shVec he
  have hinner (s : Fin (2 ^ m) → ℤ) (rk : KeySwitchKey (2 ^ (m + 1)) q ℓ)
      (hk : ∃ e_rk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)),
        IsKSK b (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s))
          (galoisAutomorph (5 ^ r) (Odd.pow odd_five)
            (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s))) rk e_rk ∧
        (∀ j, IsConjInvariant hd (rk.entries j).mask ∧ (rk.entries j).mask.coeffs mid = 0) ∧
        (∀ j, IsConjInvariant hd (e_rk j)) ∧ ∀ j i, |(e_rk j).coeffs i| ≤ (B_ksk : ℤ)) :
      ((PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).bind fun a =>
        (errLaw.map (· + shVec)).bind fun e =>
        PMF.pure (@decide (∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ s
          (ciRotate b ℓ r rk (ciEncrypt s a (ciEncode m Δ x) (ciPack (2 ^ m) e))) j -
          x ⟨(j.val + r) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩|)
          (Classical.propDecidable _))).toOuterMeasure {false} ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
    obtain ⟨e_rk, hrk_ok, hrk_ci, he_rk_ci, he_rk_bd⟩ := hk
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le (errLaw.map (· + shVec)) _
      (fun e => ∀ i, |(e - shVec) i| ≤ (B_e : ℤ)) {false} (err := 0) hE fun e he_ok => ?_).trans_eq
      (by simp only [add_zero])
    have hex := ciRotate_shift_fail hq hΔ shift x hM hnowrap hdev s rk e_rk hrk_ok
      hrk_ci he_rk_ci he_rk_bd a e he_ok
    rw [@decide_eq_true _ (Classical.propDecidable _) hex]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, Bool.true_eq_false,
      ↓reduceIte, ENNReal.coe_zero, le_rfl]
  refine PMF.toOuterMeasure_bind_le secretLaw _ {false} fun s => ?_
  exact (toOuterMeasure_ciKskLaw_bind_le rkErrLaw s _ (fun _ _ => hR) {false} _ (errRest := 0)
    (hinner s)).trans_eq (by split_ifs <;> simp)

/-! ### 4. Standard-to-Conjugate-Invariant Conversion Failure Game -/

/-- Probabilistic failure game for zero-noise standard-to-conjugate-invariant CKKS conversion
(`stdToCI`): samples a compact secret `s`, a full `Negacyclic (ZMod q) (2 ^ (m + 1))` uniform mask
`a`, and a full integer error `e` around `encode (m := m + 1) _ Δ z`, applies `stdToCI`, and
returns `true` iff some real slot of `ciDecrypt m Δ s` deviates from `2 * (z j).re` by strictly
more than `ε_target`. -/
@[expose] noncomputable def stdToCIFailureGame {m : ℕ} (q : ℕ) [NeZero q]
    (Δ ε_target : ℝ)
    (secretLaw : PMF (Fin (2 ^ m) → ℤ))
    (errLaw : PMF (Negacyclic ℤ (2 ^ (m + 1))))
    (z : Fin (2 ^ (m + 1) / 2) → ℂ) : Game := do
  let s ← secretLaw
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ (m + 1)))
  let e ← errLaw
  let ct : Ciphertext (2 ^ (m + 1)) q :=
    ⟨a, a * sQ + castPoly (q := q) (encode (m := m + 1) (Nat.succ_pos m) Δ z + e)⟩
  let out := stdToCI ct
  return @decide (∃ j : Fin (2 ^ m),
    ε_target < |ciDecrypt m Δ s out j -
      2 * (z ⟨j.val, by
        rw [pow_succ', Nat.mul_div_right _ (by decide)]
        exact j.isLt⟩).re|)
    (Classical.propDecidable _)

private theorem stdToCI_dec_le {m q B_e : ℕ} {Δ M : ℝ} (hΔ : 0 < Δ)
    (s : Fin (2 ^ m) → ℤ) (ct : Ciphertext (2 ^ (m + 1)) q)
    (msg err : Negacyclic ℤ (2 ^ (m + 1))) (z_eff : Fin (2 ^ (m + 1) / 2) → ℂ)
    (hph : ct.phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) (msg + err))
    (hM : ∀ j, |(z_eff j).re| ≤ M)
    (hmsg : ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) msg j - (Δ : ℂ) * z_eff j‖ ≤
      ((2 ^ (m + 1) : ℕ) : ℝ) / 2)
    (herr : ∀ i, |err.coeffs i| ≤ (B_e : ℤ))
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      2 * Δ * M + (dR + 2 * dR * (B_e : ℝ)) < (q : ℝ) / 2)
    (j : Fin (2 ^ m)) :
    let dR : ℝ := (2 ^ (m + 1) : ℕ)
    |ciDecrypt m Δ s (stdToCI ct) j -
      2 * (z_eff ⟨j.val, by
        rw [pow_succ', Nat.mul_div_right _ (by decide)]
        exact j.isLt⟩).re| ≤
      (dR + 2 * dR * (B_e : ℝ)) / Δ := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let dR : ℝ := (2 ^ (m + 1) : ℕ)
  let g := 2 * 2 ^ (m + 1) - 1
  let hg := odd_two_mul_sub_one hd
  let B_err : ℝ := dR * (B_e : ℝ)
  have hB : ∀ k, ‖embedInt hd err k‖ ≤ B_err := fun k =>
    norm_embedInt_le hd err (fun i => by exact_mod_cast herr i) k
  obtain ⟨_, hstd_ph, hstd_msg, hstd_err⟩ := stdToCI_phase_and_error_le s ct msg err hph hB
  have hE (k : Fin (2 ^ (m + 1) / 2)) :
      ‖embedInt hd ((msg + galoisAutomorph g hg msg) + (err + galoisAutomorph g hg err)) k -
        (Δ : ℂ) * ((2 * (z_eff k).re : ℝ) : ℂ)‖ ≤ dR + 2 * B_err := by
    have hre : |(embedInt hd msg k).re - Δ * (z_eff k).re| ≤ dR / 2 := by
      have h := (Complex.abs_re_le_norm _).trans (hmsg k)
      rwa [show (embedInt hd msg k - (Δ : ℂ) * z_eff k).re =
        (embedInt hd msg k).re - Δ * (z_eff k).re by simp] at h
    rw [map_add, Pi.add_apply, hstd_msg k, add_sub_right_comm,
      show (2 * (embedInt hd msg k).re : ℂ) - (Δ : ℂ) * ((2 * (z_eff k).re : ℝ) : ℂ) =
        ((2 * ((embedInt hd msg k).re - Δ * (z_eff k).re) : ℝ) : ℂ) by
          push_cast
          ring]
    have h1 := norm_add_le (((2 * ((embedInt hd msg k).re - Δ * (z_eff k).re) : ℝ) : ℂ))
      (embedInt hd (err + galoisAutomorph g hg err) k)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h1
    linarith [h1, hstd_err k]
  have hnw : ∀ i : Fin (2 ^ (m + 1)),
      |(((msg + galoisAutomorph g hg msg) + (err + galoisAutomorph g hg err)).coeffs i : ℝ)| <
        (q : ℝ) / 2 := fun i =>
    (abs_coeffs_int_le_of_approx (m := m + 1) (Nat.succ_pos m) hΔ.le _
      (fun k => ((2 * (z_eff k).re : ℝ) : ℂ)) (M := 2 * M) (E := dR + 2 * B_err)
      (fun k => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hM k) two_pos.le)
      hE i).trans_lt (by linarith [hnowrap])
  exact ciDecrypt_error_le hΔ s (stdToCI ct) _
    (fun k => 2 * (z_eff ⟨k.val, by
      rw [pow_succ', Nat.mul_div_right _ (by decide)]
      exact k.isLt⟩).re) hstd_ph hnw j
    (by
      dsimp only [B_err, dR] at hE
      rw [← mul_assoc] at hE
      exact hE ⟨j.val, by
        rw [pow_succ', Nat.mul_div_right _ (by decide)]
        exact j.isLt⟩)

/-- General tail-bound theorem for `stdToCIFailureGame`: requires no bound on `secretLaw`. -/
theorem succProbability_stdToCIFailureGame_le {m q B_e : ℕ} [NeZero q]
    {Δ ε_target M : ℝ} (hΔ : 0 < Δ)
    (secretLaw : PMF (Fin (2 ^ m) → ℤ))
    (errLaw : PMF (Negacyclic ℤ (2 ^ (m + 1))))
    (z : Fin (2 ^ (m + 1) / 2) → ℂ) (hM : ∀ j, |(z j).re| ≤ M)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      2 * Δ * M + (dR + 2 * dR * (B_e : ℝ)) < (q : ℝ) / 2)
    (hε :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      (dR + 2 * dR * (B_e : ℝ)) / Δ ≤ ε_target)
    {δ_e : ℝ≥0} (he : errLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e) :
    (stdToCIFailureGame q Δ ε_target secretLaw errLaw z).succProbability ≤ δ_e := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  dsimp only [stdToCIFailureGame]
  refine PMF.toOuterMeasure_bind_le secretLaw _ {true} fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le errLaw _ (fun e => ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
        {true} (err := 0) he fun e he_ok => by
          let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) :=
            castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
          let ct : Ciphertext (2 ^ (m + 1)) q :=
            ⟨a, a * sQ + castPoly (q := q) (encode (m := m + 1) (Nat.succ_pos m) Δ z + e)⟩
          have hno : ¬ ∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ s (stdToCI ct) j -
              2 * (z ⟨j.val, by
                rw [pow_succ', Nat.mul_div_right _ (by decide)]
                exact j.isLt⟩).re| := fun ⟨j, hj⟩ =>
            ((stdToCI_dec_le hΔ s ct (encode (m := m + 1) (Nat.succ_pos m) Δ z) e z
              (by
                change a * sQ + castPoly (q := q) (encode (m := m + 1) (Nat.succ_pos m) Δ z + e) -
                  a * sQ = _
                rw [add_sub_cancel_left]) hM
              (norm_embedInt_encode_sub_le (Nat.succ_pos m) Δ z) he_ok hnowrap j).trans hε).not_gt
              hj
          rw [@decide_eq_false _ (Classical.propDecidable _) hno]
          simp).trans_eq (by simp)

/-- Sub-Gaussian specialization of `succProbability_stdToCIFailureGame_le` for full
`Negacyclic ℤ (2 ^ (m + 1))` error laws with independent sub-Gaussian coefficients. -/
theorem succProbability_stdToCIFailureGame_le_of_subgaussian {m q B_e : ℕ} [NeZero q]
    {Ω_e : Type*} [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    {Δ ε_target M : ℝ} (hΔ : 0 < Δ)
    (secretLaw : PMF (Fin (2 ^ m) → ℤ))
    (μ_e : Fin (2 ^ (m + 1)) → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ i, HasSubgaussianMGF (fun y => (val_e y : ℝ)) (σ_e ^ 2) (μ_e i).toMeasure)
    (z : Fin (2 ^ (m + 1) / 2) → ℂ) (hM : ∀ j, |(z j).re| ≤ M)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      2 * Δ * M + (dR + 2 * dR * (B_e : ℝ)) < (q : ℝ) / 2)
    (hε :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      (dR + 2 * dR * (B_e : ℝ)) / Δ ≤ ε_target) :
    (stdToCIFailureGame q Δ ε_target secretLaw
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun i => val_e (ω i))
      z).succProbability ≤
      ((2 ^ (m + 1) : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2))) :=
  succProbability_stdToCIFailureGame_le hΔ secretLaw _ z hM hnowrap hε
    ((toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e).trans_eq (by
      rw [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]))

private theorem stdToCI_shift_fail {m q B_e : ℕ} {Δ ε_target M : ℝ} (hΔ : 0 < Δ)
    (shift : ℤ) (z : Fin (2 ^ (m + 1) / 2) → ℂ)
    (hM : ∀ j, |(z j).re + (shift : ℝ) / Δ| ≤ M)
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      2 * Δ * M + (dR + 2 * dR * (B_e : ℝ)) < (q : ℝ) / 2)
    (hdev :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      ε_target + (dR + 2 * dR * (B_e : ℝ)) / Δ < |2 * (shift : ℝ) / Δ|)
    (s : Fin (2 ^ m) → ℤ) (a : Negacyclic (ZMod q) (2 ^ (m + 1)))
    (e : Negacyclic ℤ (2 ^ (m + 1)))
    (he_ok : ∀ i, |(e - shift • 1).coeffs i| ≤ (B_e : ℤ)) :
    let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) :=
      castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
    let ct : Ciphertext (2 ^ (m + 1)) q :=
      ⟨a, a * sQ + castPoly (q := q) (encode (m := m + 1) (Nat.succ_pos m) Δ z + e)⟩
    ∃ j : Fin (2 ^ m), ε_target < |ciDecrypt m Δ s (stdToCI ct) j -
      2 * (z ⟨j.val, by
        rw [pow_succ', Nat.mul_div_right _ (by decide)]
        exact j.isLt⟩).re| := by
  intro sQ ct
  let j₀ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
  let j₀' : Fin (2 ^ (m + 1) / 2) := ⟨0, by
    rw [pow_succ', Nat.mul_div_right _ (by decide)]
    exact Nat.two_pow_pos m⟩
  let e₀ := e - shift • 1
  have hsum : encode (m := m + 1) (Nat.succ_pos m) Δ z + e =
      (encode (m := m + 1) (Nat.succ_pos m) Δ z + shift • 1) + e₀ := by
    simp only [e₀]
    abel
  have hmsg (k : Fin (2 ^ (m + 1) / 2)) :
      ‖embedInt (pow_ne_zero (m + 1) two_ne_zero)
        (encode (m := m + 1) (Nat.succ_pos m) Δ z + shift • 1) k -
        (Δ : ℂ) * (z k + ((shift : ℝ) / Δ : ℂ))‖ ≤ ((2 ^ (m + 1) : ℕ) : ℝ) / 2 := by
    have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    have hsh : (Δ : ℂ) * ((shift : ℝ) / Δ : ℂ) = (shift : ℂ) := by
      rw [show ((shift : ℝ) / Δ : ℂ) = (shift : ℂ) / (Δ : ℂ) by
        push_cast
        rfl, mul_div_cancel₀ _ hΔC]
    rw [map_add, Pi.add_apply, zsmul_eq_mul, mul_one, map_intCast, Pi.intCast_apply,
      mul_add, hsh, add_sub_add_right_eq_sub]
    exact norm_embedInt_encode_sub_le (Nat.succ_pos m) Δ z k
  have hdec := stdToCI_dec_le hΔ s ct (encode (m := m + 1) (Nat.succ_pos m) Δ z + shift • 1) e₀
    (fun k => z k + ((shift : ℝ) / Δ : ℂ))
    (by
      rw [← hsum]
      change a * sQ + castPoly (q := q) (encode (m := m + 1) (Nat.succ_pos m) Δ z + e) -
        a * sQ = _
      rw [add_sub_cancel_left])
    (fun k => by
      rw [Complex.add_re, show (((shift : ℝ) / Δ : ℂ)).re = (shift : ℝ) / Δ by
        exact_mod_cast Complex.ofReal_re ((shift : ℝ) / Δ)]
      exact hM k) hmsg he_ok hnowrap j₀
  have hgap : |2 * (z j₀' + ((shift : ℝ) / Δ : ℂ)).re - 2 * (z j₀').re| =
      |2 * (shift : ℝ) / Δ| := by
    rw [Complex.add_re, show (((shift : ℝ) / Δ : ℂ)).re = (shift : ℝ) / Δ by
      exact_mod_cast Complex.ofReal_re ((shift : ℝ) / Δ)]
    ring_nf
  refine ⟨j₀, ?_⟩
  have hdev' : ε_target + (((2 ^ (m + 1) : ℕ) : ℝ) +
      2 * ((2 ^ (m + 1) : ℕ) : ℝ) * (B_e : ℝ)) / Δ <
      ‖2 * (z j₀' + ((shift : ℝ) / Δ : ℂ)).re - 2 * (z j₀').re‖ := by
    rw [Real.norm_eq_abs, hgap]
    exact hdev
  simpa only [Real.norm_eq_abs] using norm_sub_triangle_of_lt
    (by simpa only [Real.norm_eq_abs] using hdec) hdev'

/-- Exact `= 1` failure theorem for `stdToCIFailureGame`: shifting `errLaw` by `shift • 1` moves
every extracted real slot `2 * (z j).re` by `2 * shift / Δ`, forcing guaranteed failure whenever
`ε_target + (dR + 2 * dR * B_e) / Δ < |2 * shift / Δ|`. -/
theorem succProbability_stdToCIFailureGame_eq_one {m q B_e : ℕ} [NeZero q]
    {Δ ε_target M : ℝ} (hΔ : 0 < Δ)
    (secretLaw : PMF (Fin (2 ^ m) → ℤ))
    (errLaw : PMF (Negacyclic ℤ (2 ^ (m + 1))))
    (shift : ℤ) (z : Fin (2 ^ (m + 1) / 2) → ℂ)
    (hM : ∀ j, |(z j).re + (shift : ℝ) / Δ| ≤ M)
    (he : ∀ e ∈ errLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hnowrap :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      2 * Δ * M + (dR + 2 * dR * (B_e : ℝ)) < (q : ℝ) / 2)
    (hdev :
      let dR : ℝ := (2 ^ (m + 1) : ℕ)
      ε_target + (dR + 2 * dR * (B_e : ℝ)) / Δ < |2 * (shift : ℝ) / Δ|) :
    (stdToCIFailureGame q Δ ε_target secretLaw
      (errLaw.map (· + shift • (1 : Negacyclic ℤ (2 ^ (m + 1))))) z).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  dsimp only [stdToCIFailureGame]
  refine PMF.toOuterMeasure_bind_le secretLaw _ {false} fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le
        (errLaw.map (· + shift • (1 : Negacyclic ℤ (2 ^ (m + 1))))) _
        (fun e => ∀ i, |(e - shift • 1).coeffs i| ≤ (B_e : ℤ))
        {false} (ThresholdFHE.toOuterMeasure_shift_le_zero errLaw _ he) (err := 0)
        fun e he_ok => by
          have hex := stdToCI_shift_fail hΔ shift z hM hnowrap hdev s a e he_ok
          rw [@decide_eq_true _ (Classical.propDecidable _) hex]
          simp).trans_eq (by simp)

/-! ### 5. Closed Witnesses -/

private theorem ciTail_lt_one (c : ℝ) (hc : c ≤ 256) :
    (c : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) < 1 := by
  have hexp : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 :=
    Real.exp_le_half_pow 18 (by norm_num)
  nlinarith [Real.exp_pos (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))]

-- W1a-1: Non-degenerate `m = 2` (`4` real slots) sub-Gaussian `< 1` witness for
-- `ciMulRescaleFailureGame` (`σ = 1 > 0`, `B = 5`, `q = 2 ^ 28 → q' = 2 ^ 17`).
private example :
    let signLaw : PMF (Fin 4 → ℤ) :=
      (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map
        fun ω i => if ω i then 1 else -1
    let x₁ : Fin 4 → ℝ := ![1, -2, 3, -1]
    let x₂ : Fin 4 → ℝ := ![2, 1, -1, 3]
    (ciMulRescaleFailureGame (m := 2) (2 ^ 28) (2 ^ 17) 1 28 2048 2048 (1 / 2)
      signLaw signLaw signLaw signLaw x₁ x₂).succProbability < 1 := by
  intro signLaw x₁ x₂
  have h := succProbability_ciMulRescaleFailureGame_le_of_subgaussian
    (m := 2) (q := 2 ^ 28) (q' := 2 ^ 17) (b := 1) (ℓ := 28)
    (B_s := 5) (B_ksk := 5) (B_e₁ := 5) (B_e₂ := 5)
    (Δ := 2048) (Δ_out := 2048) (ε_target := 1 / 2) (M₁ := 3) (M₂ := 3)
    (by decide) (by norm_num) (by norm_num)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1)
    1 1 1 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    x₁ x₂ (fun j => by fin_cases j <;> norm_num [x₁]) (fun j => by fin_cases j <;> norm_num [x₂])
    (by norm_num) (by norm_num)
  refine h.trans_lt ?_
  have hq : (2 ^ 28 : ℕ) ≠ 1 := by decide
  rw [ite_eq_left hq, ← NNReal.coe_lt_coe]
  have ht := ciTail_lt_one 124 (by norm_num)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity :
      0 ≤ 2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))]
  norm_num at ht ⊢
  linarith

-- W1a-2: Non-degenerate `m = 2` (`4` distinct real slots, nontrivial `r = 1` rotation)
-- sub-Gaussian `< 1` witness for `ciRotateFailureGame` (`σ = 1 > 0`, `B = 5`, `q = 2 ^ 28`).
private example :
    let signLaw : PMF (Fin 4 → ℤ) :=
      (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map
        fun ω i => if ω i then 1 else -1
    let x : Fin 4 → ℝ := ![1, -2, 3, -1]
    (ciRotateFailureGame (m := 2) (2 ^ 28) 1 28 1 16384 (3 / 4)
      signLaw signLaw signLaw x).succProbability < 1 := by
  intro signLaw x
  have h := succProbability_ciRotateFailureGame_le_of_subgaussian
    (m := 2) (q := 2 ^ 28) (b := 1) (ℓ := 28) (r := 1) (B_ksk := 5) (B_e := 5)
    (Δ := 16384) (ε_target := 3 / 4) (M := 3) (by decide) (by norm_num) signLaw
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1)
    1 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    x (fun j => by fin_cases j <;> norm_num [x]) (by norm_num) (by norm_num)
  refine h.trans_lt ?_
  rw [← NNReal.coe_lt_coe]
  have ht := ciTail_lt_one 116 (by norm_num)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity :
      0 ≤ 2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))]
  norm_num at ht ⊢
  linarith

-- W1a-3: Non-degenerate `m = 2` (complex slots with nonzero imaginary parts, extracting
-- `2 * (z j).re`) sub-Gaussian `< 1` witness for `stdToCIFailureGame` (`σ = 1 > 0`, `B = 5`).
private example :
    let signLaw : PMF (Fin 4 → ℤ) :=
      (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map
        fun ω i => if ω i then 1 else -1
    let errLaw : PMF (Negacyclic ℤ 8) :=
      (Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => if ω i then 1 else -1
    let z : Fin (2 ^ 3 / 2) → ℂ :=
      ![1 + Complex.I, -2 + 3 * Complex.I, 3 - Complex.I, -1 + 2 * Complex.I]
    (stdToCIFailureGame (m := 2) (2 ^ 28) 2048 (1 / 2) signLaw errLaw z).succProbability < 1 := by
  intro signLaw errLaw z
  have h := succProbability_stdToCIFailureGame_le_of_subgaussian
    (m := 2) (q := 2 ^ 28) (B_e := 5) (Δ := 2048) (ε_target := 1 / 2) (M := 3)
    (by norm_num) signLaw
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    z (fun j => by
      fin_cases j
      · simp [z]
      · simp [z]
        norm_num
      · simp [z]
      · simp [z])
    (by norm_num) (by norm_num)
  refine h.trans_lt ?_
  rw [← NNReal.coe_lt_coe]
  have ht := ciTail_lt_one 8 (by norm_num)
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity :
      0 ≤ 2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))]
  norm_num at ht ⊢
  linarith

-- W1b: Exact `= 1` shifted-error failure witnesses for all three games on nontrivial
-- `m = 2` coin-sampled `±1` laws (errors nonzero in `[-1, 1]`).
private example :
    let signLaw : PMF (Fin 4 → ℤ) :=
      (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map
        fun ω i => if ω i then 1 else -1
    let errLaw : PMF (Negacyclic ℤ 8) :=
      (Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => if ω i then 1 else -1
    let x₁ : Fin 4 → ℝ := ![1, -2, 3, -1]
    let x₂ : Fin 4 → ℝ := ![2, 1, -1, 3]
    let z : Fin (2 ^ 3 / 2) → ℂ :=
      ![1 + Complex.I, -2 + 3 * Complex.I, 3 - Complex.I, -1 + 2 * Complex.I]
    (ciMulRescaleFailureGame (m := 2) (2 ^ 28) (2 ^ 17) 1 28 2048 2048 (1 / 2)
      signLaw signLaw (signLaw.map (· + Pi.single (⟨0, by decide⟩ : Fin 4) 4096)) signLaw
      x₁ x₂).succProbability = 1 ∧
    (ciRotateFailureGame (m := 2) (2 ^ 28) 1 28 1 16384 (3 / 4)
      signLaw signLaw (signLaw.map (· + Pi.single (⟨0, by decide⟩ : Fin 4) 32768))
      x₁).succProbability = 1 ∧
    (stdToCIFailureGame (m := 2) (2 ^ 28) 2048 (1 / 2)
      signLaw (errLaw.map (· + (2048 : ℤ) • (1 : Negacyclic ℤ 8)))
      z).succProbability = 1 := by
  intro signLaw errLaw x₁ x₂ z
  have hs_supp : ∀ e ∈ signLaw.support, ∀ i : Fin 4, |e i| ≤ (1 : ℤ) := fun e he i => by
    supp_cases he [signLaw]
    simp only
    split_ifs <;> decide
  have he_supp : ∀ e ∈ errLaw.support, ∀ i : Fin 8, |e.coeffs i| ≤ (1 : ℤ) := fun e he i => by
    supp_cases he [errLaw]
    simp only
    split_ifs <;> decide
  refine ⟨?_, ?_, ?_⟩
  · exact succProbability_ciMulRescaleFailureGame_eq_one
      (m := 2) (q := 2 ^ 28) (q' := 2 ^ 17) (b := 1) (ℓ := 28)
      (B_s := 1) (B_ksk := 1) (B_e₁ := 1) (B_e₂ := 1)
      (Δ := 2048) (Δ_out := 2048) (ε_target := 1 / 2) (M₁ := 5) (M₂ := 3)
      (by decide) (by norm_num) (by norm_num)
      signLaw signLaw signLaw signLaw 4096 x₁ x₂ 0
      (fun _ => hs_supp) (fun _ => hs_supp) (fun _ => hs_supp) (fun _ => hs_supp)
      (fun j => by fin_cases j <;> norm_num [x₁]) (fun j => by fin_cases j <;> norm_num [x₂])
      (by norm_num) (by norm_num [x₁, x₂])
  · exact succProbability_ciRotateFailureGame_eq_one
      (m := 2) (q := 2 ^ 28) (b := 1) (ℓ := 28) (r := 1) (B_ksk := 1) (B_e := 1)
      (Δ := 16384) (ε_target := 3 / 4) (M := 5)
      (by decide) (by norm_num) signLaw signLaw signLaw 32768 x₁
      (fun j => by fin_cases j <;> norm_num [x₁]) hs_supp hs_supp (by norm_num) (by norm_num)
  · exact succProbability_stdToCIFailureGame_eq_one
      (m := 2) (q := 2 ^ 28) (B_e := 1) (Δ := 2048) (ε_target := 1 / 2) (M := 4)
      (by norm_num) signLaw errLaw 2048 z
      (fun j => by
        fin_cases j <;> simp [z]
        all_goals norm_num)
      he_supp (by norm_num) (by norm_num)

-- W2: Closed `m = 0` (`2 ^ 0 = 1` real slot) boundary witness exercising the `q = 1, ℓ = 0` guard
-- of `ciMulRescaleFailureGame` (with unbounded `PMF.pure 999` secret, key, and input error laws
-- bypassed at `q = 1`) and hypothesis-dischargeability only (`σ = 0`, not bound strength) for
-- `ciRotateFailureGame` and `stdToCIFailureGame` at `m = 0`.
private example :
    let zeroVec : PMF (Fin 1 → ℤ) := PMF.pure 0
    let bigVec : PMF (Fin 1 → ℤ) := PMF.pure fun _ => 999
    let zeroPoly : PMF (Negacyclic ℤ 2) :=
      (Probability.PMF.pi fun _ : Fin 2 => PMF.pure ()).map fun _ => Negacyclic.ofCoeffs fun _ => 0
    let zeroVecPi : PMF (Fin 1 → ℤ) :=
      (Probability.PMF.pi fun _ : Fin 1 => PMF.pure ()).map fun _ _ => 0
    (ciMulRescaleFailureGame (m := 0) 1 8 0 0 1 8 (1 / 2)
      bigVec bigVec bigVec bigVec ![0] ![0]).succProbability ≤ 0 ∧
    (ciRotateFailureGame (m := 0) (2 ^ 16) 1 16 1 16384 1
      zeroVec zeroVecPi zeroVecPi ![1]).succProbability ≤ 34 ∧
    (stdToCIFailureGame (m := 0) (2 ^ 16) 16 1
      zeroVec zeroPoly (fun _ => (1 : ℂ))).succProbability ≤ 4 := by
  intro zeroVec bigVec zeroPoly zeroVecPi
  refine ⟨?_, ?_, ?_⟩
  · simpa using succProbability_ciMulRescaleFailureGame_le
      (m := 0) (q := 1) (q' := 8) (b := 0) (ℓ := 0)
      (B_s := 0) (B_ksk := 0) (B_e₁ := 0) (B_e₂ := 0)
      (Δ := 1) (Δ_out := 8) (ε_target := 1 / 2) (M₁ := 0) (M₂ := 0)
      (by decide) (by norm_num) (by norm_num) bigVec bigVec bigVec bigVec ![0] ![0]
      (fun j => by
        fin_cases j
        simp)
      (fun j => by
        fin_cases j
        simp)
      (by norm_num) (by norm_num)
      (δ_s := 1) (δ_rlk := 1) (δ₁ := 1) (δ₂ := 1)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  · have h := succProbability_ciRotateFailureGame_le_of_subgaussian
      (m := 0) (q := 2 ^ 16) (b := 1) (ℓ := 16) (r := 1) (B_ksk := 0) (B_e := 0)
      (Δ := 16384) (ε_target := 1) (M := 1) (by decide) (by norm_num) zeroVec
      (fun _ => PMF.pure ()) (fun _ => 0) (fun _ => PMF.pure ()) (fun _ => 0) 0 0
      (fun _ => by simp [zero_pow])
      (fun _ => by simp [zero_pow])
      ![1] (fun j => by
        fin_cases j
        norm_num) (by norm_num) (by norm_num)
    exact h.trans_eq (by
      rw [← NNReal.coe_inj]
      push_cast
      simp [Real.exp_zero]
      norm_num)
  · have h := succProbability_stdToCIFailureGame_le_of_subgaussian
      (m := 0) (q := 2 ^ 16) (B_e := 0) (Δ := 16) (ε_target := 1) (M := 1)
      (by norm_num) zeroVec
      (fun _ => PMF.pure ()) (fun _ => 0) 0
      (fun _ => by simp [zero_pow])
      (fun _ => (1 : ℂ)) (fun _ => by norm_num) (by norm_num) (by norm_num)
    exact h.trans_eq (by
      rw [← NNReal.coe_inj]
      push_cast
      simp [Real.exp_zero]
      norm_num)

end Cslib.Crypto.RLWE.CKKS
