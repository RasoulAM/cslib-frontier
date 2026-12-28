/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MetaBootstrap
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Tails for META-BTS Bootstrapping

Probabilistic decoding-error game, generic union bound, sub-Gaussian `ℓ_∞` tail specialization, and
exact `= 1` mismatch theorem for the iterated `t`-step META-BTS CKKS bootstrapping pipeline
`ckksMetaBootstrap` of `CslibFrontier/Crypto/Computational/RLWE/CKKS/MetaBootstrap.lean`, reusing
`bootstrapKeysLaw` and `toOuterMeasure_bootstrapGame_bind_le` from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNoise.lean` verbatim (background:
[BaeCheonChoKimKim2022], [CheonHanKimKimSong2018], [CheonKimKimSong2017], [Vershynin2018],
[Hoeffding1963]):

1. **Decoding-error game (`ckksMetaBootstrapErrorGame`):** samples an integer secret
   `s_key ← secretLaw`, evaluation keys `keys ← bootstrapKeysLaw ...` (reused across all `t`
   refinement steps), a uniform input mask `a` modulo `q₀`, and an integer phase
   `v_in ← inPhaseLaw`; forms `ct_in := ⟨a, a * castPoly s_key + castPoly v_in⟩`; runs
   `ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in`; and returns `true` iff some
   slot `j : Fin (2 ^ m / 2)` exceeds `ε_target` relative to `z j` at scale `Δ_dec`.
2. **Trivial-slot, union-bound, and mismatch theorems
   (`succProbability_ckksMetaBootstrapErrorGame_zero`,
   `succProbability_ckksMetaBootstrapErrorGame_le`,
   `succProbability_ckksMetaBootstrapErrorGame_eq_one`):** proves exact failure probability `0` at
   `m = 0`, bounds failure probability via `toOuterMeasure_bootstrapGame_bind_le` and
   `decrypt_ckksMetaBootstrap_error_le` with `1 ≤ m →` and `t ≠ 0 →` guards (collapsing the upper
   bound to `0` at `m = 0`), and proves exact probability `1` whenever every supported sample has a
   target-slot mismatch exceeding the error envelope.
3. **Sub-Gaussian key errors (`succProbability_ckksMetaBootstrapErrorGame_le_of_subgaussian`):**
   specializes the union bound to independent sub-Gaussian coefficient laws via
   `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le` with no positivity assumption on
   variance proxies.

## Scope

* **Shared key sampling and no key duplication:** `ckksMetaBootstrap` applies the same sampled
  `BootstrapKeys` bundle across the initial bootstrap and every refinement step; key sampling and
  tail peeling reuse `bootstrapKeysLaw` and `toOuterMeasure_bootstrapGame_bind_le` verbatim.
* **Worst-case error propagation with probabilistic tails:** every key error is bounded entrywise
  in `ℓ_∞` and fed into the deterministic `decrypt_ckksMetaBootstrap_error_le` envelope, requiring
  no independence across reused keys. Variance-based central-limit analysis, RNS execution,
  computational security assumptions, and runtime claims are out of scope.
* **Guard structure:** `[NeZero q₀]` is required by `PMF.uniformOfFintype` in
  `ckksMetaBootstrapErrorGame`. The union-bound theorems guard all nontrivial algebraic,
  accuracy, and tail premises on `1 ≤ m →` (with `q₀ ∣ P.q ℓ_out` additionally guarded on
  `t ≠ 0 →`), and collapse their right-hand side to `0` at `m = 0`. In
  `succProbability_ckksMetaBootstrapErrorGame_eq_one`, the witness index `j₀ : Fin (2 ^ m / 2)`
  already implies `1 ≤ m`, so only `t ≠ 0 → q₀ ∣ P.q ℓ_out` is guarded.
* **Total-division convention:** sub-Gaussian tail bounds require no positivity hypothesis on the
  variance proxies `σ`; at `σ = 0`, Lean's division yields `-t ^ 2 / 0 = 0`, giving the trivial
  bound `2 * exp 0 = 2`.
* **Relation to sibling CKKS modules:**
  - `CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNoise.lean` defines `bootstrapKeysLaw`,
    proves `toOuterMeasure_bootstrapGame_bind_le`, and treats single-pass `ckksBootstrap`.
  - `CslibFrontier/Crypto/Computational/RLWE/CKKS/MetaBootstrap.lean` defines `ckksMetaBootstrap`
    and `ckksMetaBootstrapErr`, and proves `decrypt_ckksMetaBootstrap_error_le` and
    `ckksBootstrapErr_refine_lt`.
  - `CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledINDCPAD.lean` treats IND-CPA^D security
    for noise-flooded leveled CKKS circuits without bootstrapping.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapErrorGame`: probabilistic decoding-error game for
  iterated `t`-step META-BTS bootstrapping `ckksMetaBootstrap`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksMetaBootstrapErrorGame_zero`: exact `0` failure
  probability at `m = 0` (`0` complex slots).
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksMetaBootstrapErrorGame_le`: generic union bound on
  `ckksMetaBootstrapErrorGame` with `1 ≤ m →` and `t ≠ 0 →` guards.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksMetaBootstrapErrorGame_le_of_subgaussian`:
  exponential `ℓ_∞` tail bound under independent sub-Gaussian key-error coefficients.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksMetaBootstrapErrorGame_eq_one`: exact `= 1` failure
  probability under support bounds and a target-slot mismatch exceeding the error envelope.

## References

Background references only.

* [Youngjin Bae, Jung Hee Cheon, Wonhee Cho, Jaehyung Kim, and Taekyung Kim, *META-BTS:
  Bootstrapping Precision Beyond the Limit*, Proceedings of the 2022 ACM SIGSAC Conference on
  Computer and Communications Security (CCS 2022), pp. 223–234, ACM,
  2022][BaeCheonChoKimKim2022].
* [Jung Hee Cheon, Kyoohyung Han, Andrey Kim, Miran Kim, and Yongsoo Song, *Bootstrapping for
  Approximate Homomorphic Encryption*, Advances in Cryptology – EUROCRYPT 2018, pp. 360–384,
  Springer International Publishing, 2018][CheonHanKimKimSong2018].
* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017][CheonKimKimSong2017].
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open Cslib.ForMathlib.Polynomial.Chebyshev MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Decoding-Error Game -/

open Classical in
/-- Probabilistic decoding-error game for iterated `t`-step META-BTS CKKS bootstrapping: samples
integer secret `s_key`, evaluation keys `keys` from `bootstrapKeysLaw` (reused across all `t`
refinement steps), a uniform input mask `a` modulo `q₀`, and an integer input phase `v_in` from
`inPhaseLaw`; forms `ct_in := ⟨a, a * castPoly s_key + castPoly v_in⟩`; runs
`ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in`; and returns `true` iff some
slot `j : Fin (2 ^ m / 2)` has decryption error strictly above `ε_target` relative to `z j` at
scale `Δ_dec`. -/
@[expose] noncomputable def ckksMetaBootstrapErrorGame {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksC2s ksS2c : KeySwitchSpec)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (K : ℕ) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (M : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game := do
  let s_key ← secretLaw
  let keys ← bootstrapKeysLaw P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c s_key
    rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q₀) (2 ^ m))
  let v_in ← inPhaseLaw
  let ct_in : Ciphertext (2 ^ m) q₀ :=
    ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩
  let ct_out := ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep ct_in
  pure (decide (∃ j : Fin (2 ^ m / 2),
    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec
      (castPoly (q := P.q ℓ_out) s_key) ct_out j - z j‖))

/-! ### Trivial-Slot, Union-Bound, Sub-Gaussian, and Exact Mismatch Theorems -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `ckksMetaBootstrapErrorGame` has failure probability
exactly `0` unconditionally. -/
theorem succProbability_ckksMetaBootstrapErrorGame_zero (P : LeveledParams 0)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksC2s ksS2c : KeySwitchSpec)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rotC2sErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rotS2cErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (K : ℕ) (diags0 : BootstrapDiags 0) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (M : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags 0)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (ckksMetaBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw K diags0 c0 t M diagsStep cStep Δ_dec z
      ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [ckksMetaBootstrapErrorGame, Game.succProbability, hfalse, decide_false, pmf_norm,
    PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-- Generic union bound on `ckksMetaBootstrapErrorGame`: reuses
`toOuterMeasure_bootstrapGame_bind_le` and `decrypt_ckksMetaBootstrap_error_le`, guarding all
nontrivial premises on `1 ≤ m →` (and `q₀ ∣ P.q ℓ_out` additionally on `t ≠ 0 →`) and collapsing
the upper bound to `0` when `m = 0`. -/
theorem succProbability_ckksMetaBootstrapErrorGame_le {m b s r ℓ_out q₀ B_v K : ℕ} [NeZero q₀]
    (hBv : 1 ≤ m → 2 * B_v < q₀) (hK_pos : 1 ≤ m → 1 ≤ K)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : 1 ≤ m → P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (hdiv : 1 ≤ m → t ≠ 0 → q₀ ∣ P.q ℓ_out) (M B_cur : Fin t → ℕ)
    (diagsStep : Fin t → BootstrapDiags m) (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
    {B_range0 : ℝ} (B_rangeStep : Fin t → ℝ)
    {ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hΔ_msg : 1 ≤ m → 0 < Δ_msg) (hBr0 : 1 ≤ m → 0 < B_range0)
    (hK0 : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (hM : 1 ≤ m → ∀ k : Fin t, 1 ≤ M k) (hBcur : 1 ≤ m → ∀ k : Fin t, 2 * (M k * B_cur k) < q₀)
    (hBr : 1 ≤ m → ∀ k : Fin t, 0 < B_rangeStep k)
    (hKr : 1 ≤ m → ∀ k : Fin t,
      ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        B_rangeStep k)
    (hdS : 1 ≤ m → ∀ k : Fin t, ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
      ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k))
    (haS : 1 ≤ m → ∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
      |chebSum (cStep k) y -
        Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hBstep : 1 ≤ m → ∀ k : Fin t,
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
        (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
        (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
        ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : 1 ≤ m → (K : ℝ) * (B_v : ℝ) +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (hbudget : 1 ≤ m → E_msg / Δ_msg +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx / ((K : ℝ) * Δ_msg) ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (ℓ_out + r + b + s + 1 + 1) → ℝ≥0)
    (δ_rotC2s : Fin (2 ^ m / 2) → ℝ≥0) (δ_ck : ℝ≥0) (δ_rotS2c : Fin (2 ^ m / 2) → ℝ≥0)
    (hs : 1 ≤ m →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : 1 ≤ m → inPhaseLaw.toOuterMeasure {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)} ≤ δ_in)
    (hrlk : 1 ≤ m → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k)
    (hrotC2s : ∀ j, (rotC2sErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2s.noiseBound : ℤ)} ≤ δ_rotC2s j)
    (hck : 1 ≤ m → ckC2sErrLaw.toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2s.noiseBound : ℤ)} ≤ δ_ck)
    (hrotS2c : ∀ j, (rotS2cErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksS2c.noiseBound : ℤ)} ≤ δ_rotS2c j) :
    (ckksMetaBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw K diags0 c0 t M diagsStep cStep ((K : ℝ) * Δ_msg) z
      ε_target).succProbability ≤
      if 1 ≤ m then
        δ_s + δ_in +
          (∑ k : Fin (ℓ_out + r + b + s + 1 + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
          (∑ j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j) +
          (ksC2s.ℓ : ℝ≥0) * δ_ck +
          (∑ j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j)
      else 0 := by
  cases m with
  | zero =>
    simp only [show ¬ 1 ≤ 0 by decide, ↓reduceIte]
    exact (succProbability_ckksMetaBootstrapErrorGame_zero P b s r ℓ_out q₀ ksC2s ksS2c secretLaw
      rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw K diags0 c0 t M diagsStep cStep
      ((K : ℝ) * Δ_msg) z ε_target).le
  | succ m' =>
    have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
    simp only [hm, ↓reduceIte]
    change ((ckksMetaBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw
      rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw K diags0 c0 t M diagsStep cStep
      ((K : ℝ) * Δ_msg) z ε_target) true).toNNReal ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine toOuterMeasure_bootstrapGame_bind_le P (hq_c2s hm) (hq_s2c hm) secretLaw rlkErrLaw
      rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw _ {true} _ δ_s δ_in δ_rlk δ_rotC2s δ_ck
      δ_rotS2c (hs hm) (hin hm) (hrlk hm) hrotC2s (hck hm) hrotS2c
      (fun _ _ _ _ _ hrlk hrotC hckC hrotS => by
        simp only [ckksMetaBootstrap_congr_rlk P (fun k _ hk _ => hrlk k hk) hrotC hckC hrotS])
      fun s_key keys a v_in hkeys hv_ok => ?_
    obtain ⟨hv_in, hz⟩ := not_not.mp hv_ok
    have hno : ¬ ∃ j : Fin (2 ^ (m' + 1) / 2),
        ε_target < ‖decrypt (pow_ne_zero (m' + 1) two_ne_zero) ((K : ℝ) * Δ_msg)
          (castPoly (q := P.q ℓ_out) s_key)
          (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep
            ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩) j - z j‖ := fun ⟨j, hj⟩ =>
      not_le_of_gt hj ((decrypt_ckksMetaBootstrap_error_le (hBv hm) (hK_pos hm) P s_key keys hkeys
        diags0 c0 t (hdiv hm) M B_cur diagsStep cStep B_range0 B_rangeStep (hΔ_msg hm) (hBr0 hm)
        (hK0 hm) (hdiags0 hm) (happrox0 hm) _ v_in z hv_in
        (by simp only [Ciphertext.phase, add_sub_cancel_left]) (hM hm) (hBcur hm) (hBr hm) (hKr hm)
        (hdS hm) (haS hm) (hBstep hm) (hnowrap hm) j (hz j)).trans (hbudget hm))
    simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      hno, ↓reduceIte, le_rfl]

/-- Exponential decoding-failure bound for `ckksMetaBootstrapErrorGame` under independent
sub-Gaussian key-error coefficients via
`Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`.
Requires no positivity hypothesis on the variance proxies (under Lean's total-division convention,
`-t ^ 2 / 0 = 0`, giving `2 * exp 0 = 2`). Guards nontrivial premises on `1 ≤ m →` (and
`q₀ ∣ P.q ℓ_out` on `t ≠ 0 →`) and collapses the right-hand side to `0` at `m = 0`. -/
theorem succProbability_ckksMetaBootstrapErrorGame_le_of_subgaussian {m b s r ℓ_out q₀ B_v K : ℕ}
    [NeZero q₀] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hBv : 1 ≤ m → 2 * B_v < q₀) (hK_pos : 1 ≤ m → 1 ≤ K)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : 1 ≤ m → P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (val : Ω → ℤ) (μ_rlk : Fin (ℓ_out + r + b + s + 1 + 1) → Fin (2 ^ m) → PMF Ω)
    (μ_rotC2s : Fin (2 ^ m / 2) → Fin (2 ^ m) → PMF Ω) (μ_ck : Fin (2 ^ m) → PMF Ω)
    (μ_rotS2c : Fin (2 ^ m / 2) → Fin (2 ^ m) → PMF Ω)
    (σ_rlk σ_rotC2s σ_ck σ_rotS2c : ℝ≥0)
    (hsub_rlk : 1 ≤ m → ∀ k i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (hsub_rotC2s : ∀ j i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rotC2s ^ 2) (μ_rotC2s j i).toMeasure)
    (hsub_ck : 1 ≤ m → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ck ^ 2) (μ_ck i).toMeasure)
    (hsub_rotS2c : ∀ j i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rotS2c ^ 2) (μ_rotS2c j i).toMeasure)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (hdiv : 1 ≤ m → t ≠ 0 → q₀ ∣ P.q ℓ_out) (M B_cur : Fin t → ℕ)
    (diagsStep : Fin t → BootstrapDiags m) (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
    {B_range0 : ℝ} (B_rangeStep : Fin t → ℝ)
    {ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hΔ_msg : 1 ≤ m → 0 < Δ_msg) (hBr0 : 1 ≤ m → 0 < B_range0)
    (hK0 : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (hM : 1 ≤ m → ∀ k : Fin t, 1 ≤ M k) (hBcur : 1 ≤ m → ∀ k : Fin t, 2 * (M k * B_cur k) < q₀)
    (hBr : 1 ≤ m → ∀ k : Fin t, 0 < B_rangeStep k)
    (hKr : 1 ≤ m → ∀ k : Fin t,
      ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        B_rangeStep k)
    (hdS : 1 ≤ m → ∀ k : Fin t, ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
      ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k))
    (haS : 1 ≤ m → ∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
      |chebSum (cStep k) y -
        Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hBstep : 1 ≤ m → ∀ k : Fin t,
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
        (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
        (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
        ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : 1 ≤ m → (K : ℝ) * (B_v : ℝ) +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (hbudget : 1 ≤ m → E_msg / Δ_msg +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx / ((K : ℝ) * Δ_msg) ≤ ε_target)
    (δ_s δ_in : ℝ≥0)
    (hs : 1 ≤ m →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : 1 ≤ m → inPhaseLaw.toOuterMeasure {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)} ≤ δ_in) :
    (ckksMetaBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotC2s j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μ_ck).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotS2c j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      inPhaseLaw K diags0 c0 t M diagsStep cStep ((K : ℝ) * Δ_msg) z ε_target).succProbability ≤
      if 1 ≤ m then
        δ_s + δ_in +
          ((∑ k : Fin (ℓ_out + r + b + s + 1 + 1), P.ksLen k.val) * 2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
          ((2 ^ m / 2) * ksC2s.ℓ * 2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp
              (-((ksC2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rotC2s : ℝ) ^ 2))) +
          (ksC2s.ℓ * 2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp
              (-((ksC2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ck : ℝ) ^ 2))) +
          ((2 ^ m / 2) * ksS2c.ℓ * 2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp
              (-((ksS2c.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rotS2c : ℝ) ^ 2)))
      else 0 := by
  refine (succProbability_ckksMetaBootstrapErrorGame_le hBv hK_pos P hq_c2s hq_s2c secretLaw _ _ _ _
    inPhaseLaw diags0 c0 t hdiv M B_cur diagsStep cStep B_rangeStep hΔ_msg hBr0 hK0 hdiags0 happrox0
    hM hBcur hBr hKr hdS haS hBstep z hnowrap hbudget δ_s δ_in _ _ _ _ hs hin
    (fun hm k => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rlk k) σ_rlk _ (hsub_rlk hm k))
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rotC2s j) σ_rotC2s _ (hsub_rotC2s j))
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val μ_ck σ_ck _ (hsub_ck hm))
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rotS2c j) σ_rotS2c _
      (hsub_rotS2c j))).trans_eq ?_
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
  · simp only [hm, ↓reduceIte]

/-- Exact `= 1` decoding-failure bound for `ckksMetaBootstrapErrorGame`: when the secret,
input-phase, and key-error laws are supported within the bounds of
`decrypt_ckksMetaBootstrap_error_le` for an encoded vector `z_actual`, and some slot `j₀` satisfies
`ε_target + (E_msg / Δ_msg + E_final / (K * Δ_msg)) < ‖z_actual j₀ - z j₀‖`, every supported
sample fails at slot `j₀`, so `succProbability = 1`. (Existence of `j₀` implies `1 ≤ m`.) -/
theorem succProbability_ckksMetaBootstrapErrorGame_eq_one {m b s r ℓ_out q₀ B_v K : ℕ} [NeZero q₀]
    (hBv : 2 * B_v < q₀) (hK_pos : 1 ≤ K)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (hdiv : t ≠ 0 → q₀ ∣ P.q ℓ_out) (M B_cur : Fin t → ℕ)
    (diagsStep : Fin t → BootstrapDiags m) (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ)
    {B_range0 : ℝ} (B_rangeStep : Fin t → ℝ)
    {ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hΔ_msg : 0 < Δ_msg) (hBr0 : 0 < B_range0)
    (hK0 : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (hM : ∀ k : Fin t, 1 ≤ M k) (hBcur : ∀ k : Fin t, 2 * (M k * B_cur k) < q₀)
    (hBr : ∀ k : Fin t, 0 < B_rangeStep k)
    (hKr : ∀ k : Fin t,
      ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        B_rangeStep k)
    (hdS : ∀ k : Fin t, ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
      ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k))
    (haS : ∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
      |chebSum (cStep k) y -
        Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hBstep : ∀ k : Fin t,
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
        (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
        (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
        ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ))
    (z_actual z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : (K : ℝ) * (B_v : ℝ) +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j₀ : Fin (2 ^ m / 2))
    (hmismatch : ε_target + (E_msg / Δ_msg +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx / ((K : ℝ) * Δ_msg)) < ‖z_actual j₀ - z j₀‖)
    (hs_supp : ∀ s_key ∈ secretLaw.support, ∀ i : Fin (2 ^ m), |s_key.coeffs i| ≤ P.secretBound)
    (hin_supp : ∀ v_in ∈ inPhaseLaw.support,
      (∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z_actual j‖ ≤ E_msg))
    (hrlk_supp : ∀ k e, e ∈ (rlkErrLaw k).support → ∀ i, |e.coeffs i| ≤ P.kskBound)
    (hrotC2s_supp : ∀ j e, e ∈ (rotC2sErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hck_supp : ∀ e ∈ ckC2sErrLaw.support, ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hrotS2c_supp : ∀ j e, e ∈ (rotS2cErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksS2c.noiseBound) :
    (ckksMetaBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw K diags0 c0 t M diagsStep cStep ((K : ℝ) * Δ_msg) z
      ε_target).succProbability = 1 := by
  exact succProbability_bootstrapGame_eq_one P hq_c2s hq_s2c secretLaw rlkErrLaw rotC2sErrLaw
    ckC2sErrLaw rotS2cErrLaw inPhaseLaw
    {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z_actual j‖ ≤ E_msg)}
    _ hs_supp (fun _ hv => not_not.mpr (hin_supp _ hv))
    hrlk_supp hrotC2s_supp hck_supp hrotS2c_supp
    (fun _ _ _ _ _ hrlk hrotC hckC hrotS => by
      simp only [ckksMetaBootstrap_congr_rlk P (fun k _ hk _ => hrlk k hk) hrotC hckC hrotS])
    fun s_key keys a v_in hkeys hv_ok => by
      obtain ⟨hv_in, hz⟩ := not_not.mp hv_ok
      have hph : (⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩ :
          Ciphertext (2 ^ m) q₀).phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in := by
        simp only [Ciphertext.phase]
        ring
      have herr := decrypt_ckksMetaBootstrap_error_le hBv hK_pos P s_key keys hkeys diags0 c0 t
        hdiv M B_cur diagsStep cStep B_range0 B_rangeStep hΔ_msg hBr0 hK0 hdiags0 happrox0 _ v_in
        z_actual hv_in hph hM hBcur hBr hKr hdS haS hBstep hnowrap j₀ (hz j₀)
      set w := decrypt (pow_ne_zero m two_ne_zero) ((K : ℝ) * Δ_msg)
        (castPoly (q := P.q ℓ_out) s_key)
        (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep
          ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩) j₀
      have htri : ‖z_actual j₀ - z j₀‖ ≤ ‖w - z_actual j₀‖ + ‖w - z j₀‖ := by
        rw [norm_sub_rev w (z_actual j₀)]
        exact norm_sub_le_norm_sub_add_norm_sub (z_actual j₀) w (z j₀)
      have hex : ∃ j : Fin (2 ^ m / 2),
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) ((K : ℝ) * Δ_msg)
            (castPoly (q := P.q ℓ_out) s_key)
            (ckksMetaBootstrap P keys K diags0 c0 t M diagsStep cStep
              ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩) j - z j‖ :=
        ⟨j₀, by linarith⟩
      simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
        decide_eq_false_iff_not, hex, not_true_eq_false, ↓reduceIte, le_rfl]

/-! ### Concrete `< 1`, `= 1`, and Boundary Witnesses -/

private def rademacherVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def rademacherPolyLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => rademacherVal (ω i)

private theorem abs_coeffs_rademacherPolyLaw {p : Negacyclic ℤ (2 ^ 2)}
    (hp : p ∈ rademacherPolyLaw.support) (i : Fin (2 ^ 2)) : |p.coeffs i| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [rademacherVal]
  cases ω i <;> decide

private noncomputable def metaNoiseParams : LeveledParams 2 where
  q | 0 => 2 ^ 180 | n + 1 => 2 ^ (500 + 180 * n)
  q_pos j := by cases j <;> positivity
  Δ | 0 => (2 : ℝ) ^ 40 | _ + 1 => (2 : ℝ) ^ 180
  Δ_pos j := by cases j <;> positivity
  scale_step k := by
    cases k with
    | zero =>
      dsimp only
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ two_ne_zero), ← pow_add, ← pow_add]
    | succ n =>
      dsimp only
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ two_ne_zero), ← pow_add, ← pow_add]
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
  b := 1
  ksLen | 0 => 180 | n + 1 => 500 + 180 * n
  q_le_gadget j := by cases j <;> exact le_of_eq (congrArg (2 ^ ·) (mul_one _).symm)
  kskBound := 20
  secretBound := 1
  freshBound := 4

private noncomputable def metaNoiseCoeffs : Fin (2 ^ (2 + 0)) → ℝ :=
  let α := Real.pi / (2 : ℝ) ^ 17
  let β := -Real.pi / (2 : ℝ) ^ 21
  ![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]

open Polynomial.Chebyshev in
private theorem metaNoise_cheb_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum metaNoiseCoeffs y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 20)| ≤ 1 / (2 : ℝ) ^ 60 := by
  let θ := (Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21
  have hθ_bd : |θ| ≤ 1 / (2 : ℝ) ^ 14 := by
    have ⟨hy1, hy2⟩ := abs_le.mp hy
    dsimp only [θ]
    exact abs_le.mpr ⟨by nlinarith [Real.pi_pos, Real.pi_lt_four],
      by nlinarith [Real.pi_pos, Real.pi_lt_four]⟩
  have hval : chebSum metaNoiseCoeffs y = 1 - θ ^ 2 / 2 := by
    change ∑ i : Fin 4, metaNoiseCoeffs i * (T ℝ (i.val : ℤ)).eval y = _
    simp only [Fin.sum_univ_four, metaNoiseCoeffs, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, T_zero, T_one, T_two, θ, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      zero_mul, add_zero]
    ring
  rw [show (2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 20 = θ by
      simp only [θ, Nat.cast_pow, Nat.cast_ofNat]
      ring,
    hval, abs_sub_comm]
  exact (Real.cos_bound (hθ_bd.trans (by norm_num))).trans
    (show |θ| ^ 4 * (5 / 96) ≤ 1 / (2 : ℝ) ^ 60 by
      linarith only [pow_le_pow_left₀ (abs_nonneg θ) hθ_bd 4])

private theorem meta_pow_div_pow_eq (a k d : ℕ) (ha : 0 < a) :
    ((a ^ k : ℕ) : ℝ) / ((a ^ (k + d) : ℕ) : ℝ) = 1 / (a : ℝ) ^ d := by
  have hne : ((a ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pow_add, Nat.cast_mul, div_mul_eq_div_div, div_self hne, Nat.cast_pow]

private theorem meta_q_le_gadget (P : LeveledParams 2) (hb : P.b = 1) (k : ℕ) :
    P.q k ≤ 2 ^ (P.ksLen k * 1) := hb ▸ P.q_le_gadget k

private theorem meta_mulRescale_eq (P : LeveledParams 2) {ℓ : ℕ} {D x : ℝ}
    (hΔ : P.Δ (ℓ + 1) = D) (hb : P.b = 1) (hksk : P.kskBound = 20) (hsec : P.secretBound = 1) :
    mulRescaleErr P ℓ 1 1 x x = ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) *
      (2 * D * x + x * x + 4 * (P.ksLen (ℓ + 1) : ℝ) * 4 * 20) + 10 := by
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, hΔ, hb, hksk, hsec,
    Nat.reducePow, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem meta_baby_step (P : LeveledParams 2) {ℓ : ℕ} {D e : ℝ}
    (hD_lo : (2 : ℝ) ^ 180 ≤ D) (hb : P.b = 1) (hksk : P.kskBound = 20) (hsec : P.secretBound = 1)
    (hΔ : P.Δ (ℓ + 1) = D) (hq : (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) = 1 / D)
    (hBk : (P.ksLen (ℓ + 1) : ℝ) ≤ 6000) (hlo : 32 ≤ e) (hhi : e ≤ (2 : ℝ) ^ 123) :
    32 ≤ max (1 / 2) (dropErr P ℓ 1 e) + 2 * mulRescaleErr P ℓ 1 1 e e ∧
      max (1 / 2) (dropErr P ℓ 1 e) + 2 * mulRescaleErr P ℓ 1 1 e e ≤ 8 * e := by
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  have hdrop : e ≤ dropErr P ℓ 1 e ∧ dropErr P ℓ 1 e ≤ 2 * e := by
    simp only [dropErr, rescaleNoise, rescaleNoiseOfBound, hq, hΔ, hsec,
      Nat.reducePow, Nat.cast_one, Nat.cast_ofNat, one_div_mul_eq_div]
    norm_num
    exact ⟨sub_le_iff_le_add.mp ((le_div_iff₀ hD_pos).mpr (by nlinarith only [hlo, hD_pos])),
      le_sub_iff_add_le.mp ((div_le_iff₀ hD_pos).mpr (by nlinarith only [hD_lo, hlo, hhi]))⟩
  have hmul : 0 ≤ mulRescaleErr P ℓ 1 1 e e ∧ mulRescaleErr P ℓ 1 1 e e ≤ 3 * e := by
    rw [meta_mulRescale_eq P hΔ hb hksk hsec, hq, one_div_mul_eq_div]
    exact ⟨by positivity,
      le_sub_iff_add_le.mp ((div_le_iff₀ hD_pos).mpr (by nlinarith only [hD_lo, hlo, hhi, hBk]))⟩
  exact ⟨by linarith only [hdrop.1.trans (le_max_right (1 / 2) _), hmul.1, hlo],
    by linarith only [max_le (by linarith only [hlo] : (1 / 2 : ℝ) ≤ 2 * e) hdrop.2, hmul.2]⟩

private theorem metaNoise_da_le (P : LeveledParams 2) {D x0 : ℝ}
    (hD_lo : (2 : ℝ) ^ 180 ≤ D) (hD_hi : D ≤ (2 : ℝ) ^ 181)
    (hb : P.b = 1) (hksk : P.kskBound = 20) (hsec : P.secretBound = 1)
    (hΔs : ∀ k, P.Δ (k + 1) = D) (hqrat : ∀ k, (P.q (k + 1) : ℝ) / (P.q (k + 2) : ℝ) = 1 / D)
    (hq0 : (P.q 0 : ℝ) / (P.q 1 : ℝ) ≤ 1 / (2 : ℝ) ^ 320)
    (hlens : ∀ k ≤ 22, P.ksLen (k + 1) ≤ 6000)
    (hx0_lo : (2 : ℝ) ^ 120 ≤ x0) (hx0_hi : x0 ≤ (2 : ℝ) ^ 128) :
    doubleAngleErr P 20 0 x0 ≤ (2 : ℝ) ^ 31 := by
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  have hda19 : doubleAngleErr P 19 1 x0 ≤ (2 : ℝ) ^ 167 := by
    refine ((doubleAngleErr_le_pow_mul P (α := 257 / 64) (E_max := (2 : ℝ) ^ 170) (by norm_num)
      19 1 (by linarith only [hx0_lo]) (by linarith only [hx0_hi]) fun k hk x h1 h2 => ?_).trans
      (mul_le_mul_of_nonneg_left hx0_hi (by positivity))).trans (by norm_num)
    rw [show 1 + k = k + 1 by omega, meta_mulRescale_eq P (hΔs (k + 1)) hb hksk hsec,
      show k + 1 + 1 = k + 2 by omega, hqrat k, one_div_mul_eq_div]
    have hklen : (P.ksLen (k + 2) : ℝ) ≤ 6000 := by exact_mod_cast hlens (k + 1) (by omega)
    have hlo' : x * D ≤ 2 * D * x + x * x + 4 * (P.ksLen (k + 2) : ℝ) * 4 * 20 := by
      nlinarith only [hD_pos, hx0_lo, h1, Nat.cast_nonneg (α := ℝ) (P.ksLen (k + 2))]
    have hhi' : 2 * D * x + x * x + 4 * (P.ksLen (k + 2) : ℝ) * 4 * 20 ≤
        ((257 / 64 * x - 41 / 2) / 2) * D := by nlinarith only [hD_lo, hx0_lo, h1, h2, hklen]
    exact ⟨by linarith only [hx0_lo, h1, (le_div_iff₀ hD_pos).mpr hlo'],
      by linarith only [(div_le_iff₀ hD_pos).mpr hhi']⟩
  set y := doubleAngleErr P 19 1 x0
  have hy0 := doubleAngleErr_nonneg P 19 1 ((by norm_num : (0 : ℝ) ≤ 2 ^ 120).trans hx0_lo)
  change 2 * mulRescaleErr P 0 1 1 y y + 1 / 2 ≤ (2 : ℝ) ^ 31
  rw [meta_mulRescale_eq P (hΔs 0) hb hksk hsec]
  have h1 := (mul_assoc (2 : ℝ) D y ▸ mul_le_mul_of_nonneg_left
    (mul_le_mul hD_hi hda19 hy0 (by positivity)) (by norm_num)).trans_eq
    (by rw [← mul_assoc, ← pow_succ', ← pow_add, ← pow_add] : _ = (2 : ℝ) ^ 320 * 2 ^ 29)
  have h2 := (mul_self_le_mul_self hy0 hda19).trans_eq
    (by rw [← pow_add, ← pow_add] : _ = (2 : ℝ) ^ 320 * 2 ^ 14)
  have h3 : 4 * (P.ksLen 1 : ℝ) * 4 * 20 ≤ (2 : ℝ) ^ 320 :=
    (by linarith only [show (P.ksLen 1 : ℝ) ≤ 6000 by exact_mod_cast hlens 0 (by decide)] :
      _ ≤ (2 : ℝ) ^ 21).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  linarith only [(mul_le_mul hq0 ((add_le_add (add_le_add h1 h2) h3).trans_eq
    (by rw [mul_add, mul_add, mul_one] : _ = (2 : ℝ) ^ 320 * (2 ^ 29 + 2 ^ 14 + 1)))
    (by positivity) (by positivity)).trans_eq
    (by rw [← mul_assoc, one_div_mul_cancel (pow_ne_zero _ two_ne_zero), one_mul])]

private theorem metaNoise_x0_bounds (P : LeveledParams 2) {D E : ℝ}
    (hD_lo : (2 : ℝ) ^ 180 ≤ D) (hD_hi : D ≤ (2 : ℝ) ^ 181)
    (hb : P.b = 1) (hksk : P.kskBound = 20) (hsec : P.secretBound = 1)
    (hΔs : ∀ k, P.Δ (k + 1) = D) (hqrat : ∀ k, (P.q (k + 1) : ℝ) / (P.q (k + 2) : ℝ) = 1 / D)
    (hlens : ∀ k ≤ 22, P.ksLen (k + 1) ≤ 6000) (hE_lo : 32 ≤ E) (hE_hi : E ≤ (2 : ℝ) ^ 120) :
    (2 : ℝ) ^ 120 ≤ ckksChebBSGSErr P 2 0 20 E metaNoiseCoeffs + P.Δ 20 * (1 / (2 : ℝ) ^ 60) ∧
      ckksChebBSGSErr P 2 0 20 E metaNoiseCoeffs + P.Δ 20 * (1 / (2 : ℝ) ^ 60) ≤ (2 : ℝ) ^ 128 := by
  have hE1 := meta_baby_step P hD_lo hb hksk hsec (hΔs 22) (hqrat 21)
    (by exact_mod_cast hlens 22 (by decide)) hE_lo (by linarith only [hE_hi])
  have hE2 := meta_baby_step P hD_lo hb hksk hsec (hΔs 21) (hqrat 20)
    (by exact_mod_cast hlens 21 (by decide)) hE1.1 (by linarith only [hE1.2, hE_hi])
  have hE2_bd : 0 ≤ babyTableErr P E 2 21 ∧ babyTableErr P E 2 21 ≤ (2 : ℝ) ^ 126 := by
    simp only [babyTableErr, max_eq_right (by linarith only [hE_lo] : (1 / 2 : ℝ) ≤ E)]
    exact ⟨by linarith only [hE2.1], by linarith only [hE2.2, hE1.2, hE_hi]⟩
  have hcsum : ∑ i : Fin 4, |metaNoiseCoeffs i| ≤ 3 := by
    have hpi : 0 < Real.pi ∧ Real.pi < 4 := ⟨Real.pi_pos, Real.pi_lt_four⟩
    simp only [Fin.sum_univ_four, metaNoiseCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, abs_zero, add_zero]
    rw [abs_of_pos (by nlinarith), abs_of_pos (by nlinarith), abs_of_neg (by nlinarith)]
    nlinarith
  refine ⟨le_add_of_nonneg_of_le (ckksChebBSGSErr_pos P 2 0 20 E metaNoiseCoeffs).le
    (hΔs 19 ▸ by linarith only [hD_lo]), ?_⟩
  simp only [ckksChebBSGSErr, bsgsRecErr, Fin.cast_eq_self, linCombErr, rescaleNoise,
    rescaleNoiseOfBound, hqrat 19, hΔs 20, hΔs 19, hsec, Nat.reducePow, Nat.cast_one,
    Nat.cast_ofNat, Fin.sum_univ_four] at hcsum ⊢
  norm_num at hE2_bd hD_lo hD_hi ⊢
  field_simp [(lt_of_lt_of_le (by positivity) hD_lo).ne']
  nlinarith only [mul_le_mul_of_nonneg_right hcsum hE2_bd.1, hE2_bd.2, hD_lo, hD_hi]

private theorem metaNoise_err_lt (P : LeveledParams 2) {D : ℝ} (hD_lo : (2 : ℝ) ^ 180 ≤ D)
    (hD_hi : D ≤ (2 : ℝ) ^ 181) (hb : P.b = 1) (hksk : P.kskBound = 20) (hsec : P.secretBound = 1)
    (hΔ0_lo : (2 : ℝ) ^ 40 ≤ P.Δ 0) (hΔ0_hi : P.Δ 0 ≤ (2 : ℝ) ^ 42) (hΔs : ∀ k, P.Δ (k + 1) = D)
    (hqrat : ∀ k, (P.q (k + 1) : ℝ) / (P.q (k + 2) : ℝ) = 1 / D)
    (hq0 : (P.q 0 : ℝ) / (P.q 1 : ℝ) ≤ 1 / (2 : ℝ) ^ 320)
    (hlen0 : P.ksLen 0 ≤ 1000) (hlens : ∀ k ≤ 22, P.ksLen (k + 1) ≤ 6000) :
    ckksBootstrapErr P 2 0 20 0 (2 ^ 80) (2 ^ 75) ⟨1, P.ksLen 23, 20⟩ ⟨1, P.ksLen 0, 20⟩
      metaNoiseCoeffs ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60) < (2 : ℝ) ^ 73 := by
  simp only [ckksBootstrapErr, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv,
    Nat.cast_one, Nat.cast_ofNat, one_mul]
  set E : ℝ := 2 * (2 * 10 * (4 * (2 : ℝ) ^ 82) +
    (|P.Δ 23 / (4 * (2 : ℝ) ^ 82)| * 2 + 2 * 10) * (4 * (P.ksLen 23 : ℝ) * 4 * 1 * 20)) +
    4 * (P.ksLen 23 : ℝ) * 4 * 1 * 20
  have ⟨hx0_lo, hx0_hi⟩ := metaNoise_x0_bounds P hD_lo hD_hi hb hksk hsec hΔs hqrat hlens (E := E)
    (by dsimp only [E]
        nlinarith only [abs_nonneg (P.Δ 23 / (4 * 2 ^ 82)), Nat.cast_nonneg (α := ℝ) (P.ksLen 23)])
    (by dsimp only [E]
        rw [hΔs 22, abs_of_pos (div_pos (lt_of_lt_of_le (by positivity) hD_lo) (by positivity))]
        nlinarith only [hD_hi, show (P.ksLen 23 : ℝ) ≤ 6000 by exact_mod_cast hlens 22 (by decide)])
  have hda20 := metaNoise_da_le P hD_lo hD_hi hb hksk hsec hΔs hqrat hq0 hlens hx0_lo hx0_hi
  have hsc_pos : 0 < ((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi) / P.Δ 0 := by positivity
  have hsc_le : ((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi) / P.Δ 0 ≤ (2 : ℝ) ^ 40 / 6 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num at hΔ0_lo ⊢
    nlinarith only [Real.pi_gt_three, hΔ0_lo]
  rw [abs_of_pos (div_pos (div_pos (by positivity) Real.two_pi_pos) (P.Δ_pos 0))]
  norm_num at hsc_pos hsc_le hda20 hΔ0_hi ⊢
  nlinarith only [hsc_pos.le, hsc_le, hda20, hΔ0_hi, Real.pi_pos, Real.pi_lt_four,
    doubleAngleErr_nonneg P 20 0 ((by norm_num : (0 : ℝ) ≤ 2 ^ 120).trans hx0_lo),
    show (P.ksLen 0 : ℝ) ≤ 1000 by exact_mod_cast hlen0]

private noncomputable def metaWitDiags (Δc Δs : ℝ) : BootstrapDiags 2 :=
  ⟨fun hi k => encode (by decide) Δc fun j => (slotToCoeffMat 2 hi).conjTranspose j (j + k),
   fun hi k => encode (by decide) Δs fun j => slotToCoeffMat 2 hi j (j + k)⟩

private theorem validBootstrapDiags_metaWit (Δc Δs : ℝ) :
    ValidBootstrapDiags Δc Δs 10 10 (metaWitDiags Δc Δs) :=
  ⟨fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) Δc _ _).trans (by norm_num),
   fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) Δs _ _).trans (by norm_num)⟩

private theorem metaInPhase_supp {z : Fin (2 ^ 2 / 2) → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1)
    {v_in : Negacyclic ℤ (2 ^ 2)}
    (hv : v_in ∈ (rademacherPolyLaw.map
      (encode (m := 2) (by decide) ((2 : ℝ) ^ 74) z + ·)).support) :
    (∀ i : Fin (2 ^ 2), |v_in.coeffs i| ≤ (2 ^ 75 : ℕ)) ∧
    ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) v_in j - (((2 : ℝ) ^ 74 : ℝ) : ℂ) * z j‖ ≤ 6 :=
  inPhase_encode_add_supp (by decide) (by positivity)
    (fun _ he i => abs_coeffs_rademacherPolyLaw he i) hz (by norm_num) (by norm_num) hv

private theorem metaNoise_tail_lt_one (P : LeveledParams 2) (ksC2s ksS2c : KeySwitchSpec)
    (hks : P.kskBound = 20) (hc : ksC2s.noiseBound = 20) (hs : ksS2c.noiseBound = 20)
    (hcl : ksC2s.ℓ ≤ 6000) (hsl : ksS2c.ℓ ≤ 6000) (hlens : ∀ k : Fin 24, P.ksLen k.val ≤ 6000) :
    ((0 : ℝ≥0) + 0 +
      ((∑ k : Fin 24, P.ksLen k.val) * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      ((2 ^ 2 / 2) * ksC2s.ℓ * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((ksC2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      (ksC2s.ℓ * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((ksC2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      ((2 ^ 2 / 2) * ksS2c.ℓ * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((ksS2c.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))))
      < 1 := by
  have hsumR : (∑ k : Fin 24, (P.ksLen k.val : ℝ)) ≤ 24 * 6000 := by
    have h : ∑ k : Fin 24, P.ksLen k.val ≤ 24 * 6000 :=
      (Finset.sum_le_card_nsmul Finset.univ (fun k : Fin 24 => P.ksLen k.val) 6000
        fun k _ => hlens k).trans_eq (by simp)
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
  have hclR : (ksC2s.ℓ : ℝ) ≤ 6000 := by exact_mod_cast hcl
  have hslR : (ksS2c.ℓ : ℝ) ≤ 6000 := by exact_mod_cast hsl
  have hexp : Real.exp (-(441 / 2)) ≤ (1 / 2 : ℝ) ^ 220 := Real.exp_le_half_pow 220 (by norm_num)
  rw [← NNReal.coe_lt_coe]
  push_cast
  simp only [hks, hc, hs, Nat.cast_ofNat, zero_add,
    Real.coe_toNNReal _ (mul_nonneg zero_le_two (Real.exp_nonneg _))]
  norm_num at hexp ⊢
  nlinarith only [hsumR, hclR, hslR, hexp, (Real.exp_pos (-(441 / 2))).le]

private theorem metaNoiseParams_err_lt :
    ckksBootstrapErr metaNoiseParams 2 0 20 0 (2 ^ 80) (2 ^ 75)
      ⟨1, metaNoiseParams.ksLen 23, 20⟩ ⟨1, metaNoiseParams.ksLen 0, 20⟩
      metaNoiseCoeffs ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60) < (2 : ℝ) ^ 73 :=
  metaNoise_err_lt metaNoiseParams le_rfl (by norm_num) rfl rfl rfl le_rfl
    (by
      change (2 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 42
      norm_num)
    (fun _ => rfl)
    (fun k => by
      change ((2 ^ (500 + 180 * k) : ℕ) : ℝ) / ((2 ^ (500 + 180 * (k + 1)) : ℕ) : ℝ) =
        1 / (2 : ℝ) ^ 180
      rw [show 500 + 180 * (k + 1) = (500 + 180 * k) + 180 by omega]
      exact meta_pow_div_pow_eq 2 (500 + 180 * k) 180 (by decide))
    (by
      rw [show metaNoiseParams.q 0 = 2 ^ 180 from rfl,
        show metaNoiseParams.q 1 = 2 ^ (180 + 320) from congrArg (2 ^ ·) (by decide)]
      exact (meta_pow_div_pow_eq 2 180 320 (by decide)).le)
    (by decide)
    (fun k hk => by
      change 500 + 180 * k ≤ 6000
      omega)

-- W1a: Non-degenerate `m = 2, t = 1` META-BTS witness (`b = 2, s = 0, r = 20, ℓ_out = 0`,
-- `q₀ = 2 ^ 80 ∣ 2 ^ 180 = P.q 0`, `K = 1, M = fun _ => 4, B_cur = fun _ => 2 ^ 73`, uniform
-- masks, fair `±1` coin key and input errors with `σ = 1`, `P.kskBound = 20`), proving both
-- `succProbability < 1` (via `Real.exp_le_half_pow`) and strict error-bound drop `E_1 < E_0`.
private example :
    let P := metaNoiseParams
    let q₀ : ℕ := 2 ^ 80
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 23, 20⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 20⟩
    let Δ_c2s := P.Δ 23 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)
    let diags0 := metaWitDiags Δ_c2s ((1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0)
    let diags1 := metaWitDiags Δ_c2s ((1 / (4 : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0)
    let z : Fin (2 ^ 2 / 2) → ℂ := ![(1 : ℂ), -1]
    let inPhaseLaw := rademacherPolyLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 74) z + ·)
    let E0 := ckksBootstrapErr P 2 0 20 0 q₀ (2 ^ 75) ksC2s ksS2c metaNoiseCoeffs
      ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60)
    let E1 := ckksMetaBootstrapErr P 2 0 20 0 q₀ (2 ^ 75) 1 ksC2s ksS2c metaNoiseCoeffs
      ((2 : ℝ) ^ 82) 1 (fun _ => 4) (fun _ => 2 ^ 73) (fun _ => metaNoiseCoeffs)
      (fun _ => (2 : ℝ) ^ 82) 10 10 (1 / (2 : ℝ) ^ 60)
    E1 < E0 ∧
      (ckksMetaBootstrapErrorGame P 2 0 20 0 q₀ ksC2s ksS2c rademacherPolyLaw
        (fun _ => rademacherPolyLaw) (fun _ => rademacherPolyLaw) rademacherPolyLaw
        (fun _ => rademacherPolyLaw) inPhaseLaw 1 diags0 metaNoiseCoeffs 1 (fun _ => 4)
        (fun _ => diags1) (fun _ => metaNoiseCoeffs) ((1 : ℝ) * (2 : ℝ) ^ 74) z
        (3 / 4)).succProbability < 1 := by
  intro P q₀ ksC2s ksS2c Δ_c2s diags0 diags1 z inPhaseLaw E0 E1
  have hE0_lt : E0 < (2 : ℝ) ^ 73 := metaNoiseParams_err_lt
  have hE1_lt_E0 : E1 < E0 := by
    simpa only [E0, E1, ckksMetaBootstrapErr, Nat.cast_one, Nat.cast_ofNat] using
      ckksBootstrapErr_refine_lt (m := 2) (b := 2) (s := 0) (r := 20) (ℓ_out := 0) (q₀ := q₀)
        (B_v := 2 ^ 75) (K := 1) (M := 4) (B_cur := 2 ^ 73) (by decide) (by positivity)
        (by decide) (by decide) P ksC2s ksS2c metaNoiseCoeffs (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
  have hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  let u := PMF.uniformOfFintype Bool
  have hbd := succProbability_ckksMetaBootstrapErrorGame_le_of_subgaussian (m := 2) (b := 2)
    (s := 0) (r := 20) (ℓ_out := 0) (q₀ := q₀) (B_v := 2 ^ 75) (K := 1)
    (fun _ => by norm_num [q₀]) (fun _ => le_rfl) P (ksC2s := ksC2s) (ksS2c := ksS2c)
    (fun _ => meta_q_le_gadget P rfl 23) (fun _ => meta_q_le_gadget P rfl 0)
    rademacherPolyLaw inPhaseLaw rademacherVal
    (fun _ _ => u) (fun _ _ => u) (fun _ => u) (fun _ _ => u) 1 1 1 1
    (fun _ _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) diags0 metaNoiseCoeffs
    1 (fun _ _ => Nat.pow_dvd_pow 2 (by decide)) (fun _ => 4) (fun _ => 2 ^ 73) (fun _ => diags1)
    (fun _ => metaNoiseCoeffs) (fun _ => (2 : ℝ) ^ 82) (fun _ => by positivity)
    (fun _ => by positivity) (fun _ => by norm_num [P, metaNoiseParams, q₀])
    (fun _ => by simpa only [Nat.reduceAdd, Nat.cast_one] using validBootstrapDiags_metaWit _ _)
    (fun _ => metaNoise_cheb_approx) (fun _ _ => by decide) (fun _ _ => by norm_num [q₀])
    (fun _ _ => by positivity) (fun _ _ => by norm_num [P, metaNoiseParams, q₀])
    (fun _ _ => by simpa only [Nat.cast_ofNat] using validBootstrapDiags_metaWit _ _)
    (fun _ _ => metaNoise_cheb_approx)
    (fun _ k => by
      fin_cases k
      simpa only [ckksMetaBootstrapErr, Fin.val_zero, E0, q₀, Nat.cast_one, Nat.cast_pow,
        Nat.cast_ofNat] using hE0_lt.le)
    z (fun _ => by
      rw [show P.q 0 = 2 ^ 180 from rfl, Nat.cast_one]
      change (1 : ℝ) * ((2 ^ 75 : ℕ) : ℝ) + E1 < ((2 ^ 180 : ℕ) : ℝ) / 2
      linarith only [hE1_lt_E0, hE0_lt, show (1 : ℝ) * ((2 ^ 75 : ℕ) : ℝ) + (2 : ℝ) ^ 73 <
        ((2 ^ 180 : ℕ) : ℝ) / 2 by norm_num])
    (ε_target := 3 / 4) (fun _ => by
      simp only [Nat.cast_one, one_mul]
      change (6 : ℝ) / 2 ^ 74 + E1 / 2 ^ 74 ≤ 3 / 4
      linarith only [hE1_lt_E0, hE0_lt, show (6 : ℝ) / 2 ^ 74 + (2 : ℝ) ^ 73 / 2 ^ 74 ≤ 3 / 4
        by norm_num]) 0 0
    (fun _ => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr fun i => abs_coeffs_rademacherPolyLaw hp i).le)
    (fun _ => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr (metaInPhase_supp (fun j => by fin_cases j <;> simp [z]) hp)).le)
  simp only [show ((Probability.PMF.pi fun _ : Fin (2 ^ 2) => u).map
      fun ω => Negacyclic.ofCoeffs fun i => rademacherVal (ω i)) = rademacherPolyLaw from rfl,
    show 1 ≤ 2 by decide, ↓reduceIte, Nat.cast_one] at hbd
  exact ⟨hE1_lt_E0, lt_of_le_of_lt hbd (metaNoise_tail_lt_one P ksC2s ksS2c rfl rfl rfl
    (by decide) (by decide) fun k => by
      cases hk : k.val with
      | zero => simp [P, metaNoiseParams]
      | succ n =>
        have := k.isLt
        change 500 + 180 * n ≤ 6000
        omega)⟩

-- W1b: Exact `= 1` mismatch witness at `m = 2, t = 1` (`z_actual = ![1, -1]`, target
-- `z = ![3, -1]`, `ε_target = 3 / 4`), via `succProbability_ckksMetaBootstrapErrorGame_eq_one`.
private example :
    let P := metaNoiseParams
    let q₀ : ℕ := 2 ^ 80
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 23, 20⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 20⟩
    let Δ_c2s := P.Δ 23 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)
    let diags0 := metaWitDiags Δ_c2s ((1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0)
    let diags1 := metaWitDiags Δ_c2s ((1 / (4 : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0)
    let z_actual : Fin (2 ^ 2 / 2) → ℂ := ![(1 : ℂ), -1]
    let z : Fin (2 ^ 2 / 2) → ℂ := ![(3 : ℂ), -1]
    let inPhaseLaw :=
      rademacherPolyLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 74) z_actual + ·)
    (ckksMetaBootstrapErrorGame P 2 0 20 0 q₀ ksC2s ksS2c rademacherPolyLaw
      (fun _ => rademacherPolyLaw) (fun _ => rademacherPolyLaw) rademacherPolyLaw
      (fun _ => rademacherPolyLaw) inPhaseLaw 1 diags0 metaNoiseCoeffs 1 (fun _ => 4)
      (fun _ => diags1) (fun _ => metaNoiseCoeffs) ((1 : ℝ) * (2 : ℝ) ^ 74) z
      (3 / 4)).succProbability = 1 := by
  intro P q₀ ksC2s ksS2c Δ_c2s diags0 diags1 z_actual z inPhaseLaw
  have hE0_lt := metaNoiseParams_err_lt
  have hE1_lt_E0 := ckksBootstrapErr_refine_lt (m := 2) (b := 2) (s := 0) (r := 20) (ℓ_out := 0)
    (q₀ := q₀) (B_v := 2 ^ 75) (K := 1) (M := 4) (B_cur := 2 ^ 73) (by decide) (by positivity)
    (by decide) (by decide) P ksC2s ksS2c metaNoiseCoeffs (B_range := (2 : ℝ) ^ 82)
    (ε_c2s := 10) (ε_s2c := 10) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
  have hnorm : ‖z_actual ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ = 2 := by
    change ‖(1 : ℂ) - 3‖ = 2
    rw [show (1 : ℂ) - 3 = -(2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]
  simpa only [Nat.cast_one] using
    succProbability_ckksMetaBootstrapErrorGame_eq_one (m := 2) (b := 2) (s := 0) (r := 20)
    (ℓ_out := 0) (q₀ := q₀) (B_v := 2 ^ 75) (K := 1) (by norm_num [q₀]) le_rfl P
    (ksC2s := ksC2s) (ksS2c := ksS2c) (meta_q_le_gadget P rfl 23) (meta_q_le_gadget P rfl 0)
    rademacherPolyLaw (fun _ => rademacherPolyLaw)
    (fun _ => rademacherPolyLaw) rademacherPolyLaw (fun _ => rademacherPolyLaw) inPhaseLaw
    diags0 metaNoiseCoeffs 1 (fun _ => Nat.pow_dvd_pow 2 (by decide)) (fun _ => 4) (fun _ => 2 ^ 73)
    (fun _ => diags1) (fun _ => metaNoiseCoeffs) (B_range0 := (2 : ℝ) ^ 82) (fun _ => (2 : ℝ) ^ 82)
    (ε_c2s := 10) (ε_s2c := 10) (ε_approx := 1 / (2 : ℝ) ^ 60) (Δ_msg := (2 : ℝ) ^ 74)
    (E_msg := 6) (ε_target := 3 / 4) (by positivity) (by positivity)
    (by norm_num [P, metaNoiseParams, q₀])
    (by simpa only [Nat.reduceAdd, Nat.cast_one] using validBootstrapDiags_metaWit _ _)
    metaNoise_cheb_approx (fun _ => by decide) (fun _ => by norm_num [q₀]) (fun _ => by positivity)
    (fun _ => by norm_num [P, metaNoiseParams, q₀])
    (by
      intro _
      simpa only [Nat.cast_ofNat] using validBootstrapDiags_metaWit _ _)
    (fun _ => metaNoise_cheb_approx)
    (fun k => by
      fin_cases k
      simpa only [ckksMetaBootstrapErr, Fin.val_zero, q₀, Nat.cast_one, Nat.cast_pow,
        Nat.cast_ofNat] using hE0_lt.le)
    z_actual z
    (by
      have hq : (1 : ℝ) * ((2 ^ 75 : ℕ) : ℝ) + (2 : ℝ) ^ 73 < ((2 ^ 180 : ℕ) : ℝ) / 2 := by
        norm_num
      simp only [ckksMetaBootstrapErr, Nat.cast_one, show P.q 0 = 2 ^ 180 from rfl]
      linarith only [hE1_lt_E0, hE0_lt, hq])
    ⟨0, by decide⟩
    (by
      have hm : (3 / 4 : ℝ) + ((6 : ℝ) / 2 ^ 74 + (2 : ℝ) ^ 73 / (1 * 2 ^ 74)) < 2 := by norm_num
      simp only [ckksMetaBootstrapErr, Nat.cast_one, hnorm]
      linarith only [hE1_lt_E0, hE0_lt, hm])
    (fun _ hp i => abs_coeffs_rademacherPolyLaw hp i)
    (fun _ hv => metaInPhase_supp (fun j => by fin_cases j <;> simp [z_actual]) hv)
    (fun _ _ hp i => (abs_coeffs_rademacherPolyLaw hp i).trans (by decide))
    (fun _ _ hp i => (abs_coeffs_rademacherPolyLaw hp i).trans (by norm_num))
    (fun _ hp i => (abs_coeffs_rademacherPolyLaw hp i).trans (by norm_num))
    (fun _ _ hp i => (abs_coeffs_rademacherPolyLaw hp i).trans (by norm_num))

private noncomputable def metaOddParams : LeveledParams 2 where
  q | 0 => 3 ^ 115 | n + 1 => 3 ^ (317 + 114 * n)
  q_pos j := by cases j <;> positivity
  Δ | 0 => (3 : ℝ) ^ 26 | _ + 1 => (3 : ℝ) ^ 114
  Δ_pos j := by cases j <;> positivity
  scale_step k := by
    cases k with
    | zero =>
      dsimp only
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ (by norm_num)), ← pow_add, ← pow_add]
    | succ n =>
      dsimp only
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ (by norm_num)), ← pow_add, ← pow_add]
      exact congrArg ((3 : ℝ) ^ ·) (by omega)
  b := 1
  ksLen | 0 => 2 * 115 | n + 1 => 2 * (317 + 114 * n)
  q_le_gadget j := by
    cases j with
    | zero => exact (Nat.pow_le_pow_left (by decide : 3 ≤ 4) 115).trans_eq (by norm_num)
    | succ n =>
      change 3 ^ (317 + 114 * n) ≤ 2 ^ (2 * (317 + 114 * n) * 1)
      rw [mul_one, pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
  kskBound := 20
  secretBound := 1
  freshBound := 4

-- W2: Closed boundary checks for `m = 0` (`succProbability = 0` and guarded union bound with
-- `δ_* = 1`, `t = 1`, and `¬ (2 ∣ 3)`) and `t = 0, m = 2` (using odd-modulus `metaOddParams`
-- with `¬ (2 ^ 80 ∣ 3 ^ 115)`, proving the `t ≠ 0 →` guard on `hdiv` is live).
private example :
    let P0 : LeveledParams 0 :=
      ⟨fun _ => 3, fun _ => by decide, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       1, fun _ => 2, fun _ => by decide, 0, 0, 0⟩
    let ks : KeySwitchSpec := ⟨0, 0, 0⟩
    let μ0 : PMF (Negacyclic ℤ (2 ^ 0)) := PMF.pure 0
    let d0 : BootstrapDiags 0 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (1 + 1)) → ℝ := fun _ => 0
    let dS0 : Fin 1 → BootstrapDiags 0 := fun _ => d0
    let cS0 : Fin 1 → Fin (2 ^ (1 + 1)) → ℝ := fun _ => c0
    let z0 : Fin (2 ^ 0 / 2) → ℂ := Fin.elim0
    ¬ (2 ∣ P0.q 0) ∧
    (ckksMetaBootstrapErrorGame P0 1 1 20 0 2 ks ks μ0 (fun _ => μ0) (fun _ => μ0) μ0
      (fun _ => μ0) μ0 0 d0 c0 1 (fun _ => 0) dS0 cS0 0 z0 0).succProbability = 0 ∧
    (ckksMetaBootstrapErrorGame P0 1 1 20 0 2 ks ks μ0 (fun _ => μ0) (fun _ => μ0) μ0
      (fun _ => μ0) μ0 0 d0 c0 1 (fun _ => 0) dS0 cS0 0 z0 0).succProbability ≤ 0 := by
  intro P0 ks μ0 d0 c0 dS0 cS0 z0
  have hab : ∀ {p : Prop}, 1 ≤ 0 → p := fun h => absurd h (by decide)
  refine ⟨by decide, succProbability_ckksMetaBootstrapErrorGame_zero P0 1 1 20 0 2 ks ks μ0
    (fun _ => μ0) (fun _ => μ0) μ0 (fun _ => μ0) μ0 0 d0 c0 1 (fun _ => 0) dS0 cS0 0 z0 0, ?_⟩
  simpa only [Nat.cast_zero, zero_mul, show ¬ 1 ≤ 0 by decide, ↓reduceIte] using
    succProbability_ckksMetaBootstrapErrorGame_le (m := 0) (b := 1) (s := 1) (r := 20) (ℓ_out := 0)
      (q₀ := 2) (B_v := 0) (K := 0) hab hab P0 hab hab μ0 (fun _ => μ0) (fun _ => μ0) μ0
      (fun _ => μ0) μ0 d0 c0 1 hab (fun _ => 0) (fun _ => 0) dS0 cS0 (B_range0 := 0) (fun _ => 0)
      (ε_c2s := 0) (ε_s2c := 0) (ε_approx := 0) (Δ_msg := 0) (E_msg := 0) (ε_target := 0)
      hab hab hab hab hab hab hab hab hab hab hab hab z0 hab hab 1 1 (fun _ => 1) (fun _ => 1) 1
      (fun _ => 1) hab hab hab (fun j => Fin.elim0 j) hab (fun j => Fin.elim0 j)

private theorem metaOddParams_err_lt :
    ckksBootstrapErr metaOddParams 2 0 20 0 (2 ^ 80) (2 ^ 75)
      ⟨1, metaOddParams.ksLen 23, 20⟩ ⟨1, metaOddParams.ksLen 0, 20⟩
      metaNoiseCoeffs ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60) < (2 : ℝ) ^ 73 :=
  metaNoise_err_lt metaOddParams (D := (3 : ℝ) ^ 114)
    (by exact_mod_cast (show (2 ^ 90) ^ 2 ≤ (3 ^ 57) ^ 2 from Nat.pow_le_pow_left (by decide) 2))
    (by norm_num) rfl rfl rfl
    (by norm_num [metaOddParams]) (by norm_num [metaOddParams]) (fun _ => rfl)
    (fun k => by
      change ((3 ^ (317 + 114 * k) : ℕ) : ℝ) / ((3 ^ (317 + 114 * (k + 1)) : ℕ) : ℝ) =
        1 / (3 : ℝ) ^ 114
      rw [show 317 + 114 * (k + 1) = (317 + 114 * k) + 114 by omega]
      exact meta_pow_div_pow_eq 3 (317 + 114 * k) 114 (by decide))
    (by
      rw [show metaOddParams.q 0 = 3 ^ 115 from rfl,
        show metaOddParams.q 1 = 3 ^ (115 + 202) from congrArg (3 ^ ·) (by decide)]
      refine (meta_pow_div_pow_eq 3 115 202 (by decide)).le.trans ?_
      exact one_div_le_one_div_of_le (by positivity) (by
        simpa only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using
          (Nat.cast_le (α := ℝ)).mpr (Nat.pow_le_pow_left (by decide : 2 ^ 160 ≤ 3 ^ 101) 2)))
    (by decide) (fun k hk => by
      change 2 * (317 + 114 * k) ≤ 6000
      omega)

private example :
    let P := metaOddParams
    let q₀ : ℕ := 2 ^ 80
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 23, 20⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 20⟩
    let diags0 := metaWitDiags (P.Δ 23 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82))
      ((1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0)
    let z : Fin (2 ^ 2 / 2) → ℂ := ![(1 : ℂ), -1]
    let inPhaseLaw := rademacherPolyLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 74) z + ·)
    ¬ (q₀ ∣ P.q 0) ∧
      (ckksMetaBootstrapErrorGame P 2 0 20 0 q₀ ksC2s ksS2c rademacherPolyLaw
        (fun _ => rademacherPolyLaw) (fun _ => rademacherPolyLaw) rademacherPolyLaw
        (fun _ => rademacherPolyLaw) inPhaseLaw 1 diags0 metaNoiseCoeffs 0 Fin.elim0 Fin.elim0
        Fin.elim0 ((1 : ℝ) * (2 : ℝ) ^ 74) z (3 / 4)).succProbability < 1 := by
  intro P q₀ ksC2s ksS2c diags0 z inPhaseLaw
  have hndiv : ¬ (q₀ ∣ P.q 0) := fun h => absurd
    (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (dvd_trans (dvd_pow_self 2 (by decide)) h)) (by decide)
  have hE0_lt := metaOddParams_err_lt
  have hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  let u := PMF.uniformOfFintype Bool
  have hbd := succProbability_ckksMetaBootstrapErrorGame_le_of_subgaussian (m := 2) (b := 2)
    (s := 0) (r := 20) (ℓ_out := 0) (q₀ := q₀) (B_v := 2 ^ 75) (K := 1)
    (fun _ => by norm_num [q₀]) (fun _ => le_rfl) P (ksC2s := ksC2s) (ksS2c := ksS2c)
    (fun _ => meta_q_le_gadget P rfl 23) (fun _ => meta_q_le_gadget P rfl 0)
    rademacherPolyLaw inPhaseLaw rademacherVal
    (fun _ _ => u) (fun _ _ => u) (fun _ => u) (fun _ _ => u) 1 1 1 1
    (fun _ _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) diags0 metaNoiseCoeffs
    0 (fun _ h => absurd rfl h) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (B_range0 := (2 : ℝ) ^ 82)
    Fin.elim0 (ε_c2s := 10) (ε_s2c := 10) (ε_approx := 1 / (2 : ℝ) ^ 60) (Δ_msg := (2 : ℝ) ^ 74)
    (E_msg := 6) (ε_target := 3 / 4)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by norm_num [P, metaOddParams, q₀])
    (fun _ => by simpa only [Nat.reduceAdd, Nat.cast_one] using validBootstrapDiags_metaWit _ _)
    (fun _ => metaNoise_cheb_approx) (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k)
    (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k)
    (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k) z
    (fun _ => by
      simp only [ckksMetaBootstrapErr, Nat.cast_one, show P.q 0 = 3 ^ 115 from rfl]
      linarith only [hE0_lt, show (1 : ℝ) * ((2 ^ 75 : ℕ) : ℝ) + (2 : ℝ) ^ 73 <
        ((3 ^ 115 : ℕ) : ℝ) / 2 by norm_num])
    (fun _ => by
      simp only [ckksMetaBootstrapErr, Nat.cast_one, one_mul]
      linarith only [hE0_lt, show (6 : ℝ) / 2 ^ 74 + (2 : ℝ) ^ 73 / 2 ^ 74 ≤ 3 / 4
        by norm_num]) 0 0
    (fun _ => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr fun i => abs_coeffs_rademacherPolyLaw hp i).le)
    (fun _ => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr (metaInPhase_supp (fun j => by fin_cases j <;> simp [z]) hp)).le)
  simp only [show ((Probability.PMF.pi fun _ : Fin (2 ^ 2) => u).map
      fun ω => Negacyclic.ofCoeffs fun i => rademacherVal (ω i)) = rademacherPolyLaw from rfl,
    show 1 ≤ 2 by decide, ↓reduceIte, Nat.cast_one] at hbd
  exact ⟨hndiv, lt_of_le_of_lt hbd (metaNoise_tail_lt_one P ksC2s ksS2c rfl rfl rfl
    (by decide) (by decide) fun k => by
      cases hk : k.val with
      | zero => simp [P, metaOddParams]
      | succ n =>
        have := k.isLt
        change 2 * (317 + 114 * n) ≤ 6000
        omega)⟩

end Cslib.Crypto.RLWE.CKKS
