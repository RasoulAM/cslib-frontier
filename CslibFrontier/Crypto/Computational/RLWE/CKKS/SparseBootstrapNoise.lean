/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SparseBootstrap
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Tails for Sparse-Secret CKKS Bootstrapping

Probabilistic key-sampling law, decoding-error game, generic union bound, sub-Gaussian `ℓ_∞` tail
specialization, and exact `= 1` mismatch theorem for the sparse-secret-encapsulated CKKS
bootstrapping pipeline `ckksSparseBootstrap` of
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SparseBootstrap.lean`, reusing `bootstrapKeysLaw`,
`toOuterMeasure_bootstrapGame_bind_le`, `succProbability_bootstrapGame_eq_one`, and
`inPhase_encode_add_supp` from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNoise.lean` verbatim (background:
[BossuatMouchetTroncosoPastorizaHubaux2021], [CheonHanKimKimSong2018], [CheonKimKimSong2017],
[Hoeffding1963], [Vershynin2018]):

1. **Encapsulation key law and peeling (`sparseEncapKeysLaw`,
   `toOuterMeasure_sparseEncapKeysLaw_bind_le`):** samples `d2s` (`s_dense → s_sparse` at `q₀`) and
   `s2d` (`s_sparse → s_dense` at `Q`) independently via `kskLaw`, returning the named-field
   structure `SparseEncapKeys`, and peels both gadget key-switching tails by reusing
   `Cslib.Crypto.RLWE.toOuterMeasure_kskLaw_bind_le`.
2. **Decoding-error game (`ckksSparseBootstrapErrorGame`):** samples `s_dense ← sDenseLaw`,
   `s_sparse ← sSparseLaw`, `ek ← sparseEncapKeysLaw ...`, `keys ← bootstrapKeysLaw ...`, uniform
   mask `a` modulo `q₀`, and integer phase `v_in ← inPhaseLaw`; forms
   `ct_in := ⟨a, a * castPoly s_dense + castPoly v_in⟩`; runs `ckksSparseBootstrap`; and returns
   `true` iff some slot `j : Fin (2 ^ m / 2)` exceeds `ε_target` relative to `z j` at scale
   `Δ_dec`.
3. **Trivial-slot, union-bound, sub-Gaussian, and exact mismatch theorems**
   (`succProbability_ckksSparseBootstrapErrorGame_zero`,
   `succProbability_ckksSparseBootstrapErrorGame_le`,
   `succProbability_ckksSparseBootstrapErrorGame_le_of_subgaussian`,
   `succProbability_ckksSparseBootstrapErrorGame_eq_one`): proves exact probability `0` at `m = 0`,
   bounds failure probability via `toOuterMeasure_sparseEncapKeysLaw_bind_le`,
   `toOuterMeasure_bootstrapGame_bind_le`, and `decrypt_ckksSparseBootstrap_error_le` with
   `1 ≤ m →` guards (collapsing to `0` at `m = 0`), specializes to independent sub-Gaussian
   coefficient laws via `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`, and proves
   exact probability `1` when a target slot deviates beyond the error envelope on the supports.

## Scope

* **Shared key sampling and no duplication:** `sparseEncapKeysLaw` outputs `SparseEncapKeys`
  directly and peels via `toOuterMeasure_kskLaw_bind_le`; the inner bootstrapping keys reuse
  `bootstrapKeysLaw`, `toOuterMeasure_bootstrapGame_bind_le`, and
  `succProbability_bootstrapGame_eq_one` verbatim.
* **Input phase law:** `ckksSparseBootstrapErrorGame` takes
  `inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m))` (matching `BootstrapNoise.lean` and
  `MetaBootstrapNoise.lean`); callers with an encoding and fresh error law pass
  `inErrLaw.map (encode ... Δ z + ·)`, as exercised in `W1a` and `W1b`.
* **Worst-case error propagation with probabilistic tails:** every key error is bounded entrywise
  in `ℓ_∞`, `s_sparse` is bounded in `ℓ₁` by `h_sp`, and the deterministic
  `decrypt_ckksSparseBootstrap_error_le` envelope is used with no independence assumption across
  reused keys. Variance-based central-limit analysis, RNS execution, circular/computational
  security, and runtime certificates are out of scope.
* **Guard structure:** `[NeZero q₀]` is required by `PMF.uniformOfFintype` in
  `ckksSparseBootstrapErrorGame` (and `[NeZero q₀] [NeZero Q]` in `sparseEncapKeysLaw`). The
  union-bound theorems retain `[NeZero q₀]` (since `hBv` is guarded on `1 ≤ m →`), guard all
  nontrivial algebraic, accuracy, and tail premises on `1 ≤ m →` (omitting `1 ≤ m →` before
  `∀ j : Fin (2 ^ m / 2)` since `Fin 0` is empty), and collapse their RHS to `0` at `m = 0`. In
  `succProbability_ckksSparseBootstrapErrorGame_eq_one`, the witness index `j₀ : Fin (2 ^ m / 2)`
  implies `1 ≤ m`, unconditional `hBv` derives `NeZero q₀`, and `hin_supp` requires embedding
  accuracy only at `j₀` (while the upper-bound theorems retain all-slot accuracy).
* **Total-division convention:** sub-Gaussian tail bounds impose no positivity hypothesis on the
  variance proxies `σ`; at `σ = 0`, Lean's division yields `-t ^ 2 / 0 = 0`, reducing each
  per-coordinate tail to the trivial bound `2 * exp 0 = 2`.
* Both `sparseEncapKeysLaw` and `ckksSparseBootstrapErrorGame` are `noncomputable` with no
  `PMF.pure false` short-circuits.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.sparseEncapKeysLaw`: sampling distribution of `SparseEncapKeys` via
  `kskLaw` for `d2s` (`q₀`) and `s2d` (`Q`).
* `Cslib.Crypto.RLWE.CKKS.ckksSparseBootstrapErrorGame`: probabilistic decoding-error game for
  sparse-secret-encapsulated CKKS bootstrapping `ckksSparseBootstrap`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_sparseEncapKeysLaw_bind_le`: tail-peeling union bound
  for `sparseEncapKeysLaw` yielding `ValidSparseEncapKeys`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSparseBootstrapErrorGame_zero`: exact `0` failure
  probability at `m = 0` (`0` complex slots).
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSparseBootstrapErrorGame_le`: generic union bound on
  `ckksSparseBootstrapErrorGame` guarded on `1 ≤ m →`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSparseBootstrapErrorGame_le_of_subgaussian`:
  exponential `ℓ_∞` tail bound under independent sub-Gaussian key-error coefficients.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSparseBootstrapErrorGame_eq_one`: exact `= 1`
  failure probability under support bounds and a target-slot mismatch exceeding the error
  envelope.

## References

Background references only.

* [J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, and J.-P. Hubaux, *Efficient Bootstrapping
  for Approximate Homomorphic Encryption with Non-sparse
  Keys*][BossuatMouchetTroncosoPastorizaHubaux2021], EUROCRYPT 2021, LNCS 12696, pp. 587–617,
  Springer, 2021.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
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

/-! ### 1. Encapsulation Key Sampling Law and Decoding-Error Game -/

/-- Sampling distribution of `SparseEncapKeys m q₀ Q ksD2s ksS2d`: draws `d2s` switching
`s_dense → s_sparse` at `q₀` and `s2d` switching `s_sparse → s_dense` at `Q` independently via
`kskLaw` with uniform masks and integer errors reduced modulo each modulus. -/
@[expose] noncomputable def sparseEncapKeysLaw {m q₀ Q : ℕ} [NeZero q₀] [NeZero Q]
    (ksD2s ksS2d : KeySwitchSpec) (s_dense s_sparse : Negacyclic ℤ (2 ^ m))
    (d2sErrLaw s2dErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (SparseEncapKeys m q₀ Q ksD2s ksS2d) := do
  let d2s ← kskLaw ksD2s.ℓ ksD2s.b (d2sErrLaw.map (castPoly (q := q₀)))
    (castPoly (q := q₀) s_sparse) (castPoly (q := q₀) s_dense)
  let s2d ← kskLaw ksS2d.ℓ ksS2d.b (s2dErrLaw.map (castPoly (q := Q)))
    (castPoly (q := Q) s_dense) (castPoly (q := Q) s_sparse)
  pure ⟨d2s, s2d⟩

/-- Generic tail-peeling union bound for `sparseEncapKeysLaw`: reuses
`Cslib.Crypto.RLWE.toOuterMeasure_kskLaw_bind_le` for both `d2s` and `s2d` to deliver
`ValidSparseEncapKeys h_sp s_dense s_sparse ek` to any continuation `cont`. -/
theorem toOuterMeasure_sparseEncapKeysLaw_bind_le {β : Type*} {m q₀ Q h_sp : ℕ}
    [NeZero q₀] [NeZero Q] {ksD2s ksS2d : KeySwitchSpec}
    (s_dense s_sparse : Negacyclic ℤ (2 ^ m))
    (hs_sp : ∑ l : Fin (2 ^ m), |s_sparse.coeffs l| ≤ h_sp)
    (hq₀_g : q₀ ≤ 2 ^ (ksD2s.ℓ * ksD2s.b)) (hQ_g : Q ≤ 2 ^ (ksS2d.ℓ * ksS2d.b))
    (d2sErrLaw s2dErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    {δ_d2s δ_s2d errRest : ℝ≥0}
    (hd2s : d2sErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ksD2s.noiseBound : ℤ)} ≤ δ_d2s)
    (hs2d : s2dErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ksS2d.noiseBound : ℤ)} ≤ δ_s2d)
    (ev : Set β) (cont : SparseEncapKeys m q₀ Q ksD2s ksS2d → PMF β)
    (hgood : ∀ ek, ValidSparseEncapKeys h_sp s_dense s_sparse ek →
      (cont ek).toOuterMeasure ev ≤ errRest) :
    (sparseEncapKeysLaw ksD2s ksS2d s_dense s_sparse d2sErrLaw s2dErrLaw |>.bind
      cont).toOuterMeasure ev ≤
      ((ksD2s.ℓ : ℝ≥0) * δ_d2s + (ksS2d.ℓ : ℝ≥0) * δ_s2d + errRest : ℝ≥0) := by
  simp only [sparseEncapKeysLaw, pmf_norm]
  rw [show (ksD2s.ℓ : ℝ≥0) * δ_d2s + (ksS2d.ℓ : ℝ≥0) * δ_s2d + errRest =
      (ksD2s.ℓ : ℝ≥0) * δ_d2s + ((ksS2d.ℓ : ℝ≥0) * δ_s2d + errRest) by abel]
  refine toOuterMeasure_kskLaw_bind_le d2sErrLaw _ _ hd2s ev _ fun d2s h1 => ?_
  refine toOuterMeasure_kskLaw_bind_le s2dErrLaw _ _ hs2d ev _ fun s2d h2 => ?_
  exact hgood ⟨d2s, s2d⟩ ⟨hs_sp, hq₀_g, h1, hQ_g, h2⟩

open Classical in
/-- Probabilistic decoding-error game for sparse-secret-encapsulated CKKS bootstrapping: samples
`s_dense`, `s_sparse`, encapsulation keys `ek ← sparseEncapKeysLaw`, bootstrapping keys
`keys ← bootstrapKeysLaw`, a uniform input mask `a` modulo `q₀`, and an integer phase `v_in`;
forms `ct_in := ⟨a, a * castPoly s_dense + castPoly v_in⟩`; runs `ckksSparseBootstrap`; and
returns `true` iff some slot `j : Fin (2 ^ m / 2)` exceeds `ε_target` relative to `z j` at scale
`Δ_dec`. -/
@[expose] noncomputable def ckksSparseBootstrapErrorGame {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec)
    (sDenseLaw sSparseLaw d2sErrLaw s2dErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game :=
  letI : NeZero (P.q (ℓ_out + r + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
  do
    let s_dense ← sDenseLaw
    let s_sparse ← sSparseLaw
    let ek ← sparseEncapKeysLaw ksD2s ksS2d s_dense s_sparse d2sErrLaw s2dErrLaw
    let keys ← bootstrapKeysLaw P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c s_dense
      rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q₀) (2 ^ m))
    let v_in ← inPhaseLaw
    let ct_in : Ciphertext (2 ^ m) q₀ :=
      ⟨a, a * castPoly (q := q₀) s_dense + castPoly (q := q₀) v_in⟩
    let ct_out := ckksSparseBootstrap P ek keys diags c ct_in
    pure (decide (∃ j : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec
        (castPoly (q := P.q ℓ_out) s_dense) ct_out j - z j‖))

/-! ### 2. Trivial-Slot, Union-Bound, Sub-Gaussian, and Exact Mismatch Theorems -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `ckksSparseBootstrapErrorGame` has failure
probability exactly `0` unconditionally. -/
theorem succProbability_ckksSparseBootstrapErrorGame_zero (P : LeveledParams 0)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec)
    (sDenseLaw sSparseLaw d2sErrLaw s2dErrLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rotC2sErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rotS2cErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (diags : BootstrapDiags 0) (c : Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (ckksSparseBootstrapErrorGame P b s r ℓ_out q₀ ksD2s ksS2d ksC2s ksS2c sDenseLaw sSparseLaw
      d2sErrLaw s2dErrLaw rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c
      Δ_dec z ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [ckksSparseBootstrapErrorGame, Game.succProbability, hfalse, decide_false, pmf_norm,
    PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-- Generic union bound on `ckksSparseBootstrapErrorGame`: peels `s_dense`, `s_sparse`, and `ek`
via `toOuterMeasure_sparseEncapKeysLaw_bind_le` and reuses `toOuterMeasure_bootstrapGame_bind_le`
with `decrypt_ckksSparseBootstrap_error_le`, guarding all nontrivial premises on `1 ≤ m →` and
collapsing the upper bound to `0` at `m = 0`. -/
theorem succProbability_ckksSparseBootstrapErrorGame_le {m b s r ℓ_out q₀ B_v h_sp : ℕ} [NeZero q₀]
    (P : LeveledParams m) {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (hBv : 1 ≤ m → 2 * (B_v + sparseEncapNoise m ksD2s) < q₀)
    (hq₀_g : 1 ≤ m → q₀ ≤ 2 ^ (ksD2s.ℓ * ksD2s.b))
    (hQ_g : 1 ≤ m → P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksS2d.ℓ * ksS2d.b))
    (hq_c2s : 1 ≤ m → P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (sDenseLaw sSparseLaw d2sErrLaw s2dErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 1 ≤ m → 0 < B_range) (hΔ_out : 1 ≤ m → 0 < Δ_out) (hΔ_msg : 1 ≤ m → 0 < Δ_msg)
    (hK : 1 ≤ m → ((B_v + (sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d) : ℕ) : ℝ) +
      (q₀ : ℝ) * (((h_sp + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : 1 ≤ m → Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (hbudget : 1 ≤ m → E_msg / Δ_msg +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx / (Δ_out * Δ_msg) ≤ ε_target)
    (δ_sd δ_sp δ_d2s δ_s2d δ_in : ℝ≥0)
    (δ_rlk : Fin (ℓ_out + r + b + s + 1 + 1) → ℝ≥0)
    (δ_rotC2s : Fin (2 ^ m / 2) → ℝ≥0) (δ_ck : ℝ≥0) (δ_rotS2c : Fin (2 ^ m / 2) → ℝ≥0)
    (hsd : 1 ≤ m →
      sDenseLaw.toOuterMeasure {s_d | ¬ ∀ i, |s_d.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_sd)
    (hsp : 1 ≤ m →
      sSparseLaw.toOuterMeasure {s_s | ¬ ∑ l : Fin (2 ^ m), |s_s.coeffs l| ≤ h_sp} ≤ δ_sp)
    (hd2s : 1 ≤ m →
      d2sErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ksD2s.noiseBound : ℤ)} ≤ δ_d2s)
    (hs2d : 1 ≤ m →
      s2dErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ksS2d.noiseBound : ℤ)} ≤ δ_s2d)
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
    (ckksSparseBootstrapErrorGame P b s r ℓ_out q₀ ksD2s ksS2d ksC2s ksS2c sDenseLaw sSparseLaw
      d2sErrLaw s2dErrLaw rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c
      (Δ_out * Δ_msg) z ε_target).succProbability ≤
      if 1 ≤ m then
        δ_sd + δ_sp + (ksD2s.ℓ : ℝ≥0) * δ_d2s + (ksS2d.ℓ : ℝ≥0) * δ_s2d + δ_in +
          (∑ k : Fin (ℓ_out + r + b + s + 1 + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
          (∑ j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j) +
          (ksC2s.ℓ : ℝ≥0) * δ_ck +
          (∑ j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j)
      else 0 := by
  cases m with
  | zero =>
    simp only [show ¬ 1 ≤ 0 by decide, ↓reduceIte]
    exact (succProbability_ckksSparseBootstrapErrorGame_zero P b s r ℓ_out q₀ ksD2s ksS2d ksC2s
      ksS2c sDenseLaw sSparseLaw d2sErrLaw s2dErrLaw rlkErrLaw rotC2sErrLaw ckC2sErrLaw
      rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).le
  | succ m' =>
    have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
    simp only [hm, ↓reduceIte]
    let _ : NeZero (P.q (ℓ_out + r + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
    set S_bt : ℝ≥0 := δ_in +
      (∑ k : Fin (ℓ_out + r + b + s + 1 + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
      (∑ j : Fin (2 ^ (m' + 1) / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j) +
      (ksC2s.ℓ : ℝ≥0) * δ_ck + (∑ j : Fin (2 ^ (m' + 1) / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j)
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    refine (?_ : _ ≤ (δ_sd : ℝ≥0∞) + ((δ_sp : ℝ≥0∞) +
      (((ksD2s.ℓ : ℝ≥0) * δ_d2s + (ksS2d.ℓ : ℝ≥0) * δ_s2d + S_bt : ℝ≥0) : ℝ≥0∞))).trans_eq
      (by simp only [S_bt, ENNReal.coe_add, add_assoc])
    simp only [ckksSparseBootstrapErrorGame]
    refine (Probability.PMF.toOuterMeasure_bind_le_add sDenseLaw _ _ {true} _
      fun s_d _ hsd_ok => ?_).trans (add_le_add (hsd hm) le_rfl)
    refine (Probability.PMF.toOuterMeasure_bind_le_add sSparseLaw _ _ {true} _
      fun s_s _ hsp_ok => ?_).trans (add_le_add (hsp hm) le_rfl)
    refine toOuterMeasure_sparseEncapKeysLaw_bind_le s_d s_s
      (not_not.mp hsp_ok) (hq₀_g hm) (hQ_g hm) d2sErrLaw s2dErrLaw (hd2s hm) (hs2d hm) {true} _
      fun ek hek => ?_
    let pred sd (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c) a v_in : Bool :=
      decide (∃ j : Fin (2 ^ (m' + 1) / 2), ε_target < ‖decrypt (pow_ne_zero (m' + 1) two_ne_zero)
        (Δ_out * Δ_msg) (castPoly (q := P.q ℓ_out) sd) (ckksSparseBootstrap P ek keys diags c
          ⟨a, a * castPoly (q := q₀) sd + castPoly (q := q₀) v_in⟩) j - z j‖)
    have hbt := toOuterMeasure_bootstrapGame_bind_le P (hq_c2s hm) (hq_s2c hm) (PMF.pure s_d)
      rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw _ {true}
      (fun sd keys a v_in => if sd = s_d then pure (pred sd keys a v_in) else pure false)
      0 δ_in δ_rlk δ_rotC2s δ_ck δ_rotS2c
      (by simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, not_not.mp hsd_ok,
        implies_true, not_true_eq_false, ↓reduceIte, ENNReal.coe_zero, le_rfl])
      (hin hm) (hrlk hm) hrotC2s (hck hm) hrotS2c
      (fun _ _ _ _ _ hrlk hrotC hckC hrotS => by
        simp only [pred, ckksSparseBootstrap_congr_rlk P ek (fun k _ hk _ => hrlk k hk)
          hrotC hckC hrotS])
      fun sd keys a v_in hkeys hv_ok => by
        by_cases hsd_eq : sd = s_d
        · subst hsd_eq
          obtain ⟨hv_in, hz⟩ := not_not.mp hv_ok
          have hno : pred sd keys a v_in ≠ true := by
            simp only [pred, ne_eq, decide_eq_true_eq, not_exists, not_lt]
            exact fun j => (decrypt_ckksSparseBootstrap_error_le (hBv hm) P sd s_s ek hek keys
              hkeys diags c (hBr hm) (hΔ_out hm) (hΔ_msg hm) (hK hm) (hdiags hm) (happrox hm) _
              v_in z hv_in (by simp only [Ciphertext.phase, add_sub_cancel_left]) hz (hnowrap hm)
              j).trans (hbudget hm)
          simp only [↓reduceIte, pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
            hno, Bool.false_eq_true, le_rfl]
        · simp only [hsd_eq, ↓reduceIte, pmf_norm, PMF.toOuterMeasure_pure_apply,
            Set.mem_singleton_iff, Bool.false_eq_true, le_rfl]
    have hbt' := (ENNReal.coe_toNNReal (PMF.toOuterMeasure_apply_singleton _ _ ▸
      PMF.apply_ne_top _ _)).symm.trans_le (ENNReal.coe_le_coe.mpr hbt)
    simpa only [pred, pmf_norm, eq_self, ↓reduceIte, zero_add, S_bt, add_assoc] using hbt'

/-- Exponential decoding-failure bound for `ckksSparseBootstrapErrorGame` under independent
sub-Gaussian key-error coefficients via
`Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`. Imposes no positivity hypothesis on
the variance proxies (under Lean's total-division convention, `-t ^ 2 / 0 = 0`, giving
`2 * exp 0 = 2`). Guards nontrivial premises on `1 ≤ m →` and collapses the RHS to `0` at
`m = 0`. -/
theorem succProbability_ckksSparseBootstrapErrorGame_le_of_subgaussian
    {m b s r ℓ_out q₀ B_v h_sp : ℕ} [NeZero q₀]
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : LeveledParams m) {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (hBv : 1 ≤ m → 2 * (B_v + sparseEncapNoise m ksD2s) < q₀)
    (hq₀_g : 1 ≤ m → q₀ ≤ 2 ^ (ksD2s.ℓ * ksD2s.b))
    (hQ_g : 1 ≤ m → P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksS2d.ℓ * ksS2d.b))
    (hq_c2s : 1 ≤ m → P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (sDenseLaw sSparseLaw inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (val : Ω → ℤ) (μ_d2s μ_s2d : Fin (2 ^ m) → PMF Ω)
    (μ_rlk : Fin (ℓ_out + r + b + s + 1 + 1) → Fin (2 ^ m) → PMF Ω)
    (μ_rotC2s : Fin (2 ^ m / 2) → Fin (2 ^ m) → PMF Ω) (μ_ck : Fin (2 ^ m) → PMF Ω)
    (μ_rotS2c : Fin (2 ^ m / 2) → Fin (2 ^ m) → PMF Ω)
    (σ_d2s σ_s2d σ_rlk σ_rotC2s σ_ck σ_rotS2c : ℝ≥0)
    (hsub_d2s : 1 ≤ m → ∀ i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_d2s ^ 2) (μ_d2s i).toMeasure)
    (hsub_s2d : 1 ≤ m → ∀ i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_s2d ^ 2) (μ_s2d i).toMeasure)
    (hsub_rlk : 1 ≤ m → ∀ k i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (hsub_rotC2s : ∀ j i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rotC2s ^ 2) (μ_rotC2s j i).toMeasure)
    (hsub_ck : 1 ≤ m → ∀ i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ck ^ 2) (μ_ck i).toMeasure)
    (hsub_rotS2c : ∀ j i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rotS2c ^ 2) (μ_rotS2c j i).toMeasure)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 1 ≤ m → 0 < B_range) (hΔ_out : 1 ≤ m → 0 < Δ_out) (hΔ_msg : 1 ≤ m → 0 < Δ_msg)
    (hK : 1 ≤ m → ((B_v + (sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d) : ℕ) : ℝ) +
      (q₀ : ℝ) * (((h_sp + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : 1 ≤ m → Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (hbudget : 1 ≤ m → E_msg / Δ_msg +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx / (Δ_out * Δ_msg) ≤ ε_target)
    (δ_sd δ_sp δ_in : ℝ≥0)
    (hsd : 1 ≤ m →
      sDenseLaw.toOuterMeasure {s_d | ¬ ∀ i, |s_d.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_sd)
    (hsp : 1 ≤ m →
      sSparseLaw.toOuterMeasure {s_s | ¬ ∑ l : Fin (2 ^ m), |s_s.coeffs l| ≤ h_sp} ≤ δ_sp)
    (hin : 1 ≤ m → inPhaseLaw.toOuterMeasure {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)} ≤ δ_in) :
    (ckksSparseBootstrapErrorGame P b s r ℓ_out q₀ ksD2s ksS2d ksC2s ksS2c sDenseLaw sSparseLaw
      ((Probability.PMF.pi μ_d2s).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μ_s2d).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotC2s j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μ_ck).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotS2c j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability ≤
      if 1 ≤ m then
        δ_sd + δ_sp +
          (ksD2s.ℓ * 2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp
              (-((ksD2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_d2s : ℝ) ^ 2))) +
          (ksS2d.ℓ * 2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp
              (-((ksS2d.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s2d : ℝ) ^ 2))) +
          δ_in +
          ((∑ k : Fin (ℓ_out + r + b + s + 1 + 1), P.ksLen k.val) * 2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp
              (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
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
  refine (succProbability_ckksSparseBootstrapErrorGame_le P hBv hq₀_g hQ_g hq_c2s hq_s2c
    sDenseLaw sSparseLaw _ _ _ _ _ _ inPhaseLaw diags c hBr hΔ_out hΔ_msg hK hdiags happrox z
    hnowrap hbudget δ_sd δ_sp _ _ δ_in _ _ _ _ hsd hsp
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val μ_d2s σ_d2s _ (hsub_d2s hm))
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val μ_s2d σ_s2d _ (hsub_s2d hm)) hin
    (fun hm k => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rlk k) σ_rlk _ (hsub_rlk hm k))
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rotC2s j) σ_rotC2s _ (hsub_rotC2s j))
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val μ_ck σ_ck _ (hsub_ck hm))
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rotS2c j) σ_rotS2c _
      (hsub_rotS2c j))).trans_eq ?_
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
  · simp only [hm, ↓reduceIte]

/-- Exact `= 1` decoding-failure bound for `ckksSparseBootstrapErrorGame`: when all laws are
supported within the bounds of `decrypt_ckksSparseBootstrap_error_le` (with embedding accuracy
needed only at slot `j₀` for `z_actual`), and `j₀` satisfies
`ε_target + (E_msg / Δ_msg + E_sparse / (Δ_out * Δ_msg)) < ‖z_actual j₀ - z j₀‖`, every supported
sample fails at slot `j₀`, so `succProbability = 1`. (Existence of `j₀` implies `1 ≤ m`.) -/
theorem succProbability_ckksSparseBootstrapErrorGame_eq_one {m b s r ℓ_out q₀ B_v h_sp : ℕ}
    (P : LeveledParams m) {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (hBv : 2 * (B_v + sparseEncapNoise m ksD2s) < q₀)
    (hq₀_g : q₀ ≤ 2 ^ (ksD2s.ℓ * ksD2s.b))
    (hQ_g : P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksS2d.ℓ * ksS2d.b))
    (hq_c2s : P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (sDenseLaw sSparseLaw d2sErrLaw s2dErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : ((B_v + (sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d) : ℕ) : ℝ) +
      (q₀ : ℝ) * (((h_sp + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z_actual z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j₀ : Fin (2 ^ m / 2))
    (hmismatch : ε_target + (E_msg / Δ_msg +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx / (Δ_out * Δ_msg)) < ‖z_actual j₀ - z j₀‖)
    (hsd_supp : ∀ s_d ∈ sDenseLaw.support, ∀ i : Fin (2 ^ m), |s_d.coeffs i| ≤ P.secretBound)
    (hsp_supp : ∀ s_s ∈ sSparseLaw.support, ∑ l : Fin (2 ^ m), |s_s.coeffs l| ≤ h_sp)
    (hd2s_supp : ∀ e ∈ d2sErrLaw.support, ∀ i, |e.coeffs i| ≤ ksD2s.noiseBound)
    (hs2d_supp : ∀ e ∈ s2dErrLaw.support, ∀ i, |e.coeffs i| ≤ ksS2d.noiseBound)
    (hin_supp : ∀ v_in ∈ inPhaseLaw.support,
      (∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j₀ - (Δ_msg : ℂ) * z_actual j₀‖ ≤ E_msg)
    (hrlk_supp : ∀ k e, e ∈ (rlkErrLaw k).support → ∀ i, |e.coeffs i| ≤ P.kskBound)
    (hrotC2s_supp : ∀ j e, e ∈ (rotC2sErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hck_supp : ∀ e ∈ ckC2sErrLaw.support, ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hrotS2c_supp : ∀ j e, e ∈ (rotS2cErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksS2c.noiseBound) :
    let _ : NeZero q₀ := ⟨(Nat.zero_lt_of_lt hBv).ne'⟩
    (ckksSparseBootstrapErrorGame P b s r ℓ_out q₀ ksD2s ksS2d ksC2s ksS2c sDenseLaw sSparseLaw
      d2sErrLaw s2dErrLaw rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c
      (Δ_out * Δ_msg) z ε_target).succProbability = 1 := by
  let _ : NeZero q₀ := ⟨(Nat.zero_lt_of_lt hBv).ne'⟩
  let _ : NeZero (P.q (ℓ_out + r + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [ckksSparseBootstrapErrorGame]
  refine (Probability.PMF.toOuterMeasure_bind_le_add sDenseLaw _
    {s_d | ¬ ∀ i : Fin (2 ^ m), |s_d.coeffs i| ≤ P.secretBound} {false} 0
    fun s_d hsd_m _ => ?_).trans (by
      simpa only [add_zero, ENNReal.coe_zero] using
        ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsd_supp)
  refine (Probability.PMF.toOuterMeasure_bind_le_add sSparseLaw _
    {s_s | ¬ ∑ l : Fin (2 ^ m), |s_s.coeffs l| ≤ h_sp} {false} 0
    fun s_s hsp_m _ => ?_).trans (by
      simpa only [add_zero, ENNReal.coe_zero] using
        ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsp_supp)
  refine (toOuterMeasure_sparseEncapKeysLaw_bind_le s_d s_s (hsp_supp s_s hsp_m) hq₀_g hQ_g
    d2sErrLaw s2dErrLaw (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hd2s_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs2d_supp) {false} _
    (errRest := 0) fun ek hek => ?_).trans_eq (by simp)
  let pred sd (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c) a v_in : Bool :=
    decide (∃ j : Fin (2 ^ m / 2), ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg)
      (castPoly (q := P.q ℓ_out) sd) (ckksSparseBootstrap P ek keys diags c
        ⟨a, a * castPoly (q := q₀) sd + castPoly (q := q₀) v_in⟩) j - z j‖)
  have hbt := succProbability_bootstrapGame_eq_one P hq_c2s hq_s2c (PMF.pure s_d)
    rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw
    {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j₀ - (Δ_msg : ℂ) * z_actual j₀‖ ≤ E_msg)}
    (fun sd keys a v_in => if sd = s_d then pure (pred sd keys a v_in) else pure true)
    (fun _ h => (Set.mem_singleton_iff.mp ((PMF.support_pure s_d) ▸ h)) ▸ hsd_supp s_d hsd_m)
    (fun _ hv => not_not.mpr (hin_supp _ hv)) hrlk_supp hrotC2s_supp hck_supp hrotS2c_supp
    (fun _ _ _ _ _ hrlk hrotC hckC hrotS => by
      simp only [pred, ckksSparseBootstrap_congr_rlk P ek (fun k _ hk _ => hrlk k hk)
        hrotC hckC hrotS])
    fun sd keys a v_in hkeys hv_ok => by
      by_cases hsd_eq : sd = s_d
      · subst hsd_eq
        obtain ⟨hv_in, hz₀⟩ := not_not.mp hv_ok
        let z' j := if j = j₀ then z_actual j₀
          else embedInt (pow_ne_zero m two_ne_zero) v_in j / (Δ_msg : ℂ)
        have hz' j : ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - Δ_msg * z' j‖ ≤ E_msg :=
          if hj : j = j₀ then by simpa only [z', hj, ↓reduceIte] using hz₀
          else by simpa only [z', hj, ↓reduceIte, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
            hΔ_msg.ne'), sub_self, norm_zero] using (norm_nonneg _).trans hz₀
        have herr := decrypt_ckksSparseBootstrap_error_le hBv P sd s_s ek hek keys hkeys diags c
          hBr hΔ_out hΔ_msg hK hdiags happrox
          ⟨a, a * castPoly (q := q₀) sd + castPoly (q := q₀) v_in⟩ v_in z' hv_in
          (by simp only [Ciphertext.phase, add_sub_cancel_left]) hz' hnowrap j₀
        simp only [z', ↓reduceIte] at herr
        have hex : pred sd keys a v_in ≠ false := by
          simpa only [pred, ne_eq, decide_eq_false_iff_not, not_not] using
            ⟨j₀, norm_sub_triangle_of_lt herr hmismatch⟩
        simp only [↓reduceIte, pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
          hex, Bool.true_eq_false, le_rfl]
      · simp only [hsd_eq, ↓reduceIte, pmf_norm, PMF.toOuterMeasure_pure_apply,
          Set.mem_singleton_iff, Bool.true_eq_false, le_rfl]
  have hpure : _ = PMF.pure true := Game.succProbability_eq_one_iff.mp (by
    simpa only [pred, pmf_norm, eq_self, ↓reduceIte] using hbt)
  simp only [pmf_norm]
  rw [hpure, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, ENNReal.coe_zero, le_rfl]

/-! ### 3. Concrete `< 1`, `= 1`, and Boundary Witnesses -/

private def spCoin (b : Bool) : ℤ := if b then 1 else -1

private noncomputable def spDenseLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => spCoin (ω i)

private noncomputable def spSparseLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (PMF.uniformOfFintype Bool).map fun b => Negacyclic.ofCoeffs ![spCoin b, 0, 0, 0]

private theorem abs_coeffs_spDense {p : Negacyclic ℤ (2 ^ 2)} (hp : p ∈ spDenseLaw.support)
    (i : Fin (2 ^ 2)) : |p.coeffs i| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [spCoin]
  cases ω i <;> decide

private theorem l1_spSparse {p : Negacyclic ℤ (2 ^ 2)} (hp : p ∈ spSparseLaw.support) :
    ∑ l : Fin (2 ^ 2), |p.coeffs l| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  change ∑ l : Fin 4, |![spCoin b, 0, 0, 0] l| ≤ 1
  rw [Fin.sum_univ_four]
  cases b <;> decide

private noncomputable def spParams : LeveledParams 2 where
  q k := 2 ^ (240 + 180 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 180
  Δ_pos _ := by positivity
  scale_step k := by
    rw [show 240 + 180 * (k + 1) = (240 + 180 * k) + 180 by omega,
      pow_add 2 (240 + 180 * k) 180, Nat.cast_mul, div_mul_eq_div_div,
      div_self (by positivity), Nat.cast_pow, Nat.cast_ofNat, one_div]
    ring
  b := 1
  ksLen k := 240 + 180 * k
  q_le_gadget k := by simp
  kskBound := 1000
  secretBound := 1
  freshBound := 4

private noncomputable def spCoeffs : Fin (2 ^ (1 + 1)) → ℝ :=
  let α := Real.pi / (2 : ℝ) ^ 15
  let β := -Real.pi / (2 : ℝ) ^ 19
  ![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]

open Polynomial.Chebyshev in
private theorem spCoeffs_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum spCoeffs y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 18)| ≤ 1 / (2 : ℝ) ^ 52 := by
  let θ := (Real.pi / (2 : ℝ) ^ 15) * y - Real.pi / (2 : ℝ) ^ 19
  have hθ : (2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 18 = θ := by
    simp only [θ, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hcs : chebSum spCoeffs y = 1 - θ ^ 2 / 2 := by
    change ∑ i : Fin 4, spCoeffs i * (T ℝ (i.val : ℤ)).eval y = _
    simp only [Fin.sum_univ_four, spCoeffs, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, T_zero, T_one, T_two, θ, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      zero_mul, add_zero]
    ring
  have ⟨hlo, hhi⟩ := abs_le.mp hy
  have hθ_bd : |θ| ≤ 1 / (2 : ℝ) ^ 12 :=
    abs_le.mpr ⟨by nlinarith [Real.pi_pos, Real.pi_lt_four],
      by nlinarith [Real.pi_pos, Real.pi_lt_four]⟩
  rw [hθ, hcs, abs_sub_comm]
  exact (Real.cos_bound (hθ_bd.trans (by norm_num))).trans
    (show |θ| ^ 4 * (5 / 96) ≤ 1 / (2 : ℝ) ^ 52 by
      linarith [pow_le_pow_left₀ (abs_nonneg θ) hθ_bd 4])

private noncomputable def spDiags (Δc Δs : ℝ) : BootstrapDiags 2 :=
  ⟨fun hi k => encode (by decide) Δc fun j => (slotToCoeffMat 2 hi).conjTranspose j (j + k),
   fun hi k => encode (by decide) Δs fun j => slotToCoeffMat 2 hi j (j + k)⟩

private theorem spValidDiags (Δc Δs : ℝ) : ValidBootstrapDiags Δc Δs 10 10 (spDiags Δc Δs) :=
  ⟨fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) Δc _ _).trans (by norm_num),
   fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) Δs _ _).trans (by norm_num)⟩

private theorem spInPhase_supp {z : Fin (2 ^ 2 / 2) → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1)
    {v_in : Negacyclic ℤ (2 ^ 2)}
    (hv : v_in ∈ (spDenseLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + ·)).support) :
    (∀ i : Fin (2 ^ 2), |v_in.coeffs i| ≤ (2 ^ 68 : ℕ)) ∧
    ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) v_in j - (((2 : ℝ) ^ 67 : ℝ) : ℂ) * z j‖ ≤ 6 :=
  inPhase_encode_add_supp (by decide) (by positivity)
    (fun _ he i => abs_coeffs_spDense he i) hz (by norm_num) (by norm_num) hv

private theorem spErr_lt (P : LeveledParams 2) (hb : P.b = 1) (hksk : P.kskBound = 1000)
    (hsec : P.secretBound = 1) (hΔ : ∀ k, P.Δ k = (2 : ℝ) ^ 180)
    (hlen : ∀ k, P.ksLen k = 240 + 180 * k)
    (hrat : ∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180) :
    let ksD2s : KeySwitchSpec := ⟨1, 80, 1000⟩
    let ksS2d : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 1000⟩
    ckksSparseBootstrapErr P 1 1 18 0 (2 ^ 80) (2 ^ 68) ksD2s ksS2d ksC2s ksS2c
      spCoeffs ((2 : ℝ) ^ 82) ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) <
      (5 / 4 : ℝ) * (2 : ℝ) ^ 206 := by
  have hc0 : |spCoeffs 0| ≤ 2 := by
    simp only [spCoeffs, Fin.isValue, Matrix.cons_val_zero, abs_le]
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hc1 : |spCoeffs 1| ≤ 1 / 100 := by
    simp only [spCoeffs, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hc2 : |spCoeffs 2| ≤ 1 / 100 := by
    simp only [spCoeffs, Fin.isValue, Matrix.cons_val, abs_le]
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  let E_c2s : ℝ := 2 * (2 * 10 * (4 * (2 : ℝ) ^ 82) +
    (|(2 : ℝ) ^ 180 / (4 * (2 : ℝ) ^ 82)| * 2 + 2 * 10) * (4 * 4020 * 4 * 1 * 1000)) +
    4 * 4020 * 4 * 1 * 1000
  have h0 :
      (2 : ℝ) ^ 120 ≤ ckksChebBSGSErr P 1 1 18 E_c2s spCoeffs + P.Δ 18 * (1 / (2 : ℝ) ^ 52) ∧
      ckksChebBSGSErr P 1 1 18 E_c2s spCoeffs + P.Δ 18 * (1 / (2 : ℝ) ^ 52) ≤ (2 : ℝ) ^ 129 := by
    simp only [E_c2s, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
      mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, chebQuot, chebRem, hrat, hΔ, hlen, hb, hksk,
      hsec, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, ↓reduceDIte]
    norm_num
    rw [show spCoeffs 3 = 0 from rfl]
    simp only [sub_zero, abs_zero]
    exact ⟨by linarith [abs_nonneg (spCoeffs 0), abs_nonneg (spCoeffs 1), abs_nonneg (spCoeffs 2)],
      by linarith [abs_nonneg (spCoeffs 0), abs_nonneg (spCoeffs 1), abs_nonneg (spCoeffs 2)]⟩
  have hda : doubleAngleErr P 18 0 (ckksChebBSGSErr P 1 1 18 E_c2s spCoeffs +
      P.Δ 18 * (1 / (2 : ℝ) ^ 52)) ≤ (17 / 4 : ℝ) ^ 18 * (2 : ℝ) ^ 129 :=
    (doubleAngleErr_le_pow_mul P (α := 17 / 4) (E_max := (2 : ℝ) ^ 170) (by norm_num) 18 0
      ((by norm_num : (0 : ℝ) ≤ 2 ^ 120).trans h0.1) (by linarith [h0.2])
      fun k hk x h1 h2 => by
        simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, hrat, hΔ, hlen, hb, hksk, hsec,
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        have hkR : (k : ℝ) ≤ 18 := by exact_mod_cast hk.le
        exact ⟨by nlinarith [sq_nonneg x, h0.1.trans h1],
          by nlinarith [sq_nonneg x, h0.1.trans h1]⟩).trans
      (mul_le_mul_of_nonneg_left h0.2 (by positivity))
  have hsc_pos : 0 < (2 : ℝ) ^ 140 * (((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 := by
    positivity
  have hsc_le : (2 : ℝ) ^ 140 * (((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 ≤
      (2 : ℝ) ^ 40 / 6 := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 ^ 80) (by norm_num)
      (by linarith [Real.pi_gt_three] : (6 : ℝ) ≤ 2 * Real.pi)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hsc_abs := (abs_of_pos hsc_pos).le.trans hsc_le
  have hprod := (mul_le_mul_of_nonneg_left hda hsc_pos.le).trans
    (mul_le_mul_of_nonneg_right hsc_le (by positivity))
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hcubic : 4 * (2 : ℝ) ^ 140 * (2 * Real.pi ^ 2 / (3 * ((2 ^ 80 : ℕ) : ℝ) ^ 2) *
        ((2 ^ 68 + 16400000 : ℕ) : ℝ) ^ 3) ≤
      4 * (2 : ℝ) ^ 140 * (32 / (3 * (2 : ℝ) ^ 160) * ((2 : ℝ) ^ 68 + 16400000) ^ 3) := by
    rw [show ((2 ^ 80 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ 160 by norm_num,
      show ((2 ^ 68 + 16400000 : ℕ) : ℝ) = (2 : ℝ) ^ 68 + 16400000 by norm_num]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [hpi2]) (by positivity)) (by positivity))
      (by positivity)
  simp only [ckksSparseBootstrapErr, ckksBootstrapErr, sparseEncapNoise, E_c2s, hΔ, hlen,
    Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Nat.cast_one,
    Nat.cast_ofNat] at hda hprod hsc_abs ⊢
  linarith

private theorem spTail_lt_one :
    let P := spParams
    let ksD2s : KeySwitchSpec := ⟨1, 80, 1000⟩
    let ksS2d : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 1000⟩
    (0 : ℝ≥0) + 0 +
      (ksD2s.ℓ * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((ksD2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      (ksS2d.ℓ * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((ksS2d.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      0 +
      ((∑ k : Fin 22, P.ksLen k.val) * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      ((2 ^ 2 / 2) * ksC2s.ℓ * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((ksC2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      (ksC2s.ℓ * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((ksC2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      ((2 ^ 2 / 2) * ksS2c.ℓ * 2 ^ 2 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((ksS2c.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))
      < 1 := by
  intro P ksD2s ksS2d ksC2s ksS2c
  have hsum : ∑ k : Fin 22, (240 + 180 * k.val) = 46860 := by decide
  have hexp : Real.exp (-(1001 ^ 2 / 2)) ≤ (1 / 2 : ℝ) ^ 20 := Real.exp_le_half_pow 20 (by norm_num)
  rw [← NNReal.coe_lt_coe]
  simp only [P, spParams, ksD2s, ksS2d, ksC2s, ksS2c, hsum, Nat.reduceAdd, Nat.reduceMul,
    Nat.reducePow, Nat.reduceDiv, zero_add, add_zero, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) (Real.exp_nonneg _))]
  norm_num at hexp ⊢
  linarith [hexp]

private theorem spParams_rat (k : ℕ) :
    (spParams.q k : ℝ) / (spParams.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180 := by
  have h : (2 : ℝ) ^ 180 ≠ 0 := by positivity
  have hs := spParams.scale_step k
  rw [show spParams.Δ k = (2 : ℝ) ^ 180 from rfl,
    show spParams.Δ (k + 1) = (2 : ℝ) ^ 180 from rfl, sq, ← mul_assoc] at hs
  have hmul : (spParams.q k : ℝ) / (spParams.q (k + 1) : ℝ) * (2 : ℝ) ^ 180 = 1 :=
    mul_right_cancel₀ h (by linarith)
  rw [eq_div_iff h, hmul]

-- W1a: Non-degenerate `m = 2` sparse-secret CKKS bootstrapping (`h_sp = 1 < 4` vs dense `±1`
-- `s_dense`, `b = s = 1, r = 18, ℓ_out = 0, q₀ = 2 ^ 80, B_v = 2 ^ 68`, fair `±1` coin errors with
-- `σ = 1`), proving `succProbability < 1` via `Real.exp_le_half_pow`.
private example :
    let P := spParams
    let q₀ : ℕ := 2 ^ 80
    let ksD2s : KeySwitchSpec := ⟨1, 80, 1000⟩
    let ksS2d : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 1000⟩
    let diags := spDiags (P.Δ 21 / (4 * (2 : ℝ) ^ 82))
      ((2 : ℝ) ^ 140 * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0)
    let z : Fin (2 ^ 2 / 2) → ℂ := ![(1 : ℂ), -1]
    let inPhaseLaw := spDenseLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + ·)
    (ckksSparseBootstrapErrorGame P 1 1 18 0 q₀ ksD2s ksS2d ksC2s ksS2c spDenseLaw spSparseLaw
      spDenseLaw spDenseLaw (fun _ => spDenseLaw) (fun _ => spDenseLaw) spDenseLaw
      (fun _ => spDenseLaw) inPhaseLaw diags spCoeffs ((2 : ℝ) ^ 140 * (2 : ℝ) ^ 67) z
      (3 / 4)).succProbability < 1 := by
  intro P q₀ ksD2s ksS2d ksC2s ksS2c diags z inPhaseLaw
  have herr_lt : ckksSparseBootstrapErr P 1 1 18 0 q₀ (2 ^ 68) ksD2s ksS2d ksC2s ksS2c spCoeffs
      ((2 : ℝ) ^ 82) ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) < (5 / 4 : ℝ) * (2 : ℝ) ^ 206 :=
    spErr_lt P rfl rfl rfl (fun _ => rfl) (fun _ => rfl) spParams_rat
  have hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  let u := PMF.uniformOfFintype Bool
  have hbd := succProbability_ckksSparseBootstrapErrorGame_le_of_subgaussian (m := 2) (b := 1)
    (s := 1) (r := 18) (ℓ_out := 0) (q₀ := q₀) (B_v := 2 ^ 68) (h_sp := 1) P
    (ksD2s := ksD2s) (ksS2d := ksS2d) (ksC2s := ksC2s) (ksS2c := ksS2c)
    (fun _ => by norm_num [q₀, sparseEncapNoise, ksD2s]) (fun _ => by norm_num [q₀, ksD2s])
    (fun _ => P.q_le_gadget (0 + 18 + 1 + 1 + 1))
    (fun _ => P.q_le_gadget (0 + 18 + 1 + 1 + 1))
    (fun _ => P.q_le_gadget 0)
    spDenseLaw spSparseLaw inPhaseLaw spCoin (fun _ => u) (fun _ => u) (fun _ _ => u)
    (fun _ _ => u) (fun _ => u) (fun _ _ => u) 1 1 1 1 1 1
    (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg)
    (fun _ _ => hsg) diags spCoeffs (fun _ => by positivity) (fun _ => by positivity)
    (fun _ => by positivity)
    (fun _ => by norm_num [P, spParams, sparseEncapNoise, ksD2s, ksS2d, q₀])
    (fun _ => spValidDiags _ _) (fun _ => spCoeffs_approx) z
    (fun _ => by
      rw [show P.q 0 = 2 ^ 240 from rfl]
      linarith [herr_lt, show (2 : ℝ) ^ 140 * (4 * (2 ^ 68 : ℕ)) + (5 / 4 : ℝ) * (2 : ℝ) ^ 206 <
        ((2 ^ 240 : ℕ) : ℝ) / 2 by norm_num])
    (ε_target := 3 / 4) (fun _ => by
      linarith [div_lt_div_of_pos_right herr_lt (by positivity : (0 : ℝ) < 2 ^ 140 * 2 ^ 67),
        show (6 : ℝ) / 2 ^ 67 + (5 / 4 : ℝ) * (2 : ℝ) ^ 206 / (2 ^ 140 * 2 ^ 67) ≤ 3 / 4
          by norm_num])
    0 0 0
    (fun _ => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr fun i => abs_coeffs_spDense hp i).le)
    (fun _ => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr (l1_spSparse hp)).le)
    (fun _ => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr (spInPhase_supp (fun j => by fin_cases j <;> simp [z]) hp)).le)
  simp only [show ((Probability.PMF.pi fun _ : Fin (2 ^ 2) => u).map
      fun ω => Negacyclic.ofCoeffs fun i => spCoin (ω i)) = spDenseLaw from rfl,
    show 1 ≤ 2 by decide, ↓reduceIte] at hbd
  exact lt_of_le_of_lt hbd spTail_lt_one

-- W1b: Exact `= 1` failure witness at `m = 2` (`z = ![1, -1]` driven by input error shifting the
-- phase to `z_actual = ![-1, -1]`, `ε_target = 3 / 4`), via
-- `succProbability_ckksSparseBootstrapErrorGame_eq_one`.
private example :
    let P := spParams
    let q₀ : ℕ := 2 ^ 80
    let ksD2s : KeySwitchSpec := ⟨1, 80, 1000⟩
    let ksS2d : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
    let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
    let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 1000⟩
    let diags := spDiags (P.Δ 21 / (4 * (2 : ℝ) ^ 82))
      ((2 : ℝ) ^ 140 * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 0)
    let z : Fin (2 ^ 2 / 2) → ℂ := ![(1 : ℂ), -1]
    let z_shift : Fin (2 ^ 2 / 2) → ℂ := ![(-1 : ℂ), -1]
    let inErrLaw := spDenseLaw.map fun e =>
      (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z_shift -
        encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z) + e
    let inPhaseLaw := inErrLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + ·)
    (ckksSparseBootstrapErrorGame P 1 1 18 0 q₀ ksD2s ksS2d ksC2s ksS2c spDenseLaw spSparseLaw
      spDenseLaw spDenseLaw (fun _ => spDenseLaw) (fun _ => spDenseLaw) spDenseLaw
      (fun _ => spDenseLaw) inPhaseLaw diags spCoeffs ((2 : ℝ) ^ 140 * (2 : ℝ) ^ 67) z
      (3 / 4)).succProbability = 1 := by
  intro P q₀ ksD2s ksS2d ksC2s ksS2c diags z z_shift inErrLaw inPhaseLaw
  have herr_lt : ckksSparseBootstrapErr P 1 1 18 0 q₀ (2 ^ 68) ksD2s ksS2d ksC2s ksS2c spCoeffs
      ((2 : ℝ) ^ 82) ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) < (5 / 4 : ℝ) * (2 : ℝ) ^ 206 :=
    spErr_lt P rfl rfl rfl (fun _ => rfl) (fun _ => rfl) spParams_rat
  have hphase_eq : inPhaseLaw =
      spDenseLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z_shift + ·) := by
    simp only [inPhaseLaw, inErrLaw, PMF.map_comp, Function.comp_def, ← add_assoc, add_sub_cancel]
  have hnorm : ‖z_shift ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ = 2 := by
    change ‖(-1 : ℂ) - 1‖ = 2
    rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]
  exact succProbability_ckksSparseBootstrapErrorGame_eq_one (m := 2) (b := 1) (s := 1) (r := 18)
    (ℓ_out := 0) (q₀ := q₀) (B_v := 2 ^ 68) (h_sp := 1) P
    (ksD2s := ksD2s) (ksS2d := ksS2d) (ksC2s := ksC2s) (ksS2c := ksS2c)
    (by norm_num [q₀, sparseEncapNoise, ksD2s]) (by norm_num [q₀, ksD2s])
    (P.q_le_gadget (0 + 18 + 1 + 1 + 1)) (P.q_le_gadget (0 + 18 + 1 + 1 + 1))
    (P.q_le_gadget 0) spDenseLaw spSparseLaw spDenseLaw
    spDenseLaw (fun _ => spDenseLaw) (fun _ => spDenseLaw) spDenseLaw (fun _ => spDenseLaw)
    inPhaseLaw diags spCoeffs (by positivity) (by positivity) (by positivity)
    (by norm_num [P, spParams, sparseEncapNoise, ksD2s, ksS2d, q₀]) (spValidDiags _ _)
    spCoeffs_approx z_shift z
    (by
      rw [show P.q 0 = 2 ^ 240 from rfl]
      linarith [herr_lt, show (2 : ℝ) ^ 140 * (4 * (2 ^ 68 : ℕ)) + (5 / 4 : ℝ) * (2 : ℝ) ^ 206 <
        ((2 ^ 240 : ℕ) : ℝ) / 2 by norm_num])
    ⟨0, by decide⟩
    (by
      rw [hnorm]
      linarith [div_lt_div_of_pos_right herr_lt (by positivity : (0 : ℝ) < 2 ^ 140 * 2 ^ 67),
        show (3 / 4 : ℝ) + (6 / 2 ^ 67 + (5 / 4 : ℝ) * (2 : ℝ) ^ 206 / (2 ^ 140 * 2 ^ 67)) < 2
          by norm_num])
    (fun _ hp i => abs_coeffs_spDense hp i) (fun _ hp => l1_spSparse hp)
    (fun _ hp i => (abs_coeffs_spDense hp i).trans (by norm_num))
    (fun _ hp i => (abs_coeffs_spDense hp i).trans (by norm_num))
    (fun _ hv =>
      let ⟨h1, h2⟩ := spInPhase_supp (fun j => by fin_cases j <;> simp [z_shift]) (hphase_eq ▸ hv)
      ⟨h1, h2 ⟨0, by decide⟩⟩)
    (fun _ _ hp i => (abs_coeffs_spDense hp i).trans (by decide))
    (fun _ _ hp i => (abs_coeffs_spDense hp i).trans (by norm_num))
    (fun _ hp i => (abs_coeffs_spDense hp i).trans (by norm_num))
    (fun _ _ hp i => (abs_coeffs_spDense hp i).trans (by norm_num))

-- W2: Closed boundary check at `m = 0` (`succProbability = 0` and guarded union bound dropping
-- live `δ_* = 1` to `≤ 0`).
private example :
    let P0 : LeveledParams 0 :=
      ⟨fun _ => 1, fun _ => by decide, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       0, fun _ => 0, fun _ => by decide, 0, 0, 0⟩
    let ks : KeySwitchSpec := ⟨0, 0, 0⟩
    let μ0 : PMF (Negacyclic ℤ (2 ^ 0)) := PMF.pure 0
    let d0 : BootstrapDiags 0 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (0 + 0)) → ℝ := fun _ => 0
    let z0 : Fin (2 ^ 0 / 2) → ℂ := Fin.elim0
    (ckksSparseBootstrapErrorGame P0 0 0 0 0 1 ks ks ks ks μ0 μ0 μ0 μ0 (fun _ => μ0)
      (fun _ => μ0) μ0 (fun _ => μ0) μ0 d0 c0 0 z0 0).succProbability = 0 ∧
    (ckksSparseBootstrapErrorGame P0 0 0 0 0 1 ks ks ks ks μ0 μ0 μ0 μ0 (fun _ => μ0)
      (fun _ => μ0) μ0 (fun _ => μ0) μ0 d0 c0 0 z0 0).succProbability ≤ 0 := by
  intro P0 ks μ0 d0 c0 z0
  have hab : ∀ {p : Prop}, 1 ≤ 0 → p := fun h => absurd h (by decide)
  refine ⟨succProbability_ckksSparseBootstrapErrorGame_zero P0 0 0 0 0 1 ks ks ks ks μ0 μ0 μ0 μ0
    (fun _ => μ0) (fun _ => μ0) μ0 (fun _ => μ0) μ0 d0 c0 0 z0 0, ?_⟩
  simpa only [Nat.cast_zero, zero_mul, show ¬ 1 ≤ 0 by decide, ↓reduceIte] using
    succProbability_ckksSparseBootstrapErrorGame_le (m := 0) (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
      (q₀ := 1) (B_v := 0) (h_sp := 0) P0 hab hab hab hab hab μ0 μ0 μ0 μ0 (fun _ => μ0)
      (fun _ => μ0) μ0 (fun _ => μ0) μ0 d0 c0 (B_range := 0) (Δ_out := 0) (ε_c2s := 0)
      (ε_s2c := 0) (ε_approx := 0) (Δ_msg := 0) (E_msg := 0) (ε_target := 0)
      hab hab hab hab hab hab z0 hab hab 1 1 1 1 1 (fun _ => 1) (fun _ => 1) 1 (fun _ => 1)
      hab hab hab hab hab hab (fun j => Fin.elim0 j) hab (fun j => Fin.elim0 j)

end Cslib.Crypto.RLWE.CKKS
