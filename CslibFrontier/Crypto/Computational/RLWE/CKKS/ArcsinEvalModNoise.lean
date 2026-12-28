/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ArcsinEvalMod
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapNoise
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
# Probabilistic Decoding-Error Bounds for Inverse-Sine CKKS Bootstrapping

Probabilistic decoding-error games, generic tail-union bounds, independent sub-Gaussian `ℓ_∞`
specializations, exact `= 1` slot-separation theorems, and `m = 0` zero corollaries for the
composite inverse-sine CKKS bootstrapping pipelines `ckksArcsinBootstrap3` and
`ckksArcsinBootstrap5` of `CslibFrontier/Crypto/Computational/RLWE/CKKS/ArcsinEvalMod.lean`,
reusing `bootstrapKeysLaw`, `toOuterMeasure_bootstrapGame_bind_le`,
`succProbability_bootstrapGame_eq_one`, and `inPhase_encode_add_supp` from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNoise.lean` verbatim (background:
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [LeeLeeLeeKimNo2021], [Hoeffding1963],
[Vershynin2018]):

1. **Decoding-error games (`ckksArcsinBootstrap3ErrorGame`, `ckksArcsinBootstrap5ErrorGame`):**
   sample an integer secret `s_key ← secretLaw`, evaluation keys `keys ← bootstrapKeysLaw ...` at
   top level `ℓ_out + {2, 3} + r + b + s + 1`, a uniform input mask `a` modulo `q₀`, and an integer
   phase `v_in ← inPhaseLaw`; form `ct_in := ⟨a, a * castPoly s_key + castPoly v_in⟩`; run
   `ckksArcsinBootstrap3` or `ckksArcsinBootstrap5` without short-circuiting; and return `true`
   iff some slot `j : Fin (2 ^ m / 2)` exceeds `ε_target` relative to `z j` at scale `Δ_dec`
   (instantiated to `Δ_out * Δ_msg` in the theorems).
2. **Trivial-slot, union-bound, and slot-separation theorems
   (`succProbability_ckksArcsinBootstrap3ErrorGame_{zero,le,eq_one}`,
   `succProbability_ckksArcsinBootstrap5ErrorGame_{zero,le,eq_one}`):** prove exact `0` failure
   probability at `m = 0` (where `Fin (2 ^ 0 / 2)` is empty), bound failure probability via
   `toOuterMeasure_bootstrapGame_bind_le` and `decrypt_ckksArcsinBootstrap{3,5}_error_le` with
   `1 ≤ m →` guards (collapsing the upper bound to `0` at `m = 0`), and prove exact probability
   `1` whenever every supported sample satisfies the decoding bounds for an actual slot vector
   `z_actual` whose `j₀`-th slot is separated from target `z j₀` beyond `ε_target` plus the error
   envelope (requiring input embedding accuracy only at slot `j₀`, and witnessed via a true-target
   additive phase shift on `z = -1 / 2`).
3. **Sub-Gaussian key errors
   (`succProbability_ckksArcsinBootstrap3ErrorGame_le_of_subgaussian`,
   `succProbability_ckksArcsinBootstrap5ErrorGame_le_of_subgaussian`):** specialize the union
   bounds to independent sub-Gaussian coefficient laws via `Probability.PMF.pi` and
   `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`, requiring no positivity premise
   on variance proxies.

## Scope

* **Shared key sampling and no key duplication:** both games sample evaluation keys using
  `bootstrapKeysLaw` directly and peel tails using `toOuterMeasure_bootstrapGame_bind_le` and
  `succProbability_bootstrapGame_eq_one` without duplicating key-sampling or peeling logic.
* **Worst-case error propagation with probabilistic tails:** every key error is controlled
  entrywise in `ℓ_∞` and fed into `decrypt_ckksArcsinBootstrap{3,5}_error_le`, requiring no
  independence across reused keys. Variance-based central-limit analysis, minimax polynomial
  synthesis, RNS execution, computational security assumptions, and runtime claims are out of
  scope.
* **Guard structure:** `[NeZero q₀]` is required by `PMF.uniformOfFintype` in both games and in
  the `zero`/`le`/`le_of_subgaussian` theorems (where `hBv` is absent or guarded on `1 ≤ m →`).
  The union-bound theorems guard all nontrivial algebraic, accuracy, and tail premises on `1 ≤ m →`
  (omitting `1 ≤ m →` on hypotheses already indexed by `Fin (2 ^ m / 2)`) and collapse their
  right-hand side to `0` at `m = 0`. In the `= 1` slot-separation theorems, `hBv : 2 * B_v < q₀` is
  unconditional (so `NeZero q₀` is derived from `hBv`), the witness index `j₀ : Fin (2 ^ m / 2)`
  already implies `1 ≤ m`, and `hin_supp` requires input embedding accuracy only at slot `j₀`
  while keeping the all-index coefficient bound `∀ i`.
* **Total-division convention:** sub-Gaussian tail bounds impose no positivity hypothesis on the
  variance proxies `(σ_* : ℝ≥0)`; at `σ = 0`, Lean's division yields `-t ^ 2 / 0 = 0`, reducing
  each per-coordinate tail to the trivial bound `2 * exp 0 = 2`.
* **Relation to sibling CKKS modules:**
  - `CslibFrontier/Crypto/Computational/RLWE/CKKS/ArcsinEvalMod.lean` defines
    `ckksArcsinBootstrap3`, `ckksArcsinBootstrap5`, and their deterministic worst-case bounds.
  - `CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNoise.lean` defines `bootstrapKeysLaw`
    and treats single-pass `ckksBootstrap`.
  - `CslibFrontier/Crypto/Computational/RLWE/CKKS/MetaBootstrapNoise.lean` treats iterated
    `ckksMetaBootstrap`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap3ErrorGame`: probabilistic decoding-error game for
  `ckksArcsinBootstrap3`.
* `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap5ErrorGame`: probabilistic decoding-error game for
  `ckksArcsinBootstrap5`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksArcsinBootstrap3ErrorGame_zero`: exact `0` failure
  probability of `ckksArcsinBootstrap3ErrorGame` at `m = 0`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksArcsinBootstrap3ErrorGame_le`: generic union bound
  on `ckksArcsinBootstrap3ErrorGame` guarded on `1 ≤ m →`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksArcsinBootstrap3ErrorGame_le_of_subgaussian`:
  independent sub-Gaussian specialization for `ckksArcsinBootstrap3ErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksArcsinBootstrap3ErrorGame_eq_one`: exact `= 1`
  failure probability for `ckksArcsinBootstrap3ErrorGame` under slot separation between `z_actual`
  and `z` at slot `j₀`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksArcsinBootstrap5ErrorGame_zero`: exact `0` failure
  probability of `ckksArcsinBootstrap5ErrorGame` at `m = 0`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksArcsinBootstrap5ErrorGame_le`: generic union bound
  on `ckksArcsinBootstrap5ErrorGame` guarded on `1 ≤ m →`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksArcsinBootstrap5ErrorGame_le_of_subgaussian`:
  independent sub-Gaussian specialization for `ckksArcsinBootstrap5ErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksArcsinBootstrap5ErrorGame_eq_one`: exact `= 1`
  failure probability for `ckksArcsinBootstrap5ErrorGame` under slot separation between `z_actual`
  and `z` at slot `j₀`.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], EUROCRYPT 2021, pp. 618–647, Springer International Publishing,
  2021.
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

/-! ### Decoding-Error Games -/

open Classical in
/-- Probabilistic decoding-error game for `ckksArcsinBootstrap3`: samples integer secret `s_key`,
evaluation keys `keys` from `bootstrapKeysLaw` at top level `ℓ_out + 2 + r + b + s + 1`, a uniform
input mask `a` modulo `q₀`, and an integer phase `v_in ← inPhaseLaw`; encrypts `v_in` as
`⟨a, a * castPoly s_key + castPoly v_in⟩`; runs `ckksArcsinBootstrap3`; and returns `true` iff
some slot `j : Fin (2 ^ m / 2)` exceeds `ε_target` relative to `z j` at scale `Δ_dec`. -/
@[expose] noncomputable def ckksArcsinBootstrap3ErrorGame {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksC2s ksS2c : KeySwitchSpec)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + 2 + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game := do
  let s_key ← secretLaw
  let keys ← bootstrapKeysLaw P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c s_key
    rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q₀) (2 ^ m))
  let v_in ← inPhaseLaw
  let ct_in : Ciphertext (2 ^ m) q₀ :=
    ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩
  let ct_out := ckksArcsinBootstrap3 P keys diags c ct_in
  pure (decide (∃ j : Fin (2 ^ m / 2),
    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec
      (castPoly (q := P.q ℓ_out) s_key) ct_out j - z j‖))

open Classical in
/-- Probabilistic decoding-error game for `ckksArcsinBootstrap5`: samples integer secret `s_key`,
evaluation keys `keys` from `bootstrapKeysLaw` at top level `ℓ_out + 3 + r + b + s + 1`, a uniform
input mask `a` modulo `q₀`, and an integer phase `v_in ← inPhaseLaw`; encrypts `v_in` as
`⟨a, a * castPoly s_key + castPoly v_in⟩`; runs `ckksArcsinBootstrap5`; and returns `true` iff
some slot `j : Fin (2 ^ m / 2)` exceeds `ε_target` relative to `z j` at scale `Δ_dec`. -/
@[expose] noncomputable def ckksArcsinBootstrap5ErrorGame {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksC2s ksS2c : KeySwitchSpec)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + 3 + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game := do
  let s_key ← secretLaw
  let keys ← bootstrapKeysLaw P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c s_key
    rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q₀) (2 ^ m))
  let v_in ← inPhaseLaw
  let ct_in : Ciphertext (2 ^ m) q₀ :=
    ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩
  let ct_out := ckksArcsinBootstrap5 P keys diags c ct_in
  pure (decide (∃ j : Fin (2 ^ m / 2),
    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec
      (castPoly (q := P.q ℓ_out) s_key) ct_out j - z j‖))

/-! ### Shared Private Reductions -/

private theorem arcsin_err_bind_le {m L_top ℓ_out q₀ B_v : ℕ} [NeZero q₀]
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : 1 ≤ m → P.q L_top ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (L_top + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (op : BootstrapKeys P L_top ℓ_out ksC2s ksS2c → Ciphertext (2 ^ m) q₀ →
      Ciphertext (2 ^ m) (P.q ℓ_out))
    (hop_congr : ∀ k₁ k₂ ct_in, (∀ k, k ≤ L_top → k₁.rlk k = k₂.rlk k) →
      k₁.rotC2s = k₂.rotC2s → k₁.ckC2s = k₂.ckC2s → k₁.rotS2c = k₂.rotS2c →
      op k₁ ct_in = op k₂ ct_in)
    {Δ_dec E_msg Δ_msg E_boot ε_target : ℝ} (z : Fin (2 ^ m / 2) → ℂ)
    (hdec : 1 ≤ m → ∀ s_key keys ct_in v_in, ValidBootstrapKeys s_key keys →
      (∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ (B_v : ℤ)) →
      ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in →
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg →
        ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec (castPoly (q := P.q ℓ_out) s_key)
          (op keys ct_in) j - z j‖ ≤ E_msg / Δ_msg + E_boot / Δ_dec)
    (hbudget : 1 ≤ m → E_msg / Δ_msg + E_boot / Δ_dec ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (L_top + 1) → ℝ≥0) (δ_rotC2s : Fin (2 ^ m / 2) → ℝ≥0)
    (δ_ck : ℝ≥0) (δ_rotS2c : Fin (2 ^ m / 2) → ℝ≥0)
    (hs : 1 ≤ m →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : 1 ≤ m → inPhaseLaw.toOuterMeasure {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)} ≤ δ_in)
    (hrlk : 1 ≤ m → ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hrotC2s : ∀ j, (rotC2sErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2s.noiseBound : ℤ)} ≤ δ_rotC2s j)
    (hck : 1 ≤ m → ckC2sErrLaw.toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2s.noiseBound : ℤ)} ≤ δ_ck)
    (hrotS2c : ∀ j, (rotS2cErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksS2c.noiseBound : ℤ)} ≤ δ_rotS2c j) :
    Game.succProbability (do
      let s_key ← secretLaw
      let keys ← bootstrapKeysLaw P L_top ℓ_out ksC2s ksS2c s_key
        rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q₀) (2 ^ m))
      let v_in ← inPhaseLaw
      let ct_in : Ciphertext (2 ^ m) q₀ :=
        ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩
      let ct_out := op keys ct_in
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec
          (castPoly (q := P.q ℓ_out) s_key) ct_out j - z j‖))) ≤
      if 1 ≤ m then
        δ_s + δ_in +
          (∑ k : Fin (L_top + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
          (∑ j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j) +
          (ksC2s.ℓ : ℝ≥0) * δ_ck +
          (∑ j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j)
      else 0 := by
  cases m with
  | zero =>
    have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
      fun _ ⟨j, _⟩ => Fin.elim0 j
    simp only [show ¬ 1 ≤ 0 by decide, ↓reduceIte, Game.succProbability, hfalse, decide_false,
      pmf_norm, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ENNReal.toNNReal_zero, le_rfl]
  | succ m' =>
    have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
    simp only [hm, ↓reduceIte, Game.succProbability]
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine toOuterMeasure_bootstrapGame_bind_le P (hq_c2s hm) (hq_s2c hm) secretLaw rlkErrLaw
      rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw inPhaseLaw _ {true} _ δ_s δ_in δ_rlk δ_rotC2s δ_ck
      δ_rotS2c (hs hm) (hin hm) (hrlk hm) hrotC2s (hck hm) hrotS2c
      (fun _ k₁ k₂ _ _ hrlk hrotC hckC hrotS => by
        simp only [hop_congr k₁ k₂ _ hrlk hrotC hckC hrotS])
      fun s_key keys a v_in hkeys hv_ok => ?_
    obtain ⟨hv_in, hz⟩ := not_not.mp hv_ok
    have hph : (⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩ :
        Ciphertext (2 ^ (m' + 1)) q₀).phase (castPoly (q := q₀) s_key) =
        castPoly (q := q₀) v_in := by
      simp only [Ciphertext.phase]
      ring
    have hno : ¬ ∃ j : Fin (2 ^ (m' + 1) / 2),
        ε_target < ‖decrypt (pow_ne_zero (m' + 1) two_ne_zero) Δ_dec
          (castPoly (q := P.q ℓ_out) s_key)
          (op keys ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩) j - z j‖ :=
      fun ⟨j, hj⟩ => not_le_of_gt hj
        ((hdec hm s_key keys _ v_in hkeys hv_in hph j (hz j)).trans (hbudget hm))
    simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      hno, ↓reduceIte, le_rfl]

private theorem arcsin_mismatch_eq_one {m L_top ℓ_out q₀ B_v : ℕ} [NeZero q₀]
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : P.q L_top ≤ 2 ^ (ksC2s.ℓ * ksC2s.b)) (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (L_top + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (op : BootstrapKeys P L_top ℓ_out ksC2s ksS2c → Ciphertext (2 ^ m) q₀ →
      Ciphertext (2 ^ m) (P.q ℓ_out))
    (hop_congr : ∀ k₁ k₂ ct_in, (∀ k, k ≤ L_top → k₁.rlk k = k₂.rlk k) →
      k₁.rotC2s = k₂.rotC2s → k₁.ckC2s = k₂.ckC2s → k₁.rotS2c = k₂.rotS2c →
      op k₁ ct_in = op k₂ ct_in)
    {Δ_dec E_msg Δ_msg E_boot ε_target : ℝ} (z_actual z : Fin (2 ^ m / 2) → ℂ)
    (j₀ : Fin (2 ^ m / 2))
    (hdec : ∀ s_key keys ct_in v_in, ValidBootstrapKeys s_key keys →
      (∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ (B_v : ℤ)) →
      ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in →
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j₀ - (Δ_msg : ℂ) * z_actual j₀‖ ≤ E_msg →
      ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec (castPoly (q := P.q ℓ_out) s_key)
        (op keys ct_in) j₀ - z_actual j₀‖ ≤ E_msg / Δ_msg + E_boot / Δ_dec)
    (hmismatch : ε_target + (E_msg / Δ_msg + E_boot / Δ_dec) < ‖z_actual j₀ - z j₀‖)
    (hs_supp : ∀ s_key ∈ secretLaw.support, ∀ i : Fin (2 ^ m), |s_key.coeffs i| ≤ P.secretBound)
    (hin_supp : ∀ v_in ∈ inPhaseLaw.support,
      (∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j₀ - (Δ_msg : ℂ) * z_actual j₀‖ ≤ E_msg)
    (hrlk_supp : ∀ k e, e ∈ (rlkErrLaw k).support → ∀ i, |e.coeffs i| ≤ P.kskBound)
    (hrotC2s_supp : ∀ j e, e ∈ (rotC2sErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hck_supp : ∀ e ∈ ckC2sErrLaw.support, ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hrotS2c_supp : ∀ j e, e ∈ (rotS2cErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksS2c.noiseBound) :
    Game.succProbability (do
      let s_key ← secretLaw
      let keys ← bootstrapKeysLaw P L_top ℓ_out ksC2s ksS2c s_key
        rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q₀) (2 ^ m))
      let v_in ← inPhaseLaw
      let ct_in : Ciphertext (2 ^ m) q₀ :=
        ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩
      let ct_out := op keys ct_in
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec
          (castPoly (q := P.q ℓ_out) s_key) ct_out j - z j‖))) = 1 :=
  succProbability_bootstrapGame_eq_one P hq_c2s hq_s2c secretLaw rlkErrLaw rotC2sErrLaw
    ckC2sErrLaw rotS2cErrLaw inPhaseLaw
    {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j₀ - (Δ_msg : ℂ) * z_actual j₀‖ ≤ E_msg)}
    _ hs_supp (fun _ hv => not_not.mpr (hin_supp _ hv))
    hrlk_supp hrotC2s_supp hck_supp hrotS2c_supp
    (fun _ k₁ k₂ _ _ hrlk hrotC hckC hrotS => by
      simp only [hop_congr k₁ k₂ _ hrlk hrotC hckC hrotS])
    fun s_key keys a v_in hkeys hv_ok => by
      obtain ⟨hv_in, hz⟩ := not_not.mp hv_ok
      have hph : (⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩ :
          Ciphertext (2 ^ m) q₀).phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in := by
        simp only [Ciphertext.phase]
        ring
      have herr := hdec s_key keys _ v_in hkeys hv_in hph hz
      have hex : ∃ j : Fin (2 ^ m / 2),
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec (castPoly (q := P.q ℓ_out) s_key)
            (op keys ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩) j - z j‖ :=
        ⟨j₀, norm_sub_triangle_of_lt herr hmismatch⟩
      simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
        decide_eq_false_iff_not, hex, not_true_eq_false, ↓reduceIte, le_rfl]

/-! ### `ckksArcsinBootstrap3` Theorems -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `ckksArcsinBootstrap3ErrorGame` has failure
probability exactly `0` unconditionally. -/
theorem succProbability_ckksArcsinBootstrap3ErrorGame_zero (P : LeveledParams 0)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksC2s ksS2c : KeySwitchSpec)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkErrLaw : Fin (ℓ_out + 2 + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rotC2sErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rotS2cErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (diags : BootstrapDiags 0) (c : Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (ckksArcsinBootstrap3ErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c Δ_dec z ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [ckksArcsinBootstrap3ErrorGame, Game.succProbability, hfalse, decide_false, pmf_norm,
    PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-- Generic union bound on `ckksArcsinBootstrap3ErrorGame`: guards all nontrivial premises on
`1 ≤ m →` and collapses the right-hand side to `0` at `m = 0`. -/
theorem succProbability_ckksArcsinBootstrap3ErrorGame_le {m b s r ℓ_out q₀ B_v : ℕ} [NeZero q₀]
    (hBv : 1 ≤ m → 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : 1 ≤ m → P.q (ℓ_out + 2 + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + 2 + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 1 ≤ m → 0 < B_range) (hΔ_out : 1 ≤ m → 0 < Δ_out) (hΔ_msg : 1 ≤ m → 0 < Δ_msg)
    (hK : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + 2 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : 1 ≤ m → Δ_out * (B_v : ℝ) +
      ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx < (P.q ℓ_out : ℝ) / 2)
    (hbudget : 1 ≤ m → E_msg / Δ_msg +
      ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx / (Δ_out * Δ_msg) ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (ℓ_out + 2 + r + b + s + 1 + 1) → ℝ≥0)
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
    (ckksArcsinBootstrap3ErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability ≤
      if 1 ≤ m then
        δ_s + δ_in +
          (∑ k : Fin (ℓ_out + 2 + r + b + s + 1 + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
          (∑ j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j) +
          (ksC2s.ℓ : ℝ≥0) * δ_ck +
          (∑ j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j)
      else 0 := by
  exact arcsin_err_bind_le P hq_c2s hq_s2c secretLaw rlkErrLaw rotC2sErrLaw ckC2sErrLaw
    rotS2cErrLaw inPhaseLaw (fun keys ct_in => ckksArcsinBootstrap3 P keys diags c ct_in)
    (fun _ _ _ hrlk hrotC hckC hrotS =>
      ckksArcsinBootstrap3_congr_rlk P (fun k _ hk _ => hrlk k hk) hrotC hckC hrotS diags c _)
    z
    (fun hm s_key keys ct_in v_in hkeys hv_in hph j hz =>
      decrypt_ckksArcsinBootstrap3_error_le (hBv hm) P s_key keys hkeys diags c (hBr hm)
        (hΔ_out hm) (hΔ_msg hm) (hK hm) (hdiags hm) (happrox hm) ct_in v_in z hv_in hph
        (hnowrap hm) j hz)
    hbudget δ_s δ_in δ_rlk δ_rotC2s δ_ck δ_rotS2c hs hin hrlk hrotC2s hck hrotS2c

/-- Exponential decoding-failure bound for `ckksArcsinBootstrap3ErrorGame` under independent
sub-Gaussian key-error coefficients via
`Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`. No positivity hypothesis is imposed
on the variance proxies (under Lean's total-division convention, `-t ^ 2 / 0 = 0`, giving
`2 * exp 0 = 2`). Guards nontrivial premises on `1 ≤ m →` and collapses the right-hand side to `0`
at `m = 0`. -/
theorem succProbability_ckksArcsinBootstrap3ErrorGame_le_of_subgaussian {m b s r ℓ_out q₀ B_v : ℕ}
    [NeZero q₀] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hBv : 1 ≤ m → 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : 1 ≤ m → P.q (ℓ_out + 2 + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (val : Ω → ℤ) (μ_rlk : Fin (ℓ_out + 2 + r + b + s + 1 + 1) → Fin (2 ^ m) → PMF Ω)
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
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 1 ≤ m → 0 < B_range) (hΔ_out : 1 ≤ m → 0 < Δ_out) (hΔ_msg : 1 ≤ m → 0 < Δ_msg)
    (hK : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + 2 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : 1 ≤ m → Δ_out * (B_v : ℝ) +
      ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx < (P.q ℓ_out : ℝ) / 2)
    (hbudget : 1 ≤ m → E_msg / Δ_msg +
      ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx / (Δ_out * Δ_msg) ≤ ε_target)
    (δ_s δ_in : ℝ≥0)
    (hs : 1 ≤ m →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : 1 ≤ m → inPhaseLaw.toOuterMeasure {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)} ≤ δ_in) :
    (ckksArcsinBootstrap3ErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotC2s j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μ_ck).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotS2c j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability ≤
      if 1 ≤ m then
        δ_s + δ_in +
          ((∑ k : Fin (ℓ_out + 2 + r + b + s + 1 + 1), P.ksLen k.val) * 2 ^ m : ℕ) *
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
  refine (succProbability_ckksArcsinBootstrap3ErrorGame_le hBv P hq_c2s hq_s2c secretLaw _ _ _ _
    inPhaseLaw diags c hBr hΔ_out hΔ_msg hK hdiags happrox z hnowrap hbudget δ_s δ_in _ _ _ _ hs hin
    (fun hm k => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rlk k) σ_rlk _ (hsub_rlk hm k))
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rotC2s j) σ_rotC2s _ (hsub_rotC2s j))
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val μ_ck σ_ck _ (hsub_ck hm))
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rotS2c j) σ_rotS2c _
      (hsub_rotS2c j))).trans_eq ?_
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
  · simp only [hm, ↓reduceIte]

/-- Exact `= 1` decoding-failure bound for `ckksArcsinBootstrap3ErrorGame`: when all supported
samples satisfy the coefficient bounds and slot-`j₀` embedding accuracy of
`decrypt_ckksArcsinBootstrap3_error_le` for `z_actual`, and `z_actual j₀` is separated from `z j₀`
beyond `ε_target` plus the error envelope, `succProbability = 1`. (Existence of `j₀` implies
`1 ≤ m`.) -/
theorem succProbability_ckksArcsinBootstrap3ErrorGame_eq_one {m b s r ℓ_out q₀ B_v : ℕ}
    (hBv : 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : P.q (ℓ_out + 2 + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + 2 + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + 2 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z_actual z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : Δ_out * (B_v : ℝ) +
      ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j₀ : Fin (2 ^ m / 2))
    (hmismatch : ε_target + (E_msg / Δ_msg +
      ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx / (Δ_out * Δ_msg)) < ‖z_actual j₀ - z j₀‖)
    (hs_supp : ∀ s_key ∈ secretLaw.support, ∀ i : Fin (2 ^ m), |s_key.coeffs i| ≤ P.secretBound)
    (hin_supp : ∀ v_in ∈ inPhaseLaw.support,
      (∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j₀ - (Δ_msg : ℂ) * z_actual j₀‖ ≤ E_msg)
    (hrlk_supp : ∀ k e, e ∈ (rlkErrLaw k).support → ∀ i, |e.coeffs i| ≤ P.kskBound)
    (hrotC2s_supp : ∀ j e, e ∈ (rotC2sErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hck_supp : ∀ e ∈ ckC2sErrLaw.support, ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hrotS2c_supp : ∀ j e, e ∈ (rotS2cErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksS2c.noiseBound) :
    let _ : NeZero q₀ := ⟨(Nat.zero_lt_of_lt hBv).ne'⟩
    (ckksArcsinBootstrap3ErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability =
      1 := by
  have : NeZero q₀ := ⟨(Nat.zero_lt_of_lt hBv).ne'⟩
  exact arcsin_mismatch_eq_one P hq_c2s hq_s2c secretLaw rlkErrLaw rotC2sErrLaw ckC2sErrLaw
    rotS2cErrLaw inPhaseLaw (fun keys ct_in => ckksArcsinBootstrap3 P keys diags c ct_in)
    (fun _ _ _ hrlk hrotC hckC hrotS =>
      ckksArcsinBootstrap3_congr_rlk P (fun k _ hk _ => hrlk k hk) hrotC hckC hrotS diags c _)
    z_actual z j₀
    (fun s_key keys ct_in v_in hkeys hv_in hph hz =>
      decrypt_ckksArcsinBootstrap3_error_le hBv P s_key keys hkeys diags c hBr hΔ_out hΔ_msg
        hK hdiags happrox ct_in v_in z_actual hv_in hph hnowrap j₀ hz)
    hmismatch hs_supp hin_supp hrlk_supp hrotC2s_supp hck_supp hrotS2c_supp

/-! ### `ckksArcsinBootstrap5` Theorems -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `ckksArcsinBootstrap5ErrorGame` has failure
probability exactly `0` unconditionally. -/
theorem succProbability_ckksArcsinBootstrap5ErrorGame_zero (P : LeveledParams 0)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksC2s ksS2c : KeySwitchSpec)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkErrLaw : Fin (ℓ_out + 3 + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rotC2sErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rotS2cErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (diags : BootstrapDiags 0) (c : Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (ckksArcsinBootstrap5ErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c Δ_dec z ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [ckksArcsinBootstrap5ErrorGame, Game.succProbability, hfalse, decide_false, pmf_norm,
    PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-- Generic union bound on `ckksArcsinBootstrap5ErrorGame`: guards all nontrivial premises on
`1 ≤ m →` and collapses the right-hand side to `0` at `m = 0`. -/
theorem succProbability_ckksArcsinBootstrap5ErrorGame_le {m b s r ℓ_out q₀ B_v : ℕ} [NeZero q₀]
    (hBv : 1 ≤ m → 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : 1 ≤ m → P.q (ℓ_out + 3 + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + 3 + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 1 ≤ m → 0 < B_range) (hΔ_out : 1 ≤ m → 0 < Δ_out) (hΔ_msg : 1 ≤ m → 0 < Δ_msg)
    (hK : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + 3 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : 1 ≤ m → Δ_out * (B_v : ℝ) +
      ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx < (P.q ℓ_out : ℝ) / 2)
    (hbudget : 1 ≤ m → E_msg / Δ_msg +
      ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx / (Δ_out * Δ_msg) ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (ℓ_out + 3 + r + b + s + 1 + 1) → ℝ≥0)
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
    (ckksArcsinBootstrap5ErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability ≤
      if 1 ≤ m then
        δ_s + δ_in +
          (∑ k : Fin (ℓ_out + 3 + r + b + s + 1 + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
          (∑ j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j) +
          (ksC2s.ℓ : ℝ≥0) * δ_ck +
          (∑ j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j)
      else 0 := by
  exact arcsin_err_bind_le P hq_c2s hq_s2c secretLaw rlkErrLaw rotC2sErrLaw ckC2sErrLaw
    rotS2cErrLaw inPhaseLaw (fun keys ct_in => ckksArcsinBootstrap5 P keys diags c ct_in)
    (fun _ _ _ hrlk hrotC hckC hrotS =>
      ckksArcsinBootstrap5_congr_rlk P (fun k _ hk _ => hrlk k hk) hrotC hckC hrotS diags c _)
    z
    (fun hm s_key keys ct_in v_in hkeys hv_in hph j hz =>
      decrypt_ckksArcsinBootstrap5_error_le (hBv hm) P s_key keys hkeys diags c (hBr hm)
        (hΔ_out hm) (hΔ_msg hm) (hK hm) (hdiags hm) (happrox hm) ct_in v_in z hv_in hph
        (hnowrap hm) j hz)
    hbudget δ_s δ_in δ_rlk δ_rotC2s δ_ck δ_rotS2c hs hin hrlk hrotC2s hck hrotS2c

/-- Exponential decoding-failure bound for `ckksArcsinBootstrap5ErrorGame` under independent
sub-Gaussian key-error coefficients via
`Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`. No positivity hypothesis is imposed
on the variance proxies (under Lean's total-division convention, `-t ^ 2 / 0 = 0`, giving
`2 * exp 0 = 2`). Guards nontrivial premises on `1 ≤ m →` and collapses the right-hand side to `0`
at `m = 0`. -/
theorem succProbability_ckksArcsinBootstrap5ErrorGame_le_of_subgaussian {m b s r ℓ_out q₀ B_v : ℕ}
    [NeZero q₀] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hBv : 1 ≤ m → 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : 1 ≤ m → P.q (ℓ_out + 3 + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : 1 ≤ m → P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (val : Ω → ℤ) (μ_rlk : Fin (ℓ_out + 3 + r + b + s + 1 + 1) → Fin (2 ^ m) → PMF Ω)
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
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 1 ≤ m → 0 < B_range) (hΔ_out : 1 ≤ m → 0 < Δ_out) (hΔ_msg : 1 ≤ m → 0 < Δ_msg)
    (hK : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + 3 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : 1 ≤ m → Δ_out * (B_v : ℝ) +
      ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx < (P.q ℓ_out : ℝ) / 2)
    (hbudget : 1 ≤ m → E_msg / Δ_msg +
      ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx / (Δ_out * Δ_msg) ≤ ε_target)
    (δ_s δ_in : ℝ≥0)
    (hs : 1 ≤ m →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : 1 ≤ m → inPhaseLaw.toOuterMeasure {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)} ≤ δ_in) :
    (ckksArcsinBootstrap5ErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotC2s j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μ_ck).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotS2c j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability ≤
      if 1 ≤ m then
        δ_s + δ_in +
          ((∑ k : Fin (ℓ_out + 3 + r + b + s + 1 + 1), P.ksLen k.val) * 2 ^ m : ℕ) *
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
  refine (succProbability_ckksArcsinBootstrap5ErrorGame_le hBv P hq_c2s hq_s2c secretLaw _ _ _ _
    inPhaseLaw diags c hBr hΔ_out hΔ_msg hK hdiags happrox z hnowrap hbudget δ_s δ_in _ _ _ _ hs hin
    (fun hm k => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rlk k) σ_rlk _ (hsub_rlk hm k))
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rotC2s j) σ_rotC2s _ (hsub_rotC2s j))
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val μ_ck σ_ck _ (hsub_ck hm))
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val (μ_rotS2c j) σ_rotS2c _
      (hsub_rotS2c j))).trans_eq ?_
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
  · simp only [hm, ↓reduceIte]

/-- Exact `= 1` decoding-failure bound for `ckksArcsinBootstrap5ErrorGame`: when all supported
samples satisfy the coefficient bounds and slot-`j₀` embedding accuracy of
`decrypt_ckksArcsinBootstrap5_error_le` for `z_actual`, and `z_actual j₀` is separated from `z j₀`
beyond `ε_target` plus the error envelope, `succProbability = 1`. (Existence of `j₀` implies
`1 ≤ m`.) -/
theorem succProbability_ckksArcsinBootstrap5ErrorGame_eq_one {m b s r ℓ_out q₀ B_v : ℕ}
    (hBv : 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : P.q (ℓ_out + 3 + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + 3 + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + 3 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z_actual z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : Δ_out * (B_v : ℝ) +
      ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j₀ : Fin (2 ^ m / 2))
    (hmismatch : ε_target + (E_msg / Δ_msg +
      ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
        ε_approx / (Δ_out * Δ_msg)) < ‖z_actual j₀ - z j₀‖)
    (hs_supp : ∀ s_key ∈ secretLaw.support, ∀ i : Fin (2 ^ m), |s_key.coeffs i| ≤ P.secretBound)
    (hin_supp : ∀ v_in ∈ inPhaseLaw.support,
      (∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j₀ - (Δ_msg : ℂ) * z_actual j₀‖ ≤ E_msg)
    (hrlk_supp : ∀ k e, e ∈ (rlkErrLaw k).support → ∀ i, |e.coeffs i| ≤ P.kskBound)
    (hrotC2s_supp : ∀ j e, e ∈ (rotC2sErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hck_supp : ∀ e ∈ ckC2sErrLaw.support, ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hrotS2c_supp : ∀ j e, e ∈ (rotS2cErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksS2c.noiseBound) :
    let _ : NeZero q₀ := ⟨(Nat.zero_lt_of_lt hBv).ne'⟩
    (ckksArcsinBootstrap5ErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability =
      1 := by
  have : NeZero q₀ := ⟨(Nat.zero_lt_of_lt hBv).ne'⟩
  exact arcsin_mismatch_eq_one P hq_c2s hq_s2c secretLaw rlkErrLaw rotC2sErrLaw ckC2sErrLaw
    rotS2cErrLaw inPhaseLaw (fun keys ct_in => ckksArcsinBootstrap5 P keys diags c ct_in)
    (fun _ _ _ hrlk hrotC hckC hrotS =>
      ckksArcsinBootstrap5_congr_rlk P (fun k _ hk _ => hrlk k hk) hrotC hckC hrotS diags c _)
    z_actual z j₀
    (fun s_key keys ct_in v_in hkeys hv_in hph hz =>
      decrypt_ckksArcsinBootstrap5_error_le hBv P s_key keys hkeys diags c hBr hΔ_out hΔ_msg
        hK hdiags happrox ct_in v_in z_actual hv_in hph hnowrap j₀ hz)
    hmismatch hs_supp hin_supp hrlk_supp hrotC2s_supp hck_supp hrotS2c_supp

/-! ### Closed `< 1`, `= 1`, and Boundary Witnesses -/

private def amBit (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def amPolyLaw : PMF (Negacyclic ℤ (2 ^ 1)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 1) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => amBit (ω i)

private theorem amPolyLaw_abs_le {p : Negacyclic ℤ (2 ^ 1)} (hp : p ∈ amPolyLaw.support)
    (i : Fin (2 ^ 1)) : |p.coeffs i| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [amBit]
  cases ω i <;> decide

private noncomputable def amParams : LeveledParams 1 where
  q k := 2 ^ (300 + 240 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 240
  Δ_pos _ := by positivity
  scale_step k := by
    rw [show 300 + 240 * (k + 1) = (300 + 240 * k) + 240 by omega,
      pow_add 2 (300 + 240 * k) 240, Nat.cast_mul, div_mul_eq_div_div,
      div_self (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    ring
  b := 1
  ksLen k := 300 + 240 * k
  q_le_gadget k := by simp
  kskBound := 20
  secretBound := 1
  freshBound := 2

private noncomputable def amCheb : Fin (2 ^ (2 + 0)) → ℝ :=
  ![1 - 33 * Real.pi ^ 2 / 2 ^ 37, 16 * Real.pi ^ 2 / 2 ^ 37, -32 * Real.pi ^ 2 / 2 ^ 37, 0]

private theorem amCheb_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum amCheb y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 78 * y) / ((2 ^ 77 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 17)| ≤ 1 / (2 : ℝ) ^ 52 := by
  set θ : ℝ := Real.pi * (8 * y - 1) / 2 ^ 18
  rw [show (2 * Real.pi * ((2 : ℝ) ^ 78 * y) / ((2 ^ 77 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 17 = θ by
    norm_num [θ]
    ring,
    show chebSum amCheb y = 1 - θ ^ 2 / 2 by
      simp [chebSum, Fin.sum_univ_four, amCheb, Polynomial.Chebyshev.T_zero,
        Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_two, θ]
      ring, abs_sub_comm]
  have hθ : |θ| ≤ 1 / (2 : ℝ) ^ 13 := by
    rw [show θ = Real.pi * (8 * y - 1) / 2 ^ 18 from rfl, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 18)]
    have hy' : |8 * y - 1| ≤ 9 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
    nlinarith [Real.pi_lt_d2, hy', abs_nonneg (8 * y - 1)]
  exact (Real.cos_bound (hθ.trans (by norm_num))).trans
    (by linarith [pow_le_pow_left₀ (abs_nonneg θ) hθ 4])

private theorem am_q_le_gadget (P : LeveledParams 1) (hb : P.b = 1) (k : ℕ) :
    P.q k ≤ 2 ^ (P.ksLen k * 1) := by
  simpa only [hb] using P.q_le_gadget k

private theorem amRat (k : ℕ) : (amParams.q k : ℝ) / (amParams.q (k + 1) : ℝ) = 1 / 2 ^ 240 := by
  linarith [show (2 : ℝ) ^ 240 = (amParams.q k : ℝ) / (amParams.q (k + 1) : ℝ) *
    ((2 : ℝ) ^ 240) ^ 2 from amParams.scale_step k]

private theorem amMulLe (ℓ : ℕ) (hℓ : ℓ ≤ 24) {x : ℝ} (h0 : 0 ≤ x) (hU : x ≤ (2 : ℝ) ^ 230) :
    2 * x ≤ mulRescaleErr amParams ℓ 1 1 x x ∧
      mulRescaleErr amParams ℓ 1 1 x x ≤ (2 + 1 / 1024) * x + 4 := by
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, amRat]
  dsimp only [amParams]
  norm_num
  exact ⟨by nlinarith [sq_nonneg x, show (0 : ℝ) < 2 ^ 240 by positivity],
    by nlinarith [show (ℓ : ℝ) ≤ 24 by exact_mod_cast hℓ,
      mul_le_mul_of_nonneg_right hU h0, show (0 : ℝ) < 2 ^ 240 by positivity]⟩

private theorem amEvLe (deg : ℕ) (hdeg : deg = 2 ∨ deg = 3) :
    let L := 1 + deg + 17 + 2 + 0 + 1
    let ks : ℝ := ((2 ^ 1 : ℕ) : ℝ) * (amParams.ksLen L : ℝ) * ((2 ^ 1 : ℕ) : ℝ) *
      ((2 ^ 1 - 1 : ℕ) : ℝ) * 20
    let E_c2s := 2 * (((2 ^ 1 / 2 : ℕ) : ℝ) * 2 * (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 78) +
      (|amParams.Δ L / (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 78)| * ((2 ^ 1 / 2 : ℕ) : ℝ) +
        ((2 ^ 1 / 2 : ℕ) : ℝ) * 2) * ks) + ks
    let E0 := ckksChebBSGSErr amParams 2 0 (1 + deg + 17) E_c2s amCheb +
      amParams.Δ (1 + deg + 17) * (1 / (2 : ℝ) ^ 52)
    0 ≤ doubleAngleErr amParams 17 (1 + deg) E0 ∧
      doubleAngleErr amParams 17 (1 + deg) E0 ≤ (2 : ℝ) ^ 226 := by
  intro L ks E_c2s E0
  have hM : ∑ i : Fin 4, |amCheb i| ≤ 2 := by
    rw [show ∑ i : Fin 4, |amCheb i| = |1 - 33 * Real.pi ^ 2 / 2 ^ 37| +
      |16 * Real.pi ^ 2 / 2 ^ 37| + |-32 * Real.pi ^ 2 / 2 ^ 37| by
        simp [Fin.sum_univ_four, amCheb],
      abs_of_nonneg (by nlinarith [Real.pi_pos, Real.pi_lt_four]),
      abs_of_nonneg (by positivity), abs_of_nonpos (by nlinarith [sq_nonneg Real.pi])]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hbt : 0 ≤ babyTableErr amParams E_c2s 2 (1 + deg + 17 + 1) ∧
      babyTableErr amParams E_c2s 2 (1 + deg + 17 + 1) ≤ 2 ^ 187 := by
    rcases hdeg with rfl | rfl <;>
      simp only [babyTableErr, dropErr, mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, amRat,
        E_c2s, ks, L] <;>
      dsimp only [amParams] <;> norm_num
  have ht : amParams.Δ (1 + deg + 17) * (1 / (2 : ℝ) ^ 52) = 2 ^ 188 := by norm_num [amParams]
  have hE0_lo : (2 : ℝ) ^ 188 ≤ E0 := ht.symm.le.trans (le_add_of_nonneg_left
    (ckksChebBSGSErr_pos amParams 2 0 (1 + deg + 17) E_c2s amCheb).le)
  have hE0_hi : E0 ≤ 2 ^ 190 := by
    simp only [E0, ckksChebBSGSErr, bsgsRecErr, Fin.cast_eq_self, Nat.reducePow, linCombErr,
      rescaleNoise, rescaleNoiseOfBound, amRat, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ∀ k, amParams.Δ k = (2 : ℝ) ^ 240 from fun _ => rfl,
      show amParams.secretBound = 1 from rfl]
    norm_num
    nlinarith [hM, hbt.1, hbt.2,
      Finset.sum_nonneg (s := Finset.univ) fun (i : Fin 4) _ => abs_nonneg (amCheb i)]
  refine ⟨doubleAngleErr_nonneg amParams 17 (1 + deg) (by linarith),
    (doubleAngleErr_le_pow_mul amParams (α := 17 / 4) (E_max := 2 ^ 230) (by norm_num) 17 (1 + deg)
      (by linarith) (by linarith) fun k hk x hlo hhi => ?_).trans (by linarith)⟩
  have hm := amMulLe (1 + deg + k) (by omega) (by linarith) hhi
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private theorem amPolyErrsLe {E : ℝ} (h0 : 0 ≤ E) (hhi : E ≤ (2 : ℝ) ^ 226) :
    (0 ≤ ckksArcsinPoly3Err amParams 1 E ∧ ckksArcsinPoly3Err amParams 1 E ≤ (2 : ℝ) ^ 228) ∧
    (0 ≤ ckksArcsinPoly5Err amParams 1 E ∧ ckksArcsinPoly5Err amParams 1 E ≤ (2 : ℝ) ^ 228) := by
  have h3 : ckksArcsinPoly3Err amParams 1 E ≤ ckksArcsinPoly3Err amParams 1 (2 ^ 226) := by
    simp only [ckksArcsinPoly3Err, mulRescaleErr, dropErr, linCombErr, rescaleNoise,
      rescaleNoiseOfBound, amRat, Fin.sum_univ_one, Matrix.cons_val_zero]
    dsimp only [amParams]
    gcongr
  have h5 : ckksArcsinPoly5Err amParams 1 E ≤ ckksArcsinPoly5Err amParams 1 (2 ^ 226) := by
    simp only [ckksArcsinPoly5Err, mulRescaleErr, dropErr, linCombErr, rescaleNoise,
      rescaleNoiseOfBound, amRat, Fin.sum_univ_one, Matrix.cons_val_zero]
    dsimp only [amParams]
    gcongr
  simp only [ckksArcsinPoly3Err, ckksArcsinPoly5Err, mulRescaleErr, dropErr, linCombErr,
    rescaleNoise, rescaleNoiseOfBound, amRat, Fin.sum_univ_one, Matrix.cons_val_zero] at h3 h5 ⊢
  dsimp only [amParams] at h3 h5 ⊢
  exact ⟨⟨by positivity, h3.trans (by norm_num)⟩, ⟨by positivity, h5.trans (by norm_num)⟩⟩

private theorem amBootErrLt :
    ckksArcsinBootstrap3Err amParams 2 0 17 1 (2 ^ 77) (2 ^ 67)
        ⟨1, amParams.ksLen 23, 20⟩ ⟨1, amParams.ksLen 1, 20⟩
        amCheb ((2 : ℝ) ^ 78) ((2 : ℝ) ^ 180) 2 2 (1 / (2 : ℝ) ^ 52) < (2 : ℝ) ^ 245 ∧
      ckksArcsinBootstrap5Err amParams 2 0 17 1 (2 ^ 77) (2 ^ 67)
        ⟨1, amParams.ksLen 24, 20⟩ ⟨1, amParams.ksLen 1, 20⟩
        amCheb ((2 : ℝ) ^ 78) ((2 : ℝ) ^ 180) 2 2 (1 / (2 : ℝ) ^ 52) < (2 : ℝ) ^ 245 := by
  have hsc : (2 : ℝ) ^ 180 * ((2 ^ 77 : ℕ) / (2 * Real.pi)) / 2 ^ 240 ≤ 2 ^ 17 / 6 := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith [Real.pi_gt_three] : (6 : ℝ) ≤ 2 * Real.pi)) (by positivity)).trans_eq
      (by norm_num)
  have hbr (k : ℕ) (c M : ℝ) (hc : 0 ≤ c) (hM : M ≤ 2) {Ea : ℝ} (hEa : 0 ≤ Ea ∧ Ea ≤ 2 ^ 228)
      (hk : c * (63 / 10 : ℝ) ^ (2 * k) < 2 ^ 12)
      (hp : (2 ^ 67 : ℝ) ^ (2 * k + 1) / (2 ^ 77 : ℝ) ^ (2 * k) ≤ 2 ^ 27) :
      4 * (M * 2 ^ 240 + Ea) + (2 ^ 180 * (2 ^ 77 / (2 * Real.pi)) / 2 ^ 240 + 2) * 86400 +
        2 * (2 ^ 180 * (2 ^ 77 / (2 * Real.pi)) / 2 ^ 240 * Ea) + 2 ^ 181 * (c * (2 * Real.pi) ^
          (2 * k) * ((2 ^ 67 : ℝ) ^ (2 * k + 1) / (2 ^ 77 : ℝ) ^ (2 * k))) < 2 ^ 245 := by
    have hrem : c * (2 * Real.pi) ^ (2 * k) *
        ((2 ^ 67 : ℝ) ^ (2 * k + 1) / (2 ^ 77 : ℝ) ^ (2 * k)) < 2 ^ 39 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith [Real.pi_lt_d2] : 2 * Real.pi ≤ 63 / 10) (2 * k)) hc)
        hp (by positivity) (by positivity)).trans_lt
        (by nlinarith [hk, (by norm_num : (0 : ℝ) < 2 ^ 27)])
    linarith [mul_le_mul hsc hEa.2 hEa.1 (by positivity), hEa.2, hrem]
  refine ⟨lt_of_eq_of_lt (by
      simp only [ckksArcsinBootstrap3Err, amParams, abs_div, abs_mul, abs_pow,
        abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_ofNat,
        Nat.cast_one, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv,
        one_mul, mul_one]
      ring) (hbr 2 (3 / 40) (7 / 6) (by norm_num) (by norm_num)
      (amPolyErrsLe (amEvLe 2 (Or.inl rfl)).1 (amEvLe 2 (Or.inl rfl)).2).1 (by norm_num)
      (by norm_num)),
    lt_of_eq_of_lt (by
      simp only [ckksArcsinBootstrap5Err, amParams, abs_div, abs_mul, abs_pow,
        abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_ofNat,
        Nat.cast_one, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv,
        one_mul, mul_one]
      ring) (hbr 3 (5 / 112) (149 / 120) (by norm_num) (by norm_num)
      (amPolyErrsLe (amEvLe 3 (Or.inr rfl)).1 (amEvLe 3 (Or.inr rfl)).2).2 (by norm_num)
      (by norm_num))⟩

private noncomputable def amDiags (L : ℕ) : BootstrapDiags 1 :=
  ⟨fun hi k => encode (by decide) (amParams.Δ L / (2 * (2 : ℝ) ^ 78)) fun j =>
      (slotToCoeffMat 1 hi).conjTranspose j (j + k),
   fun hi k => encode (by decide) ((2 : ℝ) ^ 180 * (((2 ^ 77 : ℕ) : ℝ) / (2 * Real.pi)) /
      amParams.Δ 1) fun j => slotToCoeffMat 1 hi j (j + k)⟩

private theorem amDiags_valid (L : ℕ) : ValidBootstrapDiags
    (amParams.Δ L / (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 78))
    ((2 : ℝ) ^ 180 * (((2 ^ 77 : ℕ) : ℝ) / (2 * Real.pi)) / amParams.Δ 1) 2 2 (amDiags L) :=
  ⟨fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) _ _ _).trans (by norm_num),
   fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) _ _ _).trans (by norm_num)⟩

private theorem amTailLtOne (L : ℕ) (hL : L ≤ 25) :
    ((0 : ℝ≥0) + 0 +
      ((∑ k : Fin L, amParams.ksLen k.val) * 2 ^ 1 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((20 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      ((2 ^ 1 / 2) * amParams.ksLen (L - 1) * 2 ^ 1 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((20 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      (amParams.ksLen (L - 1) * 2 ^ 1 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((20 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2))) +
      ((2 ^ 1 / 2) * amParams.ksLen 1 * 2 ^ 1 : ℕ) *
        Real.toNNReal (2 * Real.exp (-((20 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) < 1 := by
  have hsum : (∑ k : Fin L, (amParams.ksLen k.val : ℝ)) ≤ 25 * 6100 := by
    exact_mod_cast (Finset.sum_le_card_nsmul Finset.univ (fun k : Fin L => amParams.ksLen k.val)
      6100 fun k _ => show 300 + 240 * k.val ≤ 6100 by omega).trans (by
        simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
          Nat.mul_le_mul_right 6100 hL)
  have htop : (amParams.ksLen (L - 1) : ℝ) ≤ 6100 := by
    exact_mod_cast (show 300 + 240 * (L - 1) ≤ 6100 by omega)
  have hexp : Real.exp (-(441 / 2)) ≤ (1 / 2 : ℝ) ^ 220 := Real.exp_le_half_pow 220 (by norm_num)
  rw [← NNReal.coe_lt_coe]
  push_cast
  simp only [zero_add, one_mul, Real.coe_toNNReal _ (mul_nonneg zero_le_two (Real.exp_nonneg _)),
    show (amParams.ksLen 1 : ℝ) = 540 by norm_num [amParams],
    show (-(21 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) = -(441 / 2) by norm_num]
  nlinarith [hsum, htop, hexp, Real.exp_nonneg (-(441 / 2)),
    show (0 : ℝ) < (1 / 2 : ℝ) ^ 220 by positivity]

private theorem amShiftedInPhase_supp {v : Negacyclic ℤ (2 ^ 1)}
    (hv : v ∈ (amPolyLaw.map fun e =>
      encode (m := 1) (by decide) ((2 : ℝ) ^ 66) (fun _ => (-1 / 2 : ℂ)) +
        (((2 * 2 ^ 66 : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ 1)) + e)).support) :
    (∀ i : Fin (2 ^ 1), |v.coeffs i| ≤ (2 ^ 67 : ℕ)) ∧
    ∀ j : Fin (2 ^ 1 / 2),
      ‖embedInt (pow_ne_zero 1 two_ne_zero) v j - (((2 : ℝ) ^ 66 : ℝ) : ℂ) * (3 / 2 : ℂ)‖ ≤ 3 := by
  obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
  have hslot (j : Fin (2 ^ 1 / 2)) :
      ‖embedInt (pow_ne_zero 1 two_ne_zero)
        (encode (by decide) ((2 : ℝ) ^ 66) (fun _ => (-1 / 2 : ℂ)) +
          (((2 * 2 ^ 66 : ℕ) : ℤ) • 1 + e)) j - (((2 : ℝ) ^ 66 : ℝ) : ℂ) * (3 / 2 : ℂ)‖ ≤ 3 := by
    rw [show embedInt (pow_ne_zero 1 two_ne_zero)
        (encode (by decide) ((2 : ℝ) ^ 66) (fun _ => (-1 / 2 : ℂ)) +
          (((2 * 2 ^ 66 : ℕ) : ℤ) • 1 + e)) j - (((2 : ℝ) ^ 66 : ℝ) : ℂ) * (3 / 2 : ℂ) =
        embedInt (pow_ne_zero 1 two_ne_zero)
          (encode (by decide) ((2 : ℝ) ^ 66) (fun _ => (-1 / 2 : ℂ)) + e) j -
          (((2 : ℝ) ^ 66 : ℝ) : ℂ) * (-1 / 2 : ℂ) by
      have hsh : embedInt (pow_ne_zero 1 two_ne_zero)
          (((2 * 2 ^ 66 : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ 1))) j =
          ((((2 * 2 ^ 66 : ℕ) : ℤ) : ℝ) : ℂ) := by
        have h := real_shift_slot_eq (m := 1) (x := fun _ => 0) (Δ := 1)
          ((2 * 2 ^ 66 : ℕ) : ℤ) j
        simpa only [Pi.zero_apply, Complex.ofReal_zero, zero_add, Complex.ofReal_one, inv_one,
          one_mul, div_one] using h
      simp only [map_add, Pi.add_apply, hsh]
      push_cast
      ring]
    exact (norm_embedInt_encode_add_sub_le_of_coeff_le (by decide) ((2 : ℝ) ^ 66) (B := 1) _ e
      (fun i => by exact_mod_cast amPolyLaw_abs_le he i) j).trans (by norm_num)
  refine ⟨fun i => (Int.cast_le (R := ℝ)).mp ?_, hslot⟩
  simpa only [Int.cast_abs, Int.cast_natCast] using
    (abs_coeffs_int_le_of_approx (by decide) (by positivity) _ (fun _ => (3 / 2 : ℂ)) (M := 3 / 2)
      (fun _ => by norm_num) hslot i).trans (by norm_num)

-- W1a: Non-degenerate `m = 1` sub-Gaussian witnesses (`σ = 1`, fair `±1` coins, `kskBound = 20`,
-- `b = 2, s = 0, r = 17, ℓ_out = 1`, `q₀ = 2 ^ 77 < 2 ^ 540 = amParams.q 1`, `Δ_msg = 2 ^ 66`,
-- `B_v = 2 ^ 67`, `Δ_out = 2 ^ 180`, `ε_target = 3 / 4`), proving `succProbability < 1` for both
-- `ckksArcsinBootstrap3ErrorGame` and `ckksArcsinBootstrap5ErrorGame` alongside strict analytic
-- gains `septic < quintic < cubic`.
private example :
    let P := amParams
    let q₀ : ℕ := 2 ^ 77
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (1 : ℂ)
    let inLaw := amPolyLaw.map (encode (m := 1) (by decide) ((2 : ℝ) ^ 66) z + ·)
    q₀ < P.q 1 ∧
      (5 / 112 : ℝ) * (2 * Real.pi) ^ 6 * ((2 ^ 67 : ℕ) : ℝ) ^ 7 / (q₀ : ℝ) ^ 6 <
        (3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * ((2 ^ 67 : ℕ) : ℝ) ^ 5 / (q₀ : ℝ) ^ 4 ∧
      (3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * ((2 ^ 67 : ℕ) : ℝ) ^ 5 / (q₀ : ℝ) ^ 4 <
        (2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2)) * ((2 ^ 67 : ℕ) : ℝ) ^ 3 ∧
      (ckksArcsinBootstrap3ErrorGame P 2 0 17 1 q₀ ⟨1, P.ksLen 23, 20⟩ ⟨1, P.ksLen 1, 20⟩
        amPolyLaw (fun _ => amPolyLaw) (fun _ => amPolyLaw) amPolyLaw (fun _ => amPolyLaw)
        inLaw (amDiags 23) amCheb ((2 : ℝ) ^ 180 * (2 : ℝ) ^ 66) z (3 / 4)).succProbability <
        1 ∧
      (ckksArcsinBootstrap5ErrorGame P 2 0 17 1 q₀ ⟨1, P.ksLen 24, 20⟩ ⟨1, P.ksLen 1, 20⟩
        amPolyLaw (fun _ => amPolyLaw) (fun _ => amPolyLaw) amPolyLaw (fun _ => amPolyLaw)
        inLaw (amDiags 24) amCheb ((2 : ℝ) ^ 180 * (2 : ℝ) ^ 66) z (3 / 4)).succProbability <
        1 := by
  intro P q₀ z inLaw
  have hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  let u := PMF.uniformOfFintype Bool
  obtain ⟨hE3, hE5⟩ := amBootErrLt
  have hθ : 2 * Real.pi * ((2 ^ 67 : ℕ) : ℝ) ≤ (q₀ : ℝ) := by
    norm_num [q₀]
    nlinarith [Real.pi_lt_four]
  have h540 : (2 : ℝ) ^ 249 < (P.q 1 : ℝ) := by
    rw [show P.q 1 = 2 ^ (300 + 240 * 1) from rfl, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by decide)
  have hq1 : (2 : ℝ) ^ 180 * ((2 ^ 67 : ℕ) : ℝ) + (2 : ℝ) ^ 245 < (P.q 1 : ℝ) / 2 := by
    linarith [h540, (by norm_num : (2 : ℝ) ^ 180 * ((2 ^ 67 : ℕ) : ℝ) + 2 ^ 245 < 2 ^ 249 / 2)]
  have hK : ((2 ^ 67 : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ 1 * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 78 := by norm_num [P, amParams, q₀]
  have hbud : (3 : ℝ) / 2 ^ 66 + (2 : ℝ) ^ 245 / (2 ^ 180 * 2 ^ 66) ≤ 3 / 4 := by norm_num
  have hs0 : amPolyLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr fun i => amPolyLaw_abs_le hp i).le
  have hi0 : inLaw.toOuterMeasure {v | ¬ ((∀ i : Fin (2 ^ 1), |v.coeffs i| ≤ (2 ^ 67 : ℕ)) ∧
      ∀ j, ‖embedInt (pow_ne_zero 1 two_ne_zero) v j - (((2 : ℝ) ^ 66 : ℝ) : ℂ) * z j‖ ≤ 3)} ≤
      0 := (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
    not_not.mpr (inPhase_encode_add_supp (by decide) (by positivity)
      (fun _ he i => amPolyLaw_abs_le he i) (fun _ => by norm_num [z]) (by norm_num)
      (by norm_num) hp)).le
  have hbd3 := succProbability_ckksArcsinBootstrap3ErrorGame_le_of_subgaussian (m := 1) (b := 2)
    (s := 0) (r := 17) (ℓ_out := 1) (q₀ := q₀) (B_v := 2 ^ 67) (fun _ => by norm_num [q₀]) P
    (ksC2s := ⟨1, P.ksLen 23, 20⟩) (ksS2c := ⟨1, P.ksLen 1, 20⟩)
    (fun _ => am_q_le_gadget P rfl (1 + 2 + 17 + 2 + 0 + 1))
    (fun _ => am_q_le_gadget P rfl 1) amPolyLaw inLaw amBit
    (fun _ _ => u) (fun _ _ => u) (fun _ => u) (fun _ _ => u) 1 1 1 1
    (fun _ _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (amDiags 23) amCheb
    (B_range := (2 : ℝ) ^ 78) (Δ_out := (2 : ℝ) ^ 180) (Δ_msg := (2 : ℝ) ^ 66) (E_msg := 3)
    (ε_target := 3 / 4) (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (fun _ => hK) (fun _ => amDiags_valid 23) (fun _ => amCheb_approx) z
    (fun _ => by linarith [hE3, hq1])
    (fun _ => by linarith [div_le_div_of_nonneg_right hE3.le (by positivity : (0 : ℝ) ≤ 2 ^ 246)])
    0 0 (fun _ => hs0) (fun _ => hi0)
  have hbd5 := succProbability_ckksArcsinBootstrap5ErrorGame_le_of_subgaussian (m := 1) (b := 2)
    (s := 0) (r := 17) (ℓ_out := 1) (q₀ := q₀) (B_v := 2 ^ 67) (fun _ => by norm_num [q₀]) P
    (ksC2s := ⟨1, P.ksLen 24, 20⟩) (ksS2c := ⟨1, P.ksLen 1, 20⟩)
    (fun _ => am_q_le_gadget P rfl (1 + 3 + 17 + 2 + 0 + 1))
    (fun _ => am_q_le_gadget P rfl 1) amPolyLaw inLaw amBit
    (fun _ _ => u) (fun _ _ => u) (fun _ => u) (fun _ _ => u) 1 1 1 1
    (fun _ _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (amDiags 24) amCheb
    (B_range := (2 : ℝ) ^ 78) (Δ_out := (2 : ℝ) ^ 180) (Δ_msg := (2 : ℝ) ^ 66) (E_msg := 3)
    (ε_target := 3 / 4) (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (fun _ => hK) (fun _ => amDiags_valid 24) (fun _ => amCheb_approx) z
    (fun _ => by linarith [hE5, hq1])
    (fun _ => by linarith [div_le_div_of_nonneg_right hE5.le (by positivity : (0 : ℝ) ≤ 2 ^ 246)])
    0 0 (fun _ => hs0) (fun _ => hi0)
  simp only [show ((Probability.PMF.pi fun _ : Fin (2 ^ 1) => u).map
      fun ω => Negacyclic.ofCoeffs fun i => amBit (ω i)) = amPolyLaw from rfl,
    le_rfl, ↓reduceIte] at hbd3 hbd5
  exact ⟨Nat.cast_lt.mp ((by norm_num [q₀] : (q₀ : ℝ) < (2 : ℝ) ^ 249).trans h540),
    scaledArcsin5_bound_lt_arcsin3_bound (by positivity) hθ,
    scaledArcsin3_bound_lt_sin_bound (by positivity) hθ,
    lt_of_le_of_lt hbd3 (amTailLtOne 24 (by decide)),
    lt_of_le_of_lt hbd5 (amTailLtOne 25 (by decide))⟩

-- W1b: Exact `= 1` true-target additive error-shift witnesses for both
-- `ckksArcsinBootstrap3ErrorGame` and `ckksArcsinBootstrap5ErrorGame` at `m = 1`
-- (target message `z = -1 / 2`, additive phase shift `((2 * 2 ^ 66 : ℕ) : ℤ) • 1 + e`,
-- effective slot value `z_actual = 3 / 2`, `ε_target = 3 / 4`).
private example :
    let P := amParams
    let q₀ : ℕ := 2 ^ 77
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (-1 / 2 : ℂ)
    let sh : Negacyclic ℤ (2 ^ 1) := ((2 * 2 ^ 66 : ℕ) : ℤ) • 1
    let inLaw := amPolyLaw.map fun e => encode (m := 1) (by decide) ((2 : ℝ) ^ 66) z + (sh + e)
    (ckksArcsinBootstrap3ErrorGame P 2 0 17 1 q₀ ⟨1, P.ksLen 23, 20⟩ ⟨1, P.ksLen 1, 20⟩
      amPolyLaw (fun _ => amPolyLaw) (fun _ => amPolyLaw) amPolyLaw (fun _ => amPolyLaw)
      inLaw (amDiags 23) amCheb ((2 : ℝ) ^ 180 * (2 : ℝ) ^ 66) z (3 / 4)).succProbability = 1 ∧
    (ckksArcsinBootstrap5ErrorGame P 2 0 17 1 q₀ ⟨1, P.ksLen 24, 20⟩ ⟨1, P.ksLen 1, 20⟩
      amPolyLaw (fun _ => amPolyLaw) (fun _ => amPolyLaw) amPolyLaw (fun _ => amPolyLaw)
      inLaw (amDiags 24) amCheb ((2 : ℝ) ^ 180 * (2 : ℝ) ^ 66) z (3 / 4)).succProbability = 1 := by
  intro P q₀ z sh inLaw
  let z_actual : Fin (2 ^ 1 / 2) → ℂ := fun _ => (3 / 2 : ℂ)
  obtain ⟨hE3, hE5⟩ := amBootErrLt
  have hnorm : ‖z_actual ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ = 2 := by
    change ‖(3 / 2 : ℂ) - (-1 / 2)‖ = 2
    rw [show (3 / 2 : ℂ) - (-1 / 2) = (2 : ℂ) by ring, Complex.norm_ofNat]
  have h540 : (2 : ℝ) ^ 249 < (P.q 1 : ℝ) := by
    rw [show P.q 1 = 2 ^ (300 + 240 * 1) from rfl, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by decide)
  have hq1 : (2 : ℝ) ^ 180 * ((2 ^ 67 : ℕ) : ℝ) + (2 : ℝ) ^ 245 < (P.q 1 : ℝ) / 2 := by
    linarith [h540, (by norm_num : (2 : ℝ) ^ 180 * ((2 ^ 67 : ℕ) : ℝ) + 2 ^ 245 < 2 ^ 249 / 2)]
  have hmis : (3 / 4 : ℝ) + ((3 : ℝ) / 2 ^ 66 + (2 : ℝ) ^ 245 / (2 ^ 180 * 2 ^ 66)) < 2 := by
    norm_num
  have hK : ((2 ^ 67 : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ 1 * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 78 := by norm_num [P, amParams, q₀]
  have hdiv3 := div_lt_div_of_pos_right hE3 (by positivity : (0 : ℝ) < 2 ^ 180 * 2 ^ 66)
  have hdiv5 := div_lt_div_of_pos_right hE5 (by positivity : (0 : ℝ) < 2 ^ 180 * 2 ^ 66)
  have hs : ∀ s ∈ amPolyLaw.support, ∀ i : Fin (2 ^ 1), |s.coeffs i| ≤ P.secretBound :=
    fun _ hp i => amPolyLaw_abs_le hp i
  have hk : ∀ e ∈ amPolyLaw.support, ∀ i : Fin (2 ^ 1), |e.coeffs i| ≤ 20 :=
    fun _ hp i => (amPolyLaw_abs_le hp i).trans (by decide)
  have hq23 : P.q (1 + 2 + 17 + 2 + 0 + 1) ≤ 2 ^ (P.ksLen 23 * 1) := by
    rw [show 1 + 2 + 17 + 2 + 0 + 1 = 23 by decide]
    exact am_q_le_gadget P rfl 23
  have hq24 : P.q (1 + 3 + 17 + 2 + 0 + 1) ≤ 2 ^ (P.ksLen 24 * 1) := by
    rw [show 1 + 3 + 17 + 2 + 0 + 1 = 24 by decide]
    exact am_q_le_gadget P rfl 24
  exact ⟨succProbability_ckksArcsinBootstrap3ErrorGame_eq_one (m := 1) (b := 2) (s := 0) (r := 17)
    (ℓ_out := 1) (q₀ := q₀) (B_v := 2 ^ 67) (by norm_num [q₀]) P
    (ksC2s := ⟨1, P.ksLen 23, 20⟩) (ksS2c := ⟨1, P.ksLen 1, 20⟩) hq23
    (am_q_le_gadget P rfl 1) amPolyLaw (fun _ => amPolyLaw) (fun _ => amPolyLaw) amPolyLaw
    (fun _ => amPolyLaw) inLaw (amDiags 23) amCheb (B_range := (2 : ℝ) ^ 78)
    (Δ_out := (2 : ℝ) ^ 180) (Δ_msg := (2 : ℝ) ^ 66) (E_msg := 3) (ε_target := 3 / 4)
    (by positivity) (by positivity) (by positivity) hK (amDiags_valid 23) amCheb_approx z_actual z
    (by linarith [hE3, hq1]) ⟨0, by decide⟩
    (lt_of_lt_of_le (by linarith [hdiv3, hmis]) hnorm.symm.le)
    hs (fun _ hv => ⟨(amShiftedInPhase_supp hv).1, (amShiftedInPhase_supp hv).2 ⟨0, by decide⟩⟩)
    (fun _ => hk) (fun _ => hk) hk (fun _ => hk),
    succProbability_ckksArcsinBootstrap5ErrorGame_eq_one (m := 1) (b := 2) (s := 0) (r := 17)
    (ℓ_out := 1) (q₀ := q₀) (B_v := 2 ^ 67) (by norm_num [q₀]) P
    (ksC2s := ⟨1, P.ksLen 24, 20⟩) (ksS2c := ⟨1, P.ksLen 1, 20⟩) hq24
    (am_q_le_gadget P rfl 1) amPolyLaw (fun _ => amPolyLaw) (fun _ => amPolyLaw) amPolyLaw
    (fun _ => amPolyLaw) inLaw (amDiags 24) amCheb (B_range := (2 : ℝ) ^ 78)
    (Δ_out := (2 : ℝ) ^ 180) (Δ_msg := (2 : ℝ) ^ 66) (E_msg := 3) (ε_target := 3 / 4)
    (by positivity) (by positivity) (by positivity) hK (amDiags_valid 24) amCheb_approx z_actual z
    (by linarith [hE5, hq1]) ⟨0, by decide⟩
    (lt_of_lt_of_le (by linarith [hdiv5, hmis]) hnorm.symm.le)
    hs (fun _ hv => ⟨(amShiftedInPhase_supp hv).1, (amShiftedInPhase_supp hv).2 ⟨0, by decide⟩⟩)
    (fun _ => hk) (fun _ => hk) hk (fun _ => hk)⟩

-- W2: Closed `m = 0` boundary witness dropping live `δ_* = 1` tail bounds to exact `= 0`
-- (and `≤ 0`) for both `ckksArcsinBootstrap3ErrorGame` and `ckksArcsinBootstrap5ErrorGame`.
private example :
    let P0 : LeveledParams 0 :=
      ⟨fun _ => 3, fun _ => by decide, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       1, fun _ => 2, fun _ => by decide, 0, 0, 0⟩
    let ks : KeySwitchSpec := ⟨0, 0, 0⟩
    let μ0 : PMF (Negacyclic ℤ (2 ^ 0)) := PMF.pure 0
    let d0 : BootstrapDiags 0 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (1 + 1)) → ℝ := fun _ => 0
    let z0 : Fin (2 ^ 0 / 2) → ℂ := Fin.elim0
    (ckksArcsinBootstrap3ErrorGame P0 1 1 2 0 2 ks ks μ0 (fun _ => μ0) (fun _ => μ0) μ0
      (fun _ => μ0) μ0 d0 c0 0 z0 0).succProbability = 0 ∧
    (ckksArcsinBootstrap3ErrorGame P0 1 1 2 0 2 ks ks μ0 (fun _ => μ0) (fun _ => μ0) μ0
      (fun _ => μ0) μ0 d0 c0 0 z0 0).succProbability ≤ 0 ∧
    (ckksArcsinBootstrap5ErrorGame P0 1 1 2 0 2 ks ks μ0 (fun _ => μ0) (fun _ => μ0) μ0
      (fun _ => μ0) μ0 d0 c0 0 z0 0).succProbability = 0 ∧
    (ckksArcsinBootstrap5ErrorGame P0 1 1 2 0 2 ks ks μ0 (fun _ => μ0) (fun _ => μ0) μ0
      (fun _ => μ0) μ0 d0 c0 0 z0 0).succProbability ≤ 0 := by
  intro P0 ks μ0 d0 c0 z0
  have hab : ∀ {p : Prop}, 1 ≤ 0 → p := fun h => absurd h (by decide)
  refine ⟨succProbability_ckksArcsinBootstrap3ErrorGame_zero P0 1 1 2 0 2 ks ks μ0
      (fun _ => μ0) (fun _ => μ0) μ0 (fun _ => μ0) μ0 d0 c0 0 z0 0, ?_,
    succProbability_ckksArcsinBootstrap5ErrorGame_zero P0 1 1 2 0 2 ks ks μ0
      (fun _ => μ0) (fun _ => μ0) μ0 (fun _ => μ0) μ0 d0 c0 0 z0 0, ?_⟩
  · simpa only [zero_mul, show ¬ 1 ≤ 0 by decide, ↓reduceIte] using
      succProbability_ckksArcsinBootstrap3ErrorGame_le (m := 0) (b := 1) (s := 1) (r := 2)
        (ℓ_out := 0) (q₀ := 2) (B_v := 0) hab P0 hab hab μ0 (fun _ => μ0) (fun _ => μ0) μ0
        (fun _ => μ0) μ0 d0 c0 (B_range := 0) (Δ_out := 0) (ε_c2s := 0) (ε_s2c := 0)
        (ε_approx := 0) (Δ_msg := 0) (E_msg := 0) (ε_target := 0)
        hab hab hab hab hab hab z0 hab hab 1 1 (fun _ => 1) (fun _ => 1) 1 (fun _ => 1)
        hab hab hab (fun j => Fin.elim0 j) hab (fun j => Fin.elim0 j)
  · simpa only [zero_mul, show ¬ 1 ≤ 0 by decide, ↓reduceIte] using
      succProbability_ckksArcsinBootstrap5ErrorGame_le (m := 0) (b := 1) (s := 1) (r := 2)
        (ℓ_out := 0) (q₀ := 2) (B_v := 0) hab P0 hab hab μ0 (fun _ => μ0) (fun _ => μ0) μ0
        (fun _ => μ0) μ0 d0 c0 (B_range := 0) (Δ_out := 0) (ε_c2s := 0) (ε_s2c := 0)
        (ε_approx := 0) (Δ_msg := 0) (E_msg := 0) (ε_target := 0)
        hab hab hab hab hab hab z0 hab hab 1 1 (fun _ => 1) (fun _ => 1) 1 (fun _ => 1)
        hab hab hab (fun j => Fin.elim0 j) hab (fun j => Fin.elim0 j)

end Cslib.Crypto.RLWE.CKKS
