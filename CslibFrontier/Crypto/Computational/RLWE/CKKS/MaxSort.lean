/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Basic
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SignApprox
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homomorphic CKKS Absolute Value, Compare-Swap, Tournament Max, and Bitonic Sort

Composes the iterative cubic sign and ReLU approximations in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean` with Batcher's bitonic sorting
network (`CslibFrontier/Algorithms/Lean/Sort/Bitonic/Correctness.lean`) to obtain deterministic
worst-case canonical-embedding error bounds for homomorphic absolute value, compare-swap,
tournament maximum, and bitonic sorting in leveled CKKS (background: [CheonKimKimSong2017],
[LeeLeeLeeKimNo2021], [Batcher1968]):

1. **Real approximations and domain invariance** (`absApprox`, `maxApprox`, `minApprox`,
   `abs_absApprox_sub_abs_le`, `maxApprox_minApprox_mem_Icc`, `abs_maxApprox_sub_max_le`,
   `abs_minApprox_sub_min_le`): because `(1 + cubicSignStep^[k] (a - b)) / 2 ∈ [0, 1]` whenever
   `|a - b| ≤ 1`, both `maxApprox k a b` and `minApprox k a b` are convex combinations of `a` and
   `b` and therefore lie in `[min a b, max a b]`. Inputs in `[-1 / 2, 1 / 2]` stay in
   `[-1 / 2, 1 / 2]` at arbitrary circuit depth with no domain drift, and error bounds require no
   separation gap on `|x|` or `|a - b|`.
2. **Homomorphic absolute value and single-ReLU compare-swap** (`ckksAbs`, `ckksCompareSwap`):
   `ckksAbs` consumes `1 + 3 * k` levels; `ckksCompareSwap` consumes `1 + 3 * (k + 1)` levels and
   evaluates `ckksRelu` once on `ct_a - ct_b` to return both `(min, max)` approximations.
3. **Tournament maximum** (`ckksTournamentMax`): binary-tree reduction over
   `BitonicSort.arity r = 2 ^ r` ciphertexts stored in `Vector`, consuming `r * (1 + 3 * (k + 1))`
   levels and tracking one `ckksRelu` per node, with approximation error bounded by `r` times the
   single-step ReLU error against `Finset.univ.sup'`.
4. **Batcher bitonic merge and sort** (`BitonicSort.numBitonicLayers`, `ckksBitonicCompareLayer`,
   `ckksBitonicMerge`, `ckksBitonicSort`): `Vector`-backed sorting network over `2 ^ r`
   ciphertexts. Each compare layer materializes the `(min, max)` pair `Vector` before projecting
   the two halves so `.1` and `.2` do not recompute `ckksCompareSwap`. The total multiplicative
   depth is `BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))`, where
   `2 * BitonicSort.numBitonicLayers r = r * (r + 1)` (`BitonicSort.two_mul_numBitonicLayers`).
   `decrypt_ckksBitonicSort_error_le` bounds every decrypted entry and slot against
   `BitonicSort.sort id r ascending` (which is monotone/antitone by
   `BitonicSort.monotone_sort`/`BitonicSort.antitone_sort` and preserves the input multiset by
   `BitonicSort.sort_perm`).

## Scope

* All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on real slot vectors.
  No separation gap hypothesis is required on inputs.
* Homomorphic operations are kept unexposed (matching `ckksRelu` in
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean`), with public unfolding identities
  (`ckksAbs_def`, `ckksCompareSwap_def`, `ckksTournamentMax_zero`, `ckksTournamentMax_succ`,
  `ckksBitonicCompareLayer_def`, `ckksBitonicMerge_zero`, `ckksBitonicMerge_succ`,
  `ckksBitonicSort_zero`, `ckksBitonicSort_succ`), while all real approximations
  and `*Err` bounds are `@[expose]` so ordinary `module` clients can unfold concrete budgets.
* Multi-ciphertext layers return `Vector` so repeated indexing reads stored ciphertexts instead of
  recomputing earlier layers.
* Relinearization-key validity `P.ValidRelinKeys s_key rlk` is guarded on `n ≠ 0 →` for
  `ckksBitonicCompareLayer_phase_and_error_le` and on `r ≠ 0 →` for `ckksTournamentMax*`,
  `ckksBitonicMerge*`, and `ckksBitonicSort*`; `hx` (on `*_phase_and_error_le`) and `hk₁` (on
  `decrypt_*`) are likewise guarded on `r ≠ 0 →`.
* Concrete non-degenerate `m = 2` witnesses live in `CslibFrontierTests.Crypto.CKKS`
  (reusing its shared leveled fixture); this module retains only fixture-free universal
  `n = 0` and `r = 0` boundary witnesses.
* Bootstrapping between layers, composite minimax sign approximations, non-power-of-two padding,
  and probabilistic noise bounds are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.absApprox`, `Cslib.Crypto.RLWE.CKKS.maxApprox`,
  `Cslib.Crypto.RLWE.CKKS.minApprox`: uniform cubic-sign approximations to `|x|`, `max a b`, and
  `min a b`.
* `Cslib.Crypto.RLWE.CKKS.ckksAbs`, `Cslib.Crypto.RLWE.CKKS.ckksAbsErr`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompareSwap`, `Cslib.Crypto.RLWE.CKKS.ckksCompareSwapErr`:
  homomorphic absolute value and single-ReLU compare-swap with tracked error bounds.
* `Cslib.Crypto.RLWE.CKKS.tournamentMaxApprox`, `Cslib.Crypto.RLWE.CKKS.ckksTournamentMax`,
  `Cslib.Crypto.RLWE.CKKS.ckksTournamentMaxErr`: depth-`r` tournament maximum and error bound.
* `Cslib.Crypto.RLWE.CKKS.bitonicCompareLayerApprox`,
  `Cslib.Crypto.RLWE.CKKS.bitonicMergeApprox`, `Cslib.Crypto.RLWE.CKKS.bitonicSortApprox`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicCompareLayer`, `Cslib.Crypto.RLWE.CKKS.ckksBitonicMerge`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicMergeErr`, `Cslib.Crypto.RLWE.CKKS.ckksBitonicSort`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicSortErr`: Batcher bitonic merge and sorting network.

## Main results

* `Cslib.Crypto.RLWE.CKKS.abs_absApprox_sub_abs_le`,
  `Cslib.Crypto.RLWE.CKKS.maxApprox_minApprox_mem_Icc`,
  `Cslib.Crypto.RLWE.CKKS.abs_maxApprox_sub_max_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_minApprox_sub_min_le`: uniform approximation and convex-combination
  bounds without separation gaps.
* `Cslib.Crypto.RLWE.CKKS.ckksAbs_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksAbs_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompareSwap_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksCompareSwap_error_le`: phase and decryption bounds for
  absolute value and compare-swap.
* `Cslib.Crypto.RLWE.CKKS.ckksTournamentMax_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksTournamentMax_error_le`: phase and decryption bounds for the
  depth-`r` tournament maximum against `Finset.univ.sup'`.
* `Cslib.Crypto.RLWE.CKKS.ckksBitonicCompareLayer_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicMerge_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksBitonicSort_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksBitonicSort_error_le`: phase and decryption bounds for
  homomorphic Batcher bitonic sorting against `BitonicSort.sort`.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], AFIPS Conference
  Proceedings, vol. 32, pp. 307–314, 1968.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624,
  pp. 409–437, Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], Advances in Cryptology – EUROCRYPT 2021, pp. 618–647, Springer,
  2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib Cslib.ForMathlib.Polynomial.Chebyshev

/-! ### 1. Real Approximations and Convex-Combination Domain Invariance -/

/-- Absolute-value approximation `x * cubicSignStep^[k] x`. -/
@[expose] noncomputable def absApprox (k : ℕ) (x : ℝ) : ℝ :=
  x * cubicSignStep^[k] x

/-- Maximum approximation `b + reluApprox k (a - b)`. -/
@[expose] noncomputable def maxApprox (k : ℕ) (a b : ℝ) : ℝ :=
  b + reluApprox k (a - b)

/-- Minimum approximation `a - reluApprox k (a - b)`. -/
@[expose] noncomputable def minApprox (k : ℕ) (a b : ℝ) : ℝ :=
  a - reluApprox k (a - b)

/-- Uniform absolute-value bound on all of `[-1, 1]` (no gap hypothesis on `|x|`): for
`1 / 2 ≤ (11 / 8) ^ k₁ * δ`, `absApprox (k₁ + k₂) x` is within
`max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))` of `|x|`. -/
theorem abs_absApprox_sub_abs_le {k₁ k₂ : ℕ} {δ x : ℝ}
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (hx : |x| ≤ 1) :
    |absApprox (k₁ + k₂) x - abs x| ≤ max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
  have hr := abs_reluApprox_sub_max_le (k₂ := k₂) hk₁ hx
  have heq : absApprox (k₁ + k₂) x - |x| = 2 * (reluApprox (k₁ + k₂) x - max x 0) := by
    rw [absApprox, reluApprox]
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp, max_eq_left hp]
      ring
    · rw [abs_of_nonpos hn, max_eq_right hn]
      ring
  rw [heq, abs_mul, abs_two]
  linarith

/-- Whenever `|a - b| ≤ 1`, both `maxApprox k a b` and `minApprox k a b` are convex combinations of
`a` and `b`, hence lie in `[min a b, max a b]`. -/
theorem maxApprox_minApprox_mem_Icc (k : ℕ) {a b : ℝ} (hab : |a - b| ≤ 1) :
    maxApprox k a b ∈ Set.Icc (min a b) (max a b) ∧
      minApprox k a b ∈ Set.Icc (min a b) (max a b) := by
  have hs := abs_le.mp (abs_cubicSignStep_iter_le_one k hab)
  have hw0 : 0 ≤ (1 + cubicSignStep^[k] (a - b)) / 2 := by linarith
  have hw1 : (1 + cubicSignStep^[k] (a - b)) / 2 ≤ 1 := by linarith
  set w := (1 + cubicSignStep^[k] (a - b)) / 2
  have hmax : maxApprox k a b = w * a + (1 - w) * b := by
    rw [maxApprox, reluApprox]
    ring
  have hmin : minApprox k a b = (1 - w) * a + w * b := by
    rw [minApprox, reluApprox]
    ring
  have hml := min_le_left a b
  have hmr := min_le_right a b
  have hxl := le_max_left a b
  have hxr := le_max_right a b
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private theorem abs_maxApprox_minApprox_le (k : ℕ) {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hab : |a - b| ≤ 1) : |maxApprox k a b| ≤ M ∧ |minApprox k a b| ≤ M := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := maxApprox_minApprox_mem_Icc k hab
  rw [abs_le] at ha hb ⊢
  refine ⟨⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (le_min ha.1 hb.1).trans h1
  · exact h2.trans (max_le ha.2 hb.2)
  · exact (le_min ha.1 hb.1).trans h3
  · exact h4.trans (max_le ha.2 hb.2)

/-- Uniform `max` approximation bound on `|a - b| ≤ 1` (no gap hypothesis on `|a - b|`). -/
theorem abs_maxApprox_sub_max_le {k₁ k₂ : ℕ} {δ a b : ℝ}
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (hab : |a - b| ≤ 1) :
    |maxApprox (k₁ + k₂) a b - max a b| ≤ (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
  have heq : maxApprox (k₁ + k₂) a b - max a b = reluApprox (k₁ + k₂) (a - b) - max (a - b) 0 := by
    rw [maxApprox]
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  rw [heq]
  exact abs_reluApprox_sub_max_le hk₁ hab

/-- Uniform `min` approximation bound on `|a - b| ≤ 1` (no gap hypothesis on `|a - b|`). -/
theorem abs_minApprox_sub_min_le {k₁ k₂ : ℕ} {δ a b : ℝ}
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (hab : |a - b| ≤ 1) :
    |minApprox (k₁ + k₂) a b - min a b| ≤ (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
  have heq : minApprox (k₁ + k₂) a b - min a b = -(reluApprox (k₁ + k₂) (a - b) - max (a - b) 0)
      := by
    rw [minApprox]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
  rw [heq, abs_neg]
  exact abs_reluApprox_sub_max_le hk₁ hab

private theorem abs_maxApprox_minApprox_lip {k₁ k₂ : ℕ} {δ a b a' b' D : ℝ}
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (hab : |a - b| ≤ 1)
    (ha : |a - a'| ≤ D) (hb : |b - b'| ≤ D) :
    |maxApprox (k₁ + k₂) a b - max a' b'| ≤
        D + (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) ∧
      |minApprox (k₁ + k₂) a b - min a' b'| ≤
        D + (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
  have h1 := abs_maxApprox_sub_max_le (k₂ := k₂) hk₁ hab
  have h2 := abs_minApprox_sub_min_le (k₂ := k₂) hk₁ hab
  have hmx := (abs_max_sub_max_le_max a b a' b').trans (max_le ha hb)
  have hmn := (abs_min_sub_min_le_max a b a' b').trans (max_le ha hb)
  exact ⟨(abs_sub_le (maxApprox (k₁ + k₂) a b) (max a b) (max a' b')).trans (by linarith),
    (abs_sub_le (minApprox (k₁ + k₂) a b) (min a b) (min a' b')).trans (by linarith)⟩

private theorem norm_embed_sub_le {m ℓ : ℕ} (P : LeveledParams m) {v₁ v₂ : Negacyclic ℤ (2 ^ m)}
    {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {E₁ E₂ : ℝ}
    (h₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * (t₁ j : ℂ)‖ ≤ E₁)
    (h₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ ℓ : ℂ) * (t₂ j : ℂ)‖ ≤ E₂)
    (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ - v₂) j - (P.Δ ℓ : ℂ) * ((t₁ j - t₂ j : ℝ) : ℂ)‖ ≤
      E₁ + E₂ := by
  rw [map_sub, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add (h₁ j) (h₂ j))

private theorem norm_embed_add_le {m ℓ : ℕ} (P : LeveledParams m) {v₁ v₂ : Negacyclic ℤ (2 ^ m)}
    {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {E₁ E₂ : ℝ}
    (h₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * (t₁ j : ℂ)‖ ≤ E₁)
    (h₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ ℓ : ℂ) * (t₂ j : ℂ)‖ ≤ E₂)
    (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ + v₂) j - (P.Δ ℓ : ℂ) * ((t₁ j + t₂ j : ℝ) : ℂ)‖ ≤
      E₁ + E₂ := by
  rw [map_add, Pi.add_apply, Complex.ofReal_add, mul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (h₁ j) (h₂ j))

private theorem abs_sub_le_one_of_half {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    |a - b| ≤ 1 := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

private noncomputable def castCtVec {m n ℓ₁ ℓ₂ : ℕ} (P : LeveledParams m) (h : ℓ₁ = ℓ₂)
    (cts : Vector (Ciphertext (2 ^ m) (P.q ℓ₁)) n) : Vector (Ciphertext (2 ^ m) (P.q ℓ₂)) n :=
  congrArg (fun q => Vector (Ciphertext (2 ^ m) q) n) (congrArg P.q h) ▸ cts

private theorem castCtVec_phase_and_err {m n ℓ₁ ℓ₂ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} (h : ℓ₁ = ℓ₂)
    (cts : Vector (Ciphertext (2 ^ m) (P.q ℓ₁)) n) {vs : Fin n → Negacyclic ℤ (2 ^ m)}
    {t : Fin n → Fin (2 ^ m / 2) → ℝ} {E : ℝ}
    (hph : ∀ p, (cts.get p).phase (castPoly (q := P.q ℓ₁) s_key) = castPoly (q := P.q ℓ₁) (vs p))
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j -
      (P.Δ ℓ₁ : ℂ) * (t p j : ℂ)‖ ≤ E) (p : Fin n) :
    ((castCtVec P h cts).get p).phase (castPoly (q := P.q ℓ₂) s_key) =
        castPoly (q := P.q ℓ₂) (vs p) ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j - (P.Δ ℓ₂ : ℂ) * (t p j : ℂ)‖ ≤ E := by
  subst h
  exact ⟨hph p, hE p⟩

private theorem castCtVec_get {m n ℓ₁ ℓ₂ : ℕ} (P : LeveledParams m) (h : ℓ₁ = ℓ₂)
    (v : Vector (Ciphertext (2 ^ m) (P.q ℓ₁)) n) (p : Fin n) :
    (castCtVec P h v).get p = congrArg P.q h ▸ v.get p := by
  subst h
  rfl

private theorem castCtVec_eq_ofFn {m n ℓ₁ ℓ₂ : ℕ} (P : LeveledParams m) (h : ℓ₁ = ℓ₂)
    (v : Vector (Ciphertext (2 ^ m) (P.q ℓ₁)) n) :
    castCtVec P h v = Vector.ofFn fun i => congrArg P.q h ▸ v.get i :=
  Vector.ext fun i hi => by simpa [Vector.get] using castCtVec_get P h v ⟨i, hi⟩

private theorem castCtVec_sub_eq_ofFn {m n n' ℓ₁ ℓ₂ : ℕ} (P : LeveledParams m) (h : ℓ₁ = ℓ₂)
    (v : Vector (Ciphertext (2 ^ m) (P.q ℓ₁)) n) (f : Fin n' → Fin n) :
    Vector.ofFn ((castCtVec P h v).get ∘ f) =
      Vector.ofFn fun i => congrArg P.q h ▸ v.get (f i) :=
  Vector.ext fun i hi => by simpa [Vector.get] using castCtVec_get P h v (f ⟨i, hi⟩)

private theorem subCtVec_phase_and_err {m n n' ℓ₁ ℓ₂ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} (h : ℓ₁ = ℓ₂)
    (cts : Vector (Ciphertext (2 ^ m) (P.q ℓ₁)) n) {vs : Fin n → Negacyclic ℤ (2 ^ m)}
    {t : Fin n → Fin (2 ^ m / 2) → ℝ} {E : ℝ} (f : Fin n' → Fin n)
    (hph : ∀ p, (cts.get p).phase (castPoly (q := P.q ℓ₁) s_key) = castPoly (q := P.q ℓ₁) (vs p))
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j -
      (P.Δ ℓ₁ : ℂ) * (t p j : ℂ)‖ ≤ E) :
    (∀ p, ((Vector.ofFn ((castCtVec P h cts).get ∘ f)).get p).phase
        (castPoly (q := P.q ℓ₂) s_key) = castPoly (q := P.q ℓ₂) ((vs ∘ f) p)) ∧
      (∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) ((vs ∘ f) p) j -
        (P.Δ ℓ₂ : ℂ) * ((t ∘ f) p j : ℂ)‖ ≤ E) := by
  have hc := castCtVec_phase_and_err P h cts hph hE
  refine ⟨fun p => ?_, fun p => (hc (f p)).2⟩
  rw [Vector.get_ofFn]
  exact (hc (f p)).1

/-! ### 2. Homomorphic Absolute Value and Single-ReLU Compare-Swap -/

/-- Homomorphic absolute value on `[-1, 1]`: multiplies `ct` (dropped `3 * k` levels) by
`ckksIterSign P rlk k (ℓ + 1) ct`, moving from level `ℓ + 1 + 3 * k` to level `ℓ`. -/
noncomputable def ckksAbs {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * k))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  materializeCiphertext
    (mulRescale P rlk ℓ (ckksDropLevels P (3 * k) (ℓ + 1) ct) (ckksIterSign P rlk k (ℓ + 1) ct))

/-- Unfolding identity for `ckksAbs`. -/
theorem ckksAbs_def {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * k))) :
    ckksAbs P rlk k ℓ ct = materializeCiphertext (mulRescale P rlk ℓ
      (ckksDropLevels P (3 * k) (ℓ + 1) ct) (ckksIterSign P rlk k (ℓ + 1) ct)) := by
  rw [ckksAbs]

/-- `ckksAbs` depends on `rlk` only at active levels `[ℓ + 1, ℓ + 1 + 3 * k]`. -/
theorem ckksAbs_congr_rlk {m : ℕ} (P : LeveledParams m)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)} (k ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * k)))
    (h : ∀ j, ℓ + 1 ≤ j → j ≤ ℓ + 1 + 3 * k → rlk₁ j = rlk₂ j) :
    ckksAbs P rlk₁ k ℓ ct = ckksAbs P rlk₂ k ℓ ct := by
  simp only [ckksAbs, mulRescale, h (ℓ + 1) le_rfl (by omega),
    ckksIterSign_congr_rlk P k (ℓ + 1) ct fun j hlo hhi => h j (by omega) (by omega)]

/-- Canonical-embedding error bound tracked along `ckksAbs` from input error `E`. -/
@[expose] noncomputable def ckksAbsErr {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ) (E : ℝ) : ℝ :=
  mulRescaleErr P ℓ 1 1 (dropLevelsErr P 1 (3 * k) (ℓ + 1) E) (ckksIterSignErr P k (ℓ + 1) E)

/-- Phase and canonical-embedding error bound for `ckksAbs` on `[-1, 1]`. -/
theorem ckksAbs_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * k))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1 + 3 * k)) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * k)) v_in)
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 1 + 3 * k) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksAbs P rlk k ℓ ct).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (absApprox k (x j) : ℂ)‖ ≤ ckksAbsErr P k ℓ E_in := by
  obtain ⟨v₁, hp₁, he₁⟩ := ckksDropLevels_phase_and_error_le P (3 * k) (ℓ + 1)
    (fun _ => hrlk.secret_le) ct v_in x (fun _ => hx) hph hE
  obtain ⟨v₂, hp₂, he₂⟩ := ckksIterSign_phase_and_error_le P s_key rlk k (ℓ + 1)
    (fun _ => hrlk) ct v_in x hph hx hE
  obtain ⟨v', hp', he'⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk _ _ v₁ v₂
    (fun j => (x j : ℂ)) (fun j => (cubicSignStep^[k] (x j) : ℂ))
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx j)
    (fun j => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        abs_cubicSignStep_iter_le_one k (hx j))
    hp₁ hp₂ he₁ he₂
  exact ⟨v', by rwa [ckksAbs, materializeCiphertext_eq],
    fun j => by simpa only [ckksAbsErr, absApprox, Complex.ofReal_mul] using he' j⟩

/-- Decrypted homomorphic absolute value on all of `[-1, 1]` (no gap hypothesis on `|x j|`). -/
theorem decrypt_ckksAbs_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k₁ k₂ ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k₁ + k₂)))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂))) v_in)
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 1 + 3 * (k₁ + k₂)) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ + ckksAbsErr P (k₁ + k₂) ℓ E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksAbs P rlk (k₁ + k₂) ℓ ct) j - ((|x j| : ℝ) : ℂ)‖ ≤
      ckksAbsErr P (k₁ + k₂) ℓ E_in / P.Δ ℓ + max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
  have h := ckksAbs_phase_and_error_le P s_key rlk (k₁ + k₂) ℓ hrlk ct v_in x hph hx hE
  refine decrypt_real_approx_le P h (fun j' => ?_) (by rwa [mul_one]) j
    (by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_absApprox_sub_abs_le (k₂ := k₂) hk₁ (hx j))
  rw [absApprox, abs_mul]
  nlinarith [abs_nonneg (x j'), abs_nonneg (cubicSignStep^[k₁ + k₂] (x j')), hx j',
    abs_cubicSignStep_iter_le_one (k₁ + k₂) (hx j')]

/-- Single-ReLU homomorphic compare-swap from level `ℓ + 1 + 3 * (k + 1)` to level `ℓ`: computes
`d := ckksRelu P rlk k ℓ (ct_a - ct_b)` once and returns `(min, max)` approximations
`(drop ct_a - d, drop ct_b + d)`. -/
noncomputable def ckksCompareSwap {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) :
    Ciphertext (2 ^ m) (P.q ℓ) × Ciphertext (2 ^ m) (P.q ℓ) :=
  let d := ckksRelu P rlk k ℓ (materializeCiphertext (ct_a - ct_b))
  let h : ℓ + 1 + 3 * (k + 1) = ℓ + (1 + 3 * (k + 1)) := add_assoc _ _ _
  (materializeCiphertext (ckksDropLevels P (1 + 3 * (k + 1)) ℓ (congrArg P.q h ▸ ct_a) - d),
    materializeCiphertext (ckksDropLevels P (1 + 3 * (k + 1)) ℓ (congrArg P.q h ▸ ct_b) + d))

/-- Unfolding identity for `ckksCompareSwap`. -/
theorem ckksCompareSwap_def {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) :
    let d := ckksRelu P rlk k ℓ (materializeCiphertext (ct_a - ct_b))
    let h : ℓ + 1 + 3 * (k + 1) = ℓ + (1 + 3 * (k + 1)) := add_assoc _ _ _
    ckksCompareSwap P rlk k ℓ ct_a ct_b =
      (materializeCiphertext (ckksDropLevels P (1 + 3 * (k + 1)) ℓ (congrArg P.q h ▸ ct_a) - d),
       materializeCiphertext
         (ckksDropLevels P (1 + 3 * (k + 1)) ℓ (congrArg P.q h ▸ ct_b) + d)) := by
  rw [ckksCompareSwap]

/-- `ckksCompareSwap` depends on `rlk` only at active levels `[ℓ + 1, ℓ + 1 + 3 * (k + 1)]`. -/
theorem ckksCompareSwap_congr_rlk {m : ℕ} (P : LeveledParams m)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)} (k ℓ : ℕ)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1))))
    (h : ∀ j, ℓ + 1 ≤ j → j ≤ ℓ + 1 + 3 * (k + 1) → rlk₁ j = rlk₂ j) :
    ckksCompareSwap P rlk₁ k ℓ ct_a ct_b = ckksCompareSwap P rlk₂ k ℓ ct_a ct_b := by
  simp only [ckksCompareSwap, ckksRelu_congr_rlk P k ℓ _ h]

/-- Canonical-embedding error bound tracked along `ckksCompareSwap` from input errors `E_a, E_b`.
-/
@[expose] noncomputable def ckksCompareSwapErr {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ)
    (E_a E_b : ℝ) : ℝ :=
  max (dropLevelsErr P 1 (1 + 3 * (k + 1)) ℓ E_a) (dropLevelsErr P 1 (1 + 3 * (k + 1)) ℓ E_b) +
    ckksReluErr P k ℓ (E_a + E_b)

/-- Phase and error bound for `ckksCompareSwap`: `.1` approximates `minApprox (k + 1) a b` and
`.2` approximates `maxApprox (k + 1) a b`, both within `ckksCompareSwapErr P k ℓ E_a E_b`. -/
theorem ckksCompareSwap_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1))))
    (v_a v_b : Negacyclic ℤ (2 ^ m)) (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b : ℝ}
    (hph_a : ct_a.phase (castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) v_a)
    (hph_b : ct_b.phase (castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) v_b)
    (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1) (hab : ∀ j, |a j - b j| ≤ 1)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j -
      (P.Δ (ℓ + 1 + 3 * (k + 1)) : ℂ) * (a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
      (P.Δ (ℓ + 1 + 3 * (k + 1)) : ℂ) * (b j : ℂ)‖ ≤ E_b) :
    let res := ckksCompareSwap P rlk k ℓ ct_a ct_b
    (∃ v_min : Negacyclic ℤ (2 ^ m),
      res.1.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v_min ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_min j -
        (P.Δ ℓ : ℂ) * (minApprox (k + 1) (a j) (b j) : ℂ)‖ ≤ ckksCompareSwapErr P k ℓ E_a E_b) ∧
    (∃ v_max : Negacyclic ℤ (2 ^ m),
      res.2.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v_max ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_max j -
        (P.Δ ℓ : ℂ) * (maxApprox (k + 1) (a j) (b j) : ℂ)‖ ≤ ckksCompareSwapErr P k ℓ E_a E_b) :=
  by
  have hsub : (ct_a - ct_b).phase (castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) (v_a - v_b) := by
    rw [Ciphertext.phase_sub, hph_a, hph_b, map_sub]
  obtain ⟨v_d, hp_d, he_d⟩ := ckksRelu_phase_and_error_le P s_key rlk k ℓ hrlk (ct_a - ct_b)
    (v_a - v_b) (fun j => a j - b j) hsub hab (norm_embed_sub_le P hE_a hE_b)
  obtain ⟨hpa0, hea0⟩ := phase_cast_level P (add_assoc ℓ 1 (3 * (k + 1))) hph_a hE_a
  obtain ⟨hpb0, heb0⟩ := phase_cast_level P (add_assoc ℓ 1 (3 * (k + 1))) hph_b hE_b
  obtain ⟨va', hpa', hea'⟩ := ckksDropLevels_phase_and_error_le P (1 + 3 * (k + 1)) ℓ
    (fun _ => hrlk.secret_le) _ v_a a (fun _ => ha) hpa0 hea0
  obtain ⟨vb', hpb', heb'⟩ := ckksDropLevels_phase_and_error_le P (1 + 3 * (k + 1)) ℓ
    (fun _ => hrlk.secret_le) _ v_b b (fun _ => hb) hpb0 heb0
  refine ⟨⟨va' - v_d, by
        dsimp only [ckksCompareSwap]
        rw [materializeCiphertext_eq, materializeCiphertext_eq,
          Ciphertext.phase_sub, hpa', hp_d, map_sub],
      fun j => (norm_embed_sub_le P hea' he_d j).trans (add_le_add (le_max_left _ _) le_rfl)⟩,
    ⟨vb' + v_d, by
        dsimp only [ckksCompareSwap]
        rw [materializeCiphertext_eq, materializeCiphertext_eq,
          Ciphertext.phase_add, hpb', hp_d, map_add],
      fun j => (norm_embed_add_le P heb' he_d j).trans (add_le_add (le_max_right _ _) le_rfl)⟩⟩

/-- Decrypted homomorphic compare-swap on `|a j| ≤ 1`, `|b j| ≤ 1`, `|a j - b j| ≤ 1` (no gap
hypothesis on `|a j - b j|`). -/
theorem decrypt_ckksCompareSwap_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k₁ k₂ ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))))
    (v_a v_b : Negacyclic ℤ (2 ^ m)) (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b δ : ℝ}
    (hph_a : ct_a.phase (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) v_a)
    (hph_b : ct_b.phase (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) v_b)
    (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1) (hab : ∀ j, |a j - b j| ≤ 1)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j -
      (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1)) : ℂ) * (a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
      (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1)) : ℂ) * (b j : ℂ)‖ ≤ E_b)
    (hnowrap : P.Δ ℓ + ckksCompareSwapErr P (k₁ + k₂) ℓ E_a E_b < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    let res := ckksCompareSwap P rlk (k₁ + k₂) ℓ ct_a ct_b
    let ε := ckksCompareSwapErr P (k₁ + k₂) ℓ E_a E_b / P.Δ ℓ +
      (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) res.1 j -
        ((min (a j) (b j) : ℝ) : ℂ)‖ ≤ ε ∧
      ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) res.2 j -
        ((max (a j) (b j) : ℝ) : ℂ)‖ ≤ ε := by
  obtain ⟨hmin, hmax⟩ := ckksCompareSwap_phase_and_error_le P s_key rlk (k₁ + k₂) ℓ hrlk ct_a ct_b
    v_a v_b a b hph_a hph_b ha hb hab hE_a hE_b
  have hmn := abs_minApprox_sub_min_le (k₂ := k₂ + 1) hk₁ (hab j)
  have hmx := abs_maxApprox_sub_max_le (k₂ := k₂ + 1) hk₁ (hab j)
  rw [← add_assoc] at hmn hmx
  exact ⟨decrypt_real_approx_le P hmin
      (fun j' => (abs_maxApprox_minApprox_le _ (ha j') (hb j') (hab j')).2) (by rwa [mul_one]) j
      (by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]),
    decrypt_real_approx_le P hmax
      (fun j' => (abs_maxApprox_minApprox_le _ (ha j') (hb j') (hab j')).1) (by rwa [mul_one]) j
      (by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])⟩

/-! ### 3. Depth-`r` Tournament Maximum -/

/-- Exact real polynomial tree corresponding to `ckksTournamentMax` over `BitonicSort.arity r`
inputs. -/
@[expose] noncomputable def tournamentMaxApprox (k : ℕ) :
    (r : ℕ) → (Fin (BitonicSort.arity r) → ℝ) → ℝ
  | 0, x => x ⟨0, Nat.one_pos⟩
  | r + 1, x =>
    maxApprox k (tournamentMaxApprox k r (x ∘ Fin.castAdd (BitonicSort.arity r)))
      (tournamentMaxApprox k r (x ∘ Fin.natAdd (BitonicSort.arity r)))

private theorem abs_tournamentMaxApprox_le_half (k r : ℕ) {x : Fin (BitonicSort.arity r) → ℝ}
    (hx : ∀ p, |x p| ≤ 1 / 2) : |tournamentMaxApprox k r x| ≤ 1 / 2 := by
  induction r with
  | zero => exact hx ⟨0, Nat.one_pos⟩
  | succ r ih =>
    have ha := ih (fun p => hx (Fin.castAdd _ p))
    have hb := ih (fun p => hx (Fin.natAdd _ p))
    exact (abs_maxApprox_minApprox_le k ha hb (abs_sub_le_one_of_half ha hb)).1

private theorem abs_tournamentMaxApprox_sub_sup'_le {k₁ k₂ : ℕ} (r : ℕ) {δ : ℝ}
    {x : Fin (BitonicSort.arity r) → ℝ} (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hx : ∀ p, |x p| ≤ 1 / 2) :
    |tournamentMaxApprox (k₁ + k₂) r x -
        Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩)
          x| ≤
      (r : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))) := by
  induction r with
  | zero =>
    have hsup : Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow 0 ▸ Nat.two_pow_pos 0⟩⟩)
        x = x ⟨0, Nat.one_pos⟩ :=
      le_antisymm (Finset.sup'_le _ _ fun i _ =>
          le_of_eq (congrArg x (Subsingleton.elim (α := Fin 1) i _)))
        (Finset.le_sup' x (Finset.mem_univ _))
    simp only [tournamentMaxApprox, hsup, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ r ih =>
    let ne0 : (Finset.univ : Finset (Fin (BitonicSort.arity r))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩
    let ne1 : (Finset.univ : Finset (Fin (BitonicSort.arity (r + 1)))).Nonempty :=
      Finset.univ_nonempty_iff.mpr
        ⟨⟨0, BitonicSort.arity_eq_two_pow (r + 1) ▸ Nat.two_pow_pos (r + 1)⟩⟩
    have hsup : Finset.univ.sup' ne1 x =
        max (Finset.univ.sup' ne0 (x ∘ Fin.castAdd (BitonicSort.arity r)))
          (Finset.univ.sup' ne0 (x ∘ Fin.natAdd (BitonicSort.arity r))) := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_)
        (max_le (Finset.sup'_le _ _ fun i _ => Finset.le_sup' x (Finset.mem_univ _))
          (Finset.sup'_le _ _ fun i _ => Finset.le_sup' x (Finset.mem_univ _)))
      cases i using Fin.addCases with
      | left j => exact le_max_of_le_left (Finset.le_sup' (x ∘ Fin.castAdd _) (Finset.mem_univ j))
      | right j => exact le_max_of_le_right (Finset.le_sup' (x ∘ Fin.natAdd _) (Finset.mem_univ j))
    have ha := abs_tournamentMaxApprox_le_half (k₁ + k₂) r (fun p => hx (Fin.castAdd _ p))
    have hb := abs_tournamentMaxApprox_le_half (k₁ + k₂) r (fun p => hx (Fin.natAdd _ p))
    have hlip := (abs_maxApprox_minApprox_lip (k₂ := k₂) (hk₁ r.succ_ne_zero)
      (abs_sub_le_one_of_half ha hb) (ih (fun _ => hk₁ r.succ_ne_zero)
        (fun p => hx (Fin.castAdd _ p)))
      (ih (fun _ => hk₁ r.succ_ne_zero) (fun p => hx (Fin.natAdd _ p)))).1
    rw [tournamentMaxApprox, hsup]
    exact hlip.trans_eq (by
      push_cast
      ring)

/-- Depth-`r` homomorphic tournament maximum over `BitonicSort.arity r = 2 ^ r` ciphertexts,
moving from level `ℓ + r * (1 + 3 * (k + 1))` to level `ℓ` with one `ckksRelu` per internal node.
-/
noncomputable def ckksTournamentMax {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k : ℕ) :
    (ℓ r : ℕ) →
      Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1))))) (BitonicSort.arity r) →
      Ciphertext (2 ^ m) (P.q ℓ)
  | ℓ, 0, cts =>
    congrArg P.q (show ℓ + 0 * (1 + 3 * (k + 1)) = ℓ by rw [Nat.zero_mul, Nat.add_zero]) ▸
      cts.get ⟨0, Nat.one_pos⟩
  | ℓ, r + 1, cts =>
    let step := 1 + 3 * (k + 1)
    let cts' := castCtVec P (show ℓ + (r + 1) * step = (ℓ + step) + r * step by ring) cts
    let a := ckksTournamentMax P rlk k (ℓ + step) r
      (Vector.ofFn (cts'.get ∘ Fin.castAdd (BitonicSort.arity r)))
    let b := ckksTournamentMax P rlk k (ℓ + step) r
      (Vector.ofFn (cts'.get ∘ Fin.natAdd (BitonicSort.arity r)))
    materializeCiphertext (ckksDropLevels P step ℓ b +
      ckksRelu P rlk k ℓ (congrArg P.q (add_assoc _ _ _).symm ▸ materializeCiphertext (a - b)))

/-- Base-case unfolding identity for `ckksTournamentMax` at `r = 0`. -/
theorem ckksTournamentMax_zero {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + 0 * (1 + 3 * (k + 1))))) (BitonicSort.arity 0)) :
    ckksTournamentMax P rlk k ℓ 0 cts =
      congrArg P.q (show ℓ + 0 * (1 + 3 * (k + 1)) = ℓ by rw [Nat.zero_mul, Nat.add_zero]) ▸
        cts.get ⟨0, Nat.one_pos⟩ := by
  rw [ckksTournamentMax]

/-- Step unfolding identity for `ckksTournamentMax` at `r + 1`. -/
theorem ckksTournamentMax_succ {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ r : ℕ)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + (r + 1) * (1 + 3 * (k + 1)))))
      (BitonicSort.arity (r + 1))) :
    let step := 1 + 3 * (k + 1)
    let hlv : ℓ + (r + 1) * step = (ℓ + step) + r * step := by ring
    let a := ckksTournamentMax P rlk k (ℓ + step) r
      (Vector.ofFn fun i => congrArg P.q hlv ▸ cts.get (Fin.castAdd (BitonicSort.arity r) i))
    let b := ckksTournamentMax P rlk k (ℓ + step) r
      (Vector.ofFn fun i => congrArg P.q hlv ▸ cts.get (Fin.natAdd (BitonicSort.arity r) i))
    ckksTournamentMax P rlk k ℓ (r + 1) cts = materializeCiphertext (ckksDropLevels P step ℓ b +
      ckksRelu P rlk k ℓ (congrArg P.q (add_assoc _ _ _).symm ▸ materializeCiphertext (a - b))) :=
  by
    rw [ckksTournamentMax]
    dsimp only [BitonicSort.arity] at cts ⊢
    rw [castCtVec_sub_eq_ofFn, castCtVec_sub_eq_ofFn]

/-- `ckksTournamentMax` depends on `rlk` only at active levels
`[ℓ + 1, ℓ + r * (1 + 3 * (k + 1))]`. -/
theorem ckksTournamentMax_congr_rlk {m : ℕ} (P : LeveledParams m)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)} (k ℓ r : ℕ)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1))))) (BitonicSort.arity r))
    (h : ∀ j, ℓ + 1 ≤ j → j ≤ ℓ + r * (1 + 3 * (k + 1)) → rlk₁ j = rlk₂ j) :
    ckksTournamentMax P rlk₁ k ℓ r cts = ckksTournamentMax P rlk₂ k ℓ r cts := by
  induction r generalizing ℓ with
  | zero => rfl
  | succ r ih =>
    simp only [ckksTournamentMax,
      ih (ℓ + (1 + 3 * (k + 1))) _ fun j hlo hhi =>
        h j (by omega) (by
          rw [Nat.succ_mul]
          omega),
      ckksRelu_congr_rlk P k ℓ _ fun j hlo hhi =>
        h j hlo (by
          rw [Nat.succ_mul]
          omega)]

/-- Canonical-embedding error bound tracked along `ckksTournamentMax` from uniform input error `E`.
-/
@[expose] noncomputable def ckksTournamentMaxErr {m : ℕ} (P : LeveledParams m) (k : ℕ) :
    ℕ → ℕ → ℝ → ℝ
  | _, 0, E => E
  | ℓ, r + 1, E =>
    let step := 1 + 3 * (k + 1)
    let E' := ckksTournamentMaxErr P k (ℓ + step) r E
    dropLevelsErr P (1 / 2) step ℓ E' + ckksReluErr P k ℓ (E' + E')

/-- Phase and canonical-embedding error bound for `ckksTournamentMax` on inputs in
`[-1 / 2, 1 / 2]`. `hrlk` and `hx` are guarded on `r ≠ 0 →`. -/
theorem ckksTournamentMax_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ r : ℕ) (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1))))) (BitonicSort.arity r))
    (vs : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ∀ p, (cts.get p).phase (castPoly (q := P.q (ℓ + r * (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + r * (1 + 3 * (k + 1)))) (vs p))
    (hx : r ≠ 0 → ∀ p j, |x p j| ≤ 1 / 2)
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j -
      (P.Δ (ℓ + r * (1 + 3 * (k + 1))) : ℂ) * (x p j : ℂ)‖ ≤ E_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksTournamentMax P rlk k ℓ r cts).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (tournamentMaxApprox (k + 1) r (fun p => x p j) : ℂ)‖ ≤
          ckksTournamentMaxErr P k ℓ r E_in := by
  induction r generalizing ℓ E_in with
  | zero =>
    obtain ⟨hp0, he0⟩ := phase_cast_level P (show ℓ + 0 * (1 + 3 * (k + 1)) = ℓ by simp)
      (hph ⟨0, Nat.one_pos⟩) (hE ⟨0, Nat.one_pos⟩)
    exact ⟨vs ⟨0, Nat.one_pos⟩, hp0, he0⟩
  | succ r ih =>
    let step := 1 + 3 * (k + 1)
    have hlv : ℓ + (r + 1) * step = (ℓ + step) + r * step := by ring
    have hL := subCtVec_phase_and_err P hlv cts (Fin.castAdd _) hph hE
    have hR := subCtVec_phase_and_err P hlv cts (Fin.natAdd _) hph hE
    have hxr := hx r.succ_ne_zero
    obtain ⟨v_a, hpa, hea⟩ := ih (ℓ + step) (fun _ => hrlk r.succ_ne_zero) _ (vs ∘ Fin.castAdd _)
      (x ∘ Fin.castAdd _) hL.1 (fun _ p => hxr (Fin.castAdd _ p)) hL.2
    obtain ⟨v_b, hpb, heb⟩ := ih (ℓ + step) (fun _ => hrlk r.succ_ne_zero) _ (vs ∘ Fin.natAdd _)
      (x ∘ Fin.natAdd _) hR.1 (fun _ p => hxr (Fin.natAdd _ p)) hR.2
    have hta j := abs_tournamentMaxApprox_le_half (k + 1) r (fun p => hxr (Fin.castAdd _ p) j)
    have htb j := abs_tournamentMaxApprox_le_half (k + 1) r (fun p => hxr (Fin.natAdd _ p) j)
    have hsub : (materializeCiphertext (ckksTournamentMax P rlk k (ℓ + step) r
          (Vector.ofFn ((castCtVec P hlv cts).get ∘ Fin.castAdd _)) -
        ckksTournamentMax P rlk k (ℓ + step) r
          (Vector.ofFn ((castCtVec P hlv cts).get ∘ Fin.natAdd _)))).phase
          (castPoly (q := P.q (ℓ + step)) s_key) = castPoly (q := P.q (ℓ + step)) (v_a - v_b) := by
      rw [materializeCiphertext_eq, Ciphertext.phase_sub, hpa, hpb, map_sub]
    obtain ⟨hps, hes⟩ := phase_cast_level P (add_assoc ℓ 1 (3 * (k + 1))).symm hsub
      (norm_embed_sub_le P hea heb)
    obtain ⟨v_d, hpd, hed⟩ := ckksRelu_phase_and_error_le P s_key rlk k ℓ (hrlk r.succ_ne_zero) _
      (v_a - v_b) _ hps (fun j => abs_sub_le_one_of_half (hta j) (htb j)) hes
    obtain ⟨vb', hpb', heb'⟩ := ckksDropLevels_phase_and_error_le P step ℓ
      (fun _ => (hrlk r.succ_ne_zero).secret_le) _ v_b _ (fun _ => htb) hpb heb
    exact ⟨vb' + v_d,
      by rw [ckksTournamentMax, materializeCiphertext_eq, Ciphertext.phase_add, hpb', hpd, map_add],
      norm_embed_add_le P heb' hed⟩

/-- Decrypted homomorphic tournament maximum on inputs in `[-1 / 2, 1 / 2]` (no gap hypothesis).
-/
theorem decrypt_ckksTournamentMax_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k₁ k₂ ℓ r : ℕ) (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))))
      (BitonicSort.arity r))
    (vs : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ}
    (hph : ∀ p,
      (cts.get p).phase (castPoly (q := P.q (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) s_key) =
        castPoly (q := P.q (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) (vs p))
    (hx : ∀ p j, |x p j| ≤ 1 / 2)
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j -
      (P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1))) : ℂ) * (x p j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (1 / 2) + ckksTournamentMaxErr P (k₁ + k₂) ℓ r E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksTournamentMax P rlk (k₁ + k₂) ℓ r cts) j -
        ((Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩)
          (fun p => x p j) : ℝ) : ℂ)‖ ≤
      ckksTournamentMaxErr P (k₁ + k₂) ℓ r E_in / P.Δ ℓ +
        (r : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) := by
  have h := ckksTournamentMax_phase_and_error_le P s_key rlk (k₁ + k₂) ℓ r hrlk cts vs x hph
    (fun _ => hx) hE
  have hana := abs_tournamentMaxApprox_sub_sup'_le (k₂ := k₂ + 1) r hk₁ (fun p => hx p j)
  rw [← add_assoc] at hana
  exact decrypt_real_approx_le P h
    (fun j' => abs_tournamentMaxApprox_le_half _ r (fun p => hx p j')) hnowrap j
    (by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])

/-! ### 4. Batcher's Homomorphic Bitonic Sorting Network -/

/-- One approximate compare-swap layer over `n + n` reals matching `BitonicSort.compareLayer`. -/
@[expose] noncomputable def bitonicCompareLayerApprox (k : ℕ) {n : ℕ} (ascending : Bool)
    (x : Fin (n + n) → ℝ) : Fin (n + n) → ℝ :=
  let lo (i : Fin n) := minApprox k (x (Fin.castAdd n i)) (x (Fin.natAdd n i))
  let hi (i : Fin n) := maxApprox k (x (Fin.castAdd n i)) (x (Fin.natAdd n i))
  Fin.append (if ascending then lo else hi) (if ascending then hi else lo)

/-- Real approximate bitonic merge matching `BitonicSort.merge`. -/
@[expose] noncomputable def bitonicMergeApprox (k : ℕ) :
    (r : ℕ) → Bool → (Fin (BitonicSort.arity r) → ℝ) → Fin (BitonicSort.arity r) → ℝ
  | 0, _, x => x
  | r + 1, ascending, x =>
    let c := bitonicCompareLayerApprox k ascending x
    Fin.append (bitonicMergeApprox k r ascending (c ∘ Fin.castAdd (BitonicSort.arity r)))
      (bitonicMergeApprox k r ascending (c ∘ Fin.natAdd (BitonicSort.arity r)))

/-- Real approximate Batcher bitonic sort matching `BitonicSort.sort`. -/
@[expose] noncomputable def bitonicSortApprox (k : ℕ) :
    (r : ℕ) → Bool → (Fin (BitonicSort.arity r) → ℝ) → Fin (BitonicSort.arity r) → ℝ
  | 0, _, x => x
  | r + 1, ascending, x =>
    bitonicMergeApprox k (r + 1) ascending (Fin.append
      (bitonicSortApprox k r true (x ∘ Fin.castAdd (BitonicSort.arity r)))
      (bitonicSortApprox k r false (x ∘ Fin.natAdd (BitonicSort.arity r))))

private theorem abs_bitonicCompareLayerApprox_le_half (k : ℕ) {n : ℕ} (ascending : Bool)
    {x : Fin (n + n) → ℝ} (hx : ∀ i, |x i| ≤ 1 / 2) (i : Fin (n + n)) :
    |bitonicCompareLayerApprox k ascending x i| ≤ 1 / 2 := by
  cases i using Fin.addCases with
  | left j =>
    have hb := abs_maxApprox_minApprox_le k (hx (Fin.castAdd n j)) (hx (Fin.natAdd n j))
      (abs_sub_le_one_of_half (hx _) (hx _))
    cases ascending
    · simpa only [bitonicCompareLayerApprox, Fin.append_left, Bool.false_eq_true, ↓reduceIte]
        using hb.1
    · simpa only [bitonicCompareLayerApprox, Fin.append_left, ↓reduceIte] using hb.2
  | right j =>
    have hb := abs_maxApprox_minApprox_le k (hx (Fin.castAdd n j)) (hx (Fin.natAdd n j))
      (abs_sub_le_one_of_half (hx _) (hx _))
    cases ascending
    · simpa only [bitonicCompareLayerApprox, Fin.append_right, Bool.false_eq_true, ↓reduceIte]
        using hb.2
    · simpa only [bitonicCompareLayerApprox, Fin.append_right, ↓reduceIte] using hb.1

private theorem abs_bitonicMergeApprox_le_half (k r : ℕ) (ascending : Bool)
    {x : Fin (BitonicSort.arity r) → ℝ} (hx : ∀ i, |x i| ≤ 1 / 2)
    (i : Fin (BitonicSort.arity r)) : |bitonicMergeApprox k r ascending x i| ≤ 1 / 2 := by
  induction r with
  | zero => exact hx i
  | succ r ih =>
    have hc := abs_bitonicCompareLayerApprox_le_half k ascending hx
    cases i using Fin.addCases with
    | left j =>
      simpa only [bitonicMergeApprox, Fin.append_left, Function.comp_def] using
        ih (fun p => hc (Fin.castAdd _ p)) j
    | right j =>
      simpa only [bitonicMergeApprox, Fin.append_right, Function.comp_def] using
        ih (fun p => hc (Fin.natAdd _ p)) j

private theorem abs_bitonicSortApprox_le_half (k r : ℕ) (ascending : Bool)
    {x : Fin (BitonicSort.arity r) → ℝ} (hx : ∀ i, |x i| ≤ 1 / 2)
    (i : Fin (BitonicSort.arity r)) : |bitonicSortApprox k r ascending x i| ≤ 1 / 2 := by
  induction r generalizing ascending with
  | zero => exact hx i
  | succ r ih =>
    refine abs_bitonicMergeApprox_le_half k (r + 1) ascending (fun p => ?_) i
    cases p using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact ih true (fun q => hx (Fin.castAdd _ q)) j
    | right j =>
      rw [Fin.append_right]
      exact ih false (fun q => hx (Fin.natAdd _ q)) j

private theorem abs_bitonicMergeApprox_sub_merge_le {k₁ k₂ : ℕ} (r : ℕ) (ascending : Bool)
    {δ D : ℝ} {x y : Fin (BitonicSort.arity r) → ℝ} (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hx : ∀ i, |x i| ≤ 1 / 2) (hxy : ∀ i, |x i - y i| ≤ D) (i : Fin (BitonicSort.arity r)) :
    |bitonicMergeApprox (k₁ + k₂) r ascending x i - BitonicSort.merge id r ascending y i| ≤
      D + (r : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))) := by
  induction r generalizing D with
  | zero => simpa only [bitonicMergeApprox, BitonicSort.merge, Nat.cast_zero, zero_mul, add_zero]
      using hxy i
  | succ r ih =>
    have hc_bd := abs_bitonicCompareLayerApprox_le_half (k₁ + k₂) ascending hx
    have hcl := BitonicSort.compareLayer_halves id ascending y
    simp only [Function.id_comp] at hcl
    have hstep (b : Bool) (j : Fin (BitonicSort.arity r)) (p : Fin (BitonicSort.arity (r + 1)))
        (hcp : bitonicCompareLayerApprox (k₁ + k₂) ascending x p =
          if b then maxApprox (k₁ + k₂) (x (Fin.castAdd _ j)) (x (Fin.natAdd _ j))
          else minApprox (k₁ + k₂) (x (Fin.castAdd _ j)) (x (Fin.natAdd _ j)))
        (hcy : BitonicSort.compareLayer id ascending y p =
          if b then max (y (Fin.castAdd _ j)) (y (Fin.natAdd _ j))
          else min (y (Fin.castAdd _ j)) (y (Fin.natAdd _ j))) :
        |bitonicCompareLayerApprox (k₁ + k₂) ascending x p -
          BitonicSort.compareLayer id ascending y p| ≤
          D + (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
      have hl := abs_maxApprox_minApprox_lip (k₂ := k₂) (hk₁ r.succ_ne_zero)
        (abs_sub_le_one_of_half (hx (Fin.castAdd _ j)) (hx (Fin.natAdd _ j)))
        (hxy (Fin.castAdd _ j)) (hxy (Fin.natAdd _ j))
      rw [hcp, hcy]
      cases b
      · exact hl.2
      · exact hl.1
    have hc_err (p : Fin (BitonicSort.arity (r + 1))) :
        |bitonicCompareLayerApprox (k₁ + k₂) ascending x p -
          BitonicSort.compareLayer id ascending y p| ≤
          D + (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
      cases p using Fin.addCases with
      | left j =>
        exact hstep (!ascending) j (Fin.castAdd _ j)
          (by cases ascending <;>
            simp only [bitonicCompareLayerApprox, Fin.append_left, Bool.false_eq_true,
              Bool.not_false, Bool.not_true, ↓reduceIte])
          (by
            have h := congrFun hcl.1 j
            cases ascending <;> exact h)
      | right j =>
        exact hstep ascending j (Fin.natAdd _ j)
          (by cases ascending <;>
            simp only [bitonicCompareLayerApprox, Fin.append_right, Bool.false_eq_true, ↓reduceIte])
          (by
            have h := congrFun hcl.2 j
            cases ascending <;> exact h)
    cases i using Fin.addCases with
    | left j =>
      simp only [bitonicMergeApprox, BitonicSort.merge, Fin.append_left]
      refine (ih (fun _ => hk₁ r.succ_ne_zero) (fun p => hc_bd (Fin.castAdd _ p))
        (fun p => hc_err (Fin.castAdd _ p)) j).trans_eq ?_
      push_cast
      ring
    | right j =>
      simp only [bitonicMergeApprox, BitonicSort.merge, Fin.append_right]
      refine (ih (fun _ => hk₁ r.succ_ne_zero) (fun p => hc_bd (Fin.natAdd _ p))
        (fun p => hc_err (Fin.natAdd _ p)) j).trans_eq ?_
      push_cast
      ring

private theorem abs_bitonicSortApprox_sub_sort_le {k₁ k₂ : ℕ} (r : ℕ) (ascending : Bool) {δ : ℝ}
    {x : Fin (BitonicSort.arity r) → ℝ} (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hx : ∀ i, |x i| ≤ 1 / 2) (i : Fin (BitonicSort.arity r)) :
    |bitonicSortApprox (k₁ + k₂) r ascending x i - BitonicSort.sort id r ascending x i| ≤
      (BitonicSort.numBitonicLayers r : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))) := by
  induction r generalizing ascending with
  | zero => simp [bitonicSortApprox, BitonicSort.sort, BitonicSort.numBitonicLayers]
  | succ r ih =>
    refine (abs_bitonicMergeApprox_sub_merge_le (k₂ := k₂) (r + 1) ascending hk₁
      (fun p => by
        cases p using Fin.addCases with
        | left j =>
          rw [Fin.append_left]
          exact abs_bitonicSortApprox_le_half (k₁ + k₂) r true (fun q => hx (Fin.castAdd _ q)) j
        | right j =>
          rw [Fin.append_right]
          exact abs_bitonicSortApprox_le_half (k₁ + k₂) r false (fun q => hx (Fin.natAdd _ q)) j)
      (fun p => by
        cases p using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left]
          exact ih true (fun _ => hk₁ r.succ_ne_zero) (fun q => hx (Fin.castAdd _ q)) j
        | right j =>
          rw [Fin.append_right, Fin.append_right]
          exact ih false (fun _ => hk₁ r.succ_ne_zero) (fun q => hx (Fin.natAdd _ q)) j)
      i).trans_eq ?_
    simp only [BitonicSort.numBitonicLayers_succ, Nat.cast_add, add_mul]

/-- One `Vector`-materialized homomorphic compare-swap layer over `n + n` ciphertexts.
Materializes all `n` `(min, max)` pairs in a `Vector` before projecting the two halves so each
`ckksCompareSwap` is evaluated once. -/
noncomputable def ckksBitonicCompareLayer {m n : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) (n + n)) :
    Vector (Ciphertext (2 ^ m) (P.q ℓ)) (n + n) :=
  let pairs : Vector (Ciphertext (2 ^ m) (P.q ℓ) × Ciphertext (2 ^ m) (P.q ℓ)) n :=
    Vector.ofFn fun i =>
      ckksCompareSwap P rlk k ℓ (cts.get (Fin.castAdd n i)) (cts.get (Fin.natAdd n i))
  Vector.ofFn (Fin.addCases
    (fun i => if ascending then (pairs.get i).1 else (pairs.get i).2)
    (fun i => if ascending then (pairs.get i).2 else (pairs.get i).1))

/-- Unfolding identity for `ckksBitonicCompareLayer`. -/
theorem ckksBitonicCompareLayer_def {m n : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) (n + n)) :
    let pairs : Vector (Ciphertext (2 ^ m) (P.q ℓ) × Ciphertext (2 ^ m) (P.q ℓ)) n :=
      Vector.ofFn fun i =>
        ckksCompareSwap P rlk k ℓ (cts.get (Fin.castAdd n i)) (cts.get (Fin.natAdd n i))
    ckksBitonicCompareLayer P rlk k ℓ ascending cts = Vector.ofFn (Fin.addCases
      (fun i => if ascending then (pairs.get i).1 else (pairs.get i).2)
      (fun i => if ascending then (pairs.get i).2 else (pairs.get i).1)) := by
  rw [ckksBitonicCompareLayer]

/-- Phase and canonical-embedding error bound for `ckksBitonicCompareLayer`. `hrlk` is guarded on
`n ≠ 0 →`. -/
theorem ckksBitonicCompareLayer_phase_and_error_le {m n : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ) (hrlk : n ≠ 0 → P.ValidRelinKeys s_key rlk) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) (n + n))
    (vs : Fin (n + n) → Negacyclic ℤ (2 ^ m)) (x : Fin (n + n) → Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ∀ p, (cts.get p).phase (castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) (vs p))
    (hx : ∀ p j, |x p j| ≤ 1 / 2)
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j -
      (P.Δ (ℓ + 1 + 3 * (k + 1)) : ℂ) * (x p j : ℂ)‖ ≤ E_in) :
    ∃ vs' : Fin (n + n) → Negacyclic ℤ (2 ^ m), ∀ p,
      ((ckksBitonicCompareLayer P rlk k ℓ ascending cts).get p).phase
          (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) (vs' p) ∧
        ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs' p) j -
          (P.Δ ℓ : ℂ) * (bitonicCompareLayerApprox (k + 1) ascending (fun q => x q j) p : ℂ)‖ ≤
            ckksCompareSwapErr P k ℓ E_in E_in := by
  have hhalf : ∀ p j, |x p j| ≤ 1 := fun p j => (hx p j).trans (by norm_num)
  have hcs (i : Fin n) := ckksCompareSwap_phase_and_error_le P s_key rlk k ℓ (hrlk i.pos.ne')
    (cts.get (Fin.castAdd n i)) (cts.get (Fin.natAdd n i)) (vs (Fin.castAdd n i))
    (vs (Fin.natAdd n i)) (x (Fin.castAdd n i)) (x (Fin.natAdd n i))
    (hph (Fin.castAdd n i)) (hph (Fin.natAdd n i))
    (hhalf (Fin.castAdd n i)) (hhalf (Fin.natAdd n i))
    (fun j => abs_sub_le_one_of_half (hx _ j) (hx _ j))
    (hE (Fin.castAdd n i)) (hE (Fin.natAdd n i))
  choose v_min hp_min he_min using fun i => (hcs i).1
  choose v_max hp_max he_max using fun i => (hcs i).2
  refine ⟨Fin.addCases (fun i => if ascending then v_min i else v_max i)
    (fun i => if ascending then v_max i else v_min i), fun p => ?_⟩
  cases p using Fin.addCases with
  | left i =>
    cases ascending
    · simpa only [ckksBitonicCompareLayer, bitonicCompareLayerApprox, Vector.get_ofFn,
        Fin.addCases_left, Fin.append_left, Bool.false_eq_true, ↓reduceIte] using
        ⟨hp_max i, he_max i⟩
    · simpa only [ckksBitonicCompareLayer, bitonicCompareLayerApprox, Vector.get_ofFn,
        Fin.addCases_left, Fin.append_left, ↓reduceIte] using ⟨hp_min i, he_min i⟩
  | right i =>
    cases ascending
    · simpa only [ckksBitonicCompareLayer, bitonicCompareLayerApprox, Vector.get_ofFn,
        Fin.addCases_right, Fin.append_right, Bool.false_eq_true, ↓reduceIte] using
        ⟨hp_min i, he_min i⟩
    · simpa only [ckksBitonicCompareLayer, bitonicCompareLayerApprox, Vector.get_ofFn,
        Fin.addCases_right, Fin.append_right, ↓reduceIte] using ⟨hp_max i, he_max i⟩

/-- `Vector`-materialized homomorphic bitonic merge over `BitonicSort.arity r = 2 ^ r`
ciphertexts, consuming `r * (1 + 3 * (k + 1))` levels. -/
noncomputable def ckksBitonicMerge {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k : ℕ) :
    (ℓ r : ℕ) → Bool →
      Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1))))) (BitonicSort.arity r) →
      Vector (Ciphertext (2 ^ m) (P.q ℓ)) (BitonicSort.arity r)
  | _, 0, _, cts => castCtVec P (by simp) cts
  | ℓ, r + 1, ascending, cts =>
    let step := 1 + 3 * (k + 1)
    let compared := ckksBitonicCompareLayer P rlk k (ℓ + r * step) ascending
      (castCtVec P (show ℓ + (r + 1) * step = ℓ + r * step + 1 + 3 * (k + 1) by ring) cts)
    let left := ckksBitonicMerge P rlk k ℓ r ascending
      (Vector.ofFn (compared.get ∘ Fin.castAdd (BitonicSort.arity r)))
    let right := ckksBitonicMerge P rlk k ℓ r ascending
      (Vector.ofFn (compared.get ∘ Fin.natAdd (BitonicSort.arity r)))
    Vector.ofFn (Fin.append left.get right.get)

/-- Base-case unfolding identity for `ckksBitonicMerge` at `r = 0`. -/
theorem ckksBitonicMerge_zero {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + 0 * (1 + 3 * (k + 1))))) (BitonicSort.arity 0)) :
    ckksBitonicMerge P rlk k ℓ 0 ascending cts = Vector.ofFn fun i =>
      congrArg P.q (show ℓ + 0 * (1 + 3 * (k + 1)) = ℓ by simp) ▸ cts.get i := by
  rw [ckksBitonicMerge]
  exact Vector.ext fun i hi => by
    simpa [Vector.get] using castCtVec_get P (show ℓ + 0 * (1 + 3 * (k + 1)) = ℓ by simp) cts
      ⟨i, hi⟩

/-- Step unfolding identity for `ckksBitonicMerge` at `r + 1`. -/
theorem ckksBitonicMerge_succ {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ r : ℕ) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + (r + 1) * (1 + 3 * (k + 1)))))
      (BitonicSort.arity (r + 1))) :
    let step := 1 + 3 * (k + 1)
    let hlv : ℓ + (r + 1) * step = ℓ + r * step + 1 + 3 * (k + 1) := by ring
    let compared := ckksBitonicCompareLayer P rlk k (ℓ + r * step) ascending
      (Vector.ofFn fun i => congrArg P.q hlv ▸ cts.get i)
    let left := ckksBitonicMerge P rlk k ℓ r ascending
      (Vector.ofFn (compared.get ∘ Fin.castAdd (BitonicSort.arity r)))
    let right := ckksBitonicMerge P rlk k ℓ r ascending
      (Vector.ofFn (compared.get ∘ Fin.natAdd (BitonicSort.arity r)))
    ckksBitonicMerge P rlk k ℓ (r + 1) ascending cts =
      Vector.ofFn (Fin.append left.get right.get) := by
    rw [ckksBitonicMerge]
    dsimp only [BitonicSort.arity] at cts ⊢
    rw [castCtVec_eq_ofFn]

/-- Canonical-embedding error bound tracked along `ckksBitonicMerge` from uniform input error `E`.
-/
@[expose] noncomputable def ckksBitonicMergeErr {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ) :
    ℕ → ℝ → ℝ
  | 0, E => E
  | r + 1, E =>
    ckksBitonicMergeErr P k ℓ r (ckksCompareSwapErr P k (ℓ + r * (1 + 3 * (k + 1))) E E)

/-- Phase and canonical-embedding error bound for `ckksBitonicMerge` on inputs in
`[-1 / 2, 1 / 2]`. `hrlk` and `hx` are guarded on `r ≠ 0 →`. -/
theorem ckksBitonicMerge_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ r : ℕ) (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m) (P.q (ℓ + r * (1 + 3 * (k + 1))))) (BitonicSort.arity r))
    (vs : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ∀ p, (cts.get p).phase (castPoly (q := P.q (ℓ + r * (1 + 3 * (k + 1)))) s_key) =
      castPoly (q := P.q (ℓ + r * (1 + 3 * (k + 1)))) (vs p))
    (hx : r ≠ 0 → ∀ p j, |x p j| ≤ 1 / 2)
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j -
      (P.Δ (ℓ + r * (1 + 3 * (k + 1))) : ℂ) * (x p j : ℂ)‖ ≤ E_in) :
    ∃ vs' : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m), ∀ p,
      ((ckksBitonicMerge P rlk k ℓ r ascending cts).get p).phase (castPoly (q := P.q ℓ) s_key) =
          castPoly (q := P.q ℓ) (vs' p) ∧
        ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs' p) j -
          (P.Δ ℓ : ℂ) * (bitonicMergeApprox (k + 1) r ascending (fun q => x q j) p : ℂ)‖ ≤
            ckksBitonicMergeErr P k ℓ r E_in := by
  induction r generalizing E_in with
  | zero => exact ⟨vs, castCtVec_phase_and_err P (by simp) cts hph hE⟩
  | succ r ih =>
    let step := 1 + 3 * (k + 1)
    have hlv : ℓ + (r + 1) * step = ℓ + r * step + 1 + 3 * (k + 1) := by ring
    have hc := castCtVec_phase_and_err P hlv cts hph hE
    have hxr := hx r.succ_ne_zero
    let compared := ckksBitonicCompareLayer P rlk k (ℓ + r * step) ascending (castCtVec P hlv cts)
    obtain ⟨vc, hvc⟩ := ckksBitonicCompareLayer_phase_and_error_le P s_key rlk k (ℓ + r * step)
      (fun _ => hrlk r.succ_ne_zero) ascending (castCtVec P hlv cts) vs x (fun p => (hc p).1) hxr
      (fun p => (hc p).2)
    let c (p : Fin (BitonicSort.arity (r + 1))) (j : Fin (2 ^ m / 2)) :=
      bitonicCompareLayerApprox (k + 1) ascending (fun q => x q j) p
    have hcb (p : Fin (BitonicSort.arity (r + 1))) (j : Fin (2 ^ m / 2)) : |c p j| ≤ 1 / 2 :=
      abs_bitonicCompareLayerApprox_le_half (k + 1) ascending (fun q => hxr q j) p
    have hL := subCtVec_phase_and_err P rfl compared (Fin.castAdd _)
      (fun p => (hvc p).1) (t := c) (fun p => (hvc p).2)
    have hR := subCtVec_phase_and_err P rfl compared (Fin.natAdd _)
      (fun p => (hvc p).1) (t := c) (fun p => (hvc p).2)
    obtain ⟨vl, hvl⟩ := ih (fun _ => hrlk r.succ_ne_zero) _ (vc ∘ Fin.castAdd _) (c ∘ Fin.castAdd _)
      hL.1 (fun _ p => hcb (Fin.castAdd _ p)) hL.2
    obtain ⟨vr, hvr⟩ := ih (fun _ => hrlk r.succ_ne_zero) _ (vc ∘ Fin.natAdd _) (c ∘ Fin.natAdd _)
      hR.1 (fun _ p => hcb (Fin.natAdd _ p)) hR.2
    refine ⟨Fin.append vl vr, fun p => ?_⟩
    cases p using Fin.addCases with
    | left j =>
      simp only [ckksBitonicMerge, bitonicMergeApprox, ckksBitonicMergeErr, BitonicSort.arity,
        Vector.get_ofFn, Fin.append_left]
      exact hvl j
    | right j =>
      simp only [ckksBitonicMerge, bitonicMergeApprox, ckksBitonicMergeErr, BitonicSort.arity,
        Vector.get_ofFn, Fin.append_right]
      exact hvr j

/-- `Vector`-materialized homomorphic Batcher bitonic sort over `BitonicSort.arity r = 2 ^ r`
ciphertexts, consuming `BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))` levels. -/
noncomputable def ckksBitonicSort {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k : ℕ) :
    (ℓ r : ℕ) → Bool →
      Vector (Ciphertext (2 ^ m) (P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)))))
        (BitonicSort.arity r) →
      Vector (Ciphertext (2 ^ m) (P.q ℓ)) (BitonicSort.arity r)
  | _, 0, _, cts => castCtVec P (by simp [BitonicSort.numBitonicLayers]) cts
  | ℓ, r + 1, ascending, cts =>
    let step := 1 + 3 * (k + 1)
    let cts' := castCtVec P
      (show ℓ + BitonicSort.numBitonicLayers (r + 1) * step =
          (ℓ + (r + 1) * step) + BitonicSort.numBitonicLayers r * step by
        simp only [BitonicSort.numBitonicLayers_succ]
        ring) cts
    let left := ckksBitonicSort P rlk k (ℓ + (r + 1) * step) r true
      (Vector.ofFn (cts'.get ∘ Fin.castAdd (BitonicSort.arity r)))
    let right := ckksBitonicSort P rlk k (ℓ + (r + 1) * step) r false
      (Vector.ofFn (cts'.get ∘ Fin.natAdd (BitonicSort.arity r)))
    ckksBitonicMerge P rlk k ℓ (r + 1) ascending (Vector.ofFn (Fin.append left.get right.get))

/-- Base-case unfolding identity for `ckksBitonicSort` at `r = 0`. -/
theorem ckksBitonicSort_zero {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m)
      (P.q (ℓ + BitonicSort.numBitonicLayers 0 * (1 + 3 * (k + 1))))) (BitonicSort.arity 0)) :
    ckksBitonicSort P rlk k ℓ 0 ascending cts = Vector.ofFn fun i =>
      congrArg P.q (show ℓ + BitonicSort.numBitonicLayers 0 * (1 + 3 * (k + 1)) = ℓ by
        simp [BitonicSort.numBitonicLayers]) ▸ cts.get i := by
  rw [ckksBitonicSort]
  exact Vector.ext fun i hi => by
    simpa [Vector.get] using castCtVec_get P
      (show ℓ + BitonicSort.numBitonicLayers 0 * (1 + 3 * (k + 1)) = ℓ by
        simp [BitonicSort.numBitonicLayers]) cts ⟨i, hi⟩

/-- Step unfolding identity for `ckksBitonicSort` at `r + 1`. -/
theorem ckksBitonicSort_succ {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ r : ℕ) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m)
      (P.q (ℓ + BitonicSort.numBitonicLayers (r + 1) * (1 + 3 * (k + 1)))))
      (BitonicSort.arity (r + 1))) :
    let step := 1 + 3 * (k + 1)
    let hlv : ℓ + BitonicSort.numBitonicLayers (r + 1) * step =
      (ℓ + (r + 1) * step) + BitonicSort.numBitonicLayers r * step := by
        simp only [BitonicSort.numBitonicLayers_succ]
        ring
    let left := ckksBitonicSort P rlk k (ℓ + (r + 1) * step) r true
      (Vector.ofFn fun i => congrArg P.q hlv ▸ cts.get (Fin.castAdd (BitonicSort.arity r) i))
    let right := ckksBitonicSort P rlk k (ℓ + (r + 1) * step) r false
      (Vector.ofFn fun i => congrArg P.q hlv ▸ cts.get (Fin.natAdd (BitonicSort.arity r) i))
    ckksBitonicSort P rlk k ℓ (r + 1) ascending cts =
      ckksBitonicMerge P rlk k ℓ (r + 1) ascending (Vector.ofFn (Fin.append left.get right.get)) :=
  by
    rw [ckksBitonicSort]
    dsimp only [BitonicSort.arity] at cts ⊢
    rw [castCtVec_sub_eq_ofFn, castCtVec_sub_eq_ofFn]

/-- `ckksBitonicSort` depends on `rlk` only at active levels
`[ℓ + 1, ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))]`. -/
theorem ckksBitonicSort_congr_rlk {m : ℕ} (P : LeveledParams m)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)} (k ℓ r : ℕ)
    (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m)
      (P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))))) (BitonicSort.arity r))
    (h : ∀ j, ℓ + 1 ≤ j → j ≤ ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) →
      rlk₁ j = rlk₂ j) :
    ckksBitonicSort P rlk₁ k ℓ r ascending cts = ckksBitonicSort P rlk₂ k ℓ r ascending cts := by
  have hmerge : ∀ (r' ℓ' : ℕ) (asc : Bool)
      (v : Vector (Ciphertext (2 ^ m) (P.q (ℓ' + r' * (1 + 3 * (k + 1))))) (BitonicSort.arity r')),
      (∀ j, ℓ' + 1 ≤ j → j ≤ ℓ' + r' * (1 + 3 * (k + 1)) → rlk₁ j = rlk₂ j) →
      ckksBitonicMerge P rlk₁ k ℓ' r' asc v = ckksBitonicMerge P rlk₂ k ℓ' r' asc v := by
    intro r'
    induction r' with
    | zero =>
      intros
      rfl
    | succ r' ih =>
      intro ℓ' asc v hk
      have hlayer (ct_a ct_b : Ciphertext (2 ^ m)
          (P.q (ℓ' + r' * (1 + 3 * (k + 1)) + 1 + 3 * (k + 1)))) :
          ckksCompareSwap P rlk₁ k (ℓ' + r' * (1 + 3 * (k + 1))) ct_a ct_b =
            ckksCompareSwap P rlk₂ k (ℓ' + r' * (1 + 3 * (k + 1))) ct_a ct_b :=
        ckksCompareSwap_congr_rlk P k (ℓ' + r' * (1 + 3 * (k + 1))) ct_a ct_b fun j hlo hhi =>
          hk j (by omega) (by
            rw [Nat.succ_mul]
            omega)
      simp only [ckksBitonicMerge, ckksBitonicCompareLayer, hlayer,
        ih ℓ' asc _ fun j hlo hhi => hk j hlo (by
          rw [Nat.succ_mul]
          omega)]
  induction r generalizing ℓ ascending with
  | zero => rfl
  | succ r ih =>
    have hstep : BitonicSort.numBitonicLayers (r + 1) * (1 + 3 * (k + 1)) =
        (r + 1) * (1 + 3 * (k + 1)) + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) := by
      simp only [BitonicSort.numBitonicLayers_succ]
      ring
    have hhi_sub (j : ℕ) (hlo : ℓ + (r + 1) * (1 + 3 * (k + 1)) + 1 ≤ j)
        (hhi : j ≤ ℓ + (r + 1) * (1 + 3 * (k + 1)) +
          BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))) :
        rlk₁ j = rlk₂ j := h j (by omega) (by omega)
    rw [ckksBitonicSort, ckksBitonicSort]
    dsimp only
    rw [ih (ℓ + (r + 1) * (1 + 3 * (k + 1))) true _ hhi_sub,
      ih (ℓ + (r + 1) * (1 + 3 * (k + 1))) false _ hhi_sub]
    exact hmerge (r + 1) ℓ ascending _ fun j hlo hhi => h j hlo (by omega)

/-- Canonical-embedding error bound tracked along `ckksBitonicSort` from uniform input error `E`.
-/
@[expose] noncomputable def ckksBitonicSortErr {m : ℕ} (P : LeveledParams m) (k : ℕ) :
    ℕ → ℕ → ℝ → ℝ
  | _, 0, E => E
  | ℓ, r + 1, E =>
    let step := 1 + 3 * (k + 1)
    ckksBitonicMergeErr P k ℓ (r + 1) (ckksBitonicSortErr P k (ℓ + (r + 1) * step) r E)

/-- Phase and canonical-embedding error bound for `ckksBitonicSort` on inputs in `[-1 / 2, 1 / 2]`.
`hrlk` and `hx` are guarded on `r ≠ 0 →`. -/
theorem ckksBitonicSort_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ r : ℕ) (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m)
      (P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)))))
      (BitonicSort.arity r))
    (vs : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ∀ p,
      (cts.get p).phase
          (castPoly (q := P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)))) s_key) =
        castPoly (q := P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)))) (vs p))
    (hx : r ≠ 0 → ∀ p j, |x p j| ≤ 1 / 2)
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j -
      (P.Δ (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))) : ℂ) * (x p j : ℂ)‖ ≤ E_in) :
    ∃ vs' : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m), ∀ p,
      ((ckksBitonicSort P rlk k ℓ r ascending cts).get p).phase (castPoly (q := P.q ℓ) s_key) =
          castPoly (q := P.q ℓ) (vs' p) ∧
        ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs' p) j -
          (P.Δ ℓ : ℂ) * (bitonicSortApprox (k + 1) r ascending (fun q => x q j) p : ℂ)‖ ≤
            ckksBitonicSortErr P k ℓ r E_in := by
  induction r generalizing ℓ ascending E_in with
  | zero =>
    exact ⟨vs, castCtVec_phase_and_err P (by simp [BitonicSort.numBitonicLayers]) cts hph hE⟩
  | succ r ih =>
    let step := 1 + 3 * (k + 1)
    have hlv : ℓ + BitonicSort.numBitonicLayers (r + 1) * step =
        (ℓ + (r + 1) * step) + BitonicSort.numBitonicLayers r * step := by
      simp only [BitonicSort.numBitonicLayers_succ]
      ring
    have hL := subCtVec_phase_and_err P hlv cts (Fin.castAdd _) hph hE
    have hR := subCtVec_phase_and_err P hlv cts (Fin.natAdd _) hph hE
    have hxr := hx r.succ_ne_zero
    obtain ⟨vl, hvl⟩ := ih (ℓ + (r + 1) * step) (fun _ => hrlk r.succ_ne_zero) true _
      (vs ∘ Fin.castAdd _) (x ∘ Fin.castAdd _) hL.1 (fun _ p => hxr (Fin.castAdd _ p)) hL.2
    obtain ⟨vr, hvr⟩ := ih (ℓ + (r + 1) * step) (fun _ => hrlk r.succ_ne_zero) false _
      (vs ∘ Fin.natAdd _) (x ∘ Fin.natAdd _) hR.1 (fun _ p => hxr (Fin.natAdd _ p)) hR.2
    refine ckksBitonicMerge_phase_and_error_le P s_key rlk k ℓ (r + 1) hrlk ascending _
      (Fin.append vl vr)
      (fun p j => Fin.append (bitonicSortApprox (k + 1) r true (fun q => x (Fin.castAdd _ q) j))
        (bitonicSortApprox (k + 1) r false (fun q => x (Fin.natAdd _ q) j)) p)
      (fun p => by
        cases p using Fin.addCases with
        | left j =>
          simp only [BitonicSort.arity, Vector.get_ofFn, Fin.append_left]
          exact (hvl j).1
        | right j =>
          simp only [BitonicSort.arity, Vector.get_ofFn, Fin.append_right]
          exact (hvr j).1)
      (fun _ p j => by
        cases p using Fin.addCases with
        | left q =>
          rw [Fin.append_left]
          exact abs_bitonicSortApprox_le_half (k + 1) r true (fun t => hxr (Fin.castAdd _ t) j) q
        | right q =>
          rw [Fin.append_right]
          exact abs_bitonicSortApprox_le_half (k + 1) r false (fun t => hxr (Fin.natAdd _ t) j) q)
      (fun p j => by
        cases p using Fin.addCases with
        | left q =>
          rw [Fin.append_left, Fin.append_left]
          exact (hvl q).2 j
        | right q =>
          rw [Fin.append_right, Fin.append_right]
          exact (hvr q).2 j)

/-- Decrypted homomorphic Batcher bitonic sort on inputs in `[-1 / 2, 1 / 2]` (no gap hypothesis).
Every output entry `i` and slot `j` decrypts within
`ckksBitonicSortErr P (k₁ + k₂) ℓ r E_in / P.Δ ℓ +
  BitonicSort.numBitonicLayers r * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))))`
of `BitonicSort.sort id r ascending (fun p => x p j) i`, which is ordered by
`BitonicSort.monotone_sort`/`BitonicSort.antitone_sort` and is a permutation of the input by
`BitonicSort.sort_perm`. -/
theorem decrypt_ckksBitonicSort_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k₁ k₂ ℓ r : ℕ) (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk) (ascending : Bool)
    (cts : Vector (Ciphertext (2 ^ m)
      (P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1)))))
      (BitonicSort.arity r))
    (vs : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ}
    (hph : ∀ p,
      (cts.get p).phase
          (castPoly (q := P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))))
            s_key) =
        castPoly (q := P.q (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1)))) (vs p))
    (hx : ∀ p j, |x p j| ≤ 1 / 2)
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (vs p) j -
      (P.Δ (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))) : ℂ) * (x p j : ℂ)‖ ≤
        E_in)
    (hnowrap : P.Δ ℓ * (1 / 2) + ckksBitonicSortErr P (k₁ + k₂) ℓ r E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (i : Fin (BitonicSort.arity r))
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          ((ckksBitonicSort P rlk (k₁ + k₂) ℓ r ascending cts).get i) j -
        ((BitonicSort.sort id r ascending (fun p => x p j) i : ℝ) : ℂ)‖ ≤
      ckksBitonicSortErr P (k₁ + k₂) ℓ r E_in / P.Δ ℓ +
        (BitonicSort.numBitonicLayers r : ℝ) *
          ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) := by
  obtain ⟨vs', hvs'⟩ := ckksBitonicSort_phase_and_error_le P s_key rlk (k₁ + k₂) ℓ r hrlk
    ascending cts vs x hph (fun _ => hx) hE
  have hana := abs_bitonicSortApprox_sub_sort_le (k₂ := k₂ + 1) r ascending hk₁ (fun p => hx p j) i
  rw [← add_assoc] at hana
  exact decrypt_real_approx_le P ⟨vs' i, hvs' i⟩
    (fun j' => abs_bitonicSortApprox_le_half _ r ascending (fun p => hx p j') i) hnowrap j
    (by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])

/-! ### 5. Universal Boundary Witnesses -/

-- Non-degenerate `m = 2` witnesses live in `CslibFrontierTests/Crypto/CKKS.lean`
-- (`section LeveledApproxWitnesses`). Here we witness the universal `n = 0` and `r = 0` guards
-- with arbitrary `rlk` and `δ = 0` (requiring no `ValidRelinKeys`, `hx`, or `hk₁` hypotheses).
private example {m : ℕ} (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k₁ k₂ ℓ : ℕ)
    (ascending : Bool) (cts0 : Vector (Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k₁ + 1)))) 0)
    (ct : Ciphertext (2 ^ m) (P.q ℓ)) (v : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ)
    {E_in : ℝ}
    (hph : ct.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v)
    (hx : ∀ j, |x j| ≤ 1 / 2)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ ℓ : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (1 / 2) + E_in < (P.q ℓ : ℝ) / 2) (j : Fin (2 ^ m / 2)) :
    (∃ vs' : Fin 0 → Negacyclic ℤ (2 ^ m), ∀ p,
      ((ckksBitonicCompareLayer P rlk k₁ ℓ ascending cts0).get p).phase
          (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) (vs' p) ∧
        ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) (vs' p) j' -
          (P.Δ ℓ : ℂ) * (bitonicCompareLayerApprox (k₁ + 1) ascending
            (fun q : Fin (0 + 0) => (Fin.elim0 (α := Fin (2 ^ m / 2) → ℝ) q) j') p : ℂ)‖
            ≤ ckksCompareSwapErr P k₁ ℓ E_in E_in) ∧
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksTournamentMax P rlk (k₁ + k₂) ℓ 0
          (castCtVec P (by simp) (Vector.ofFn fun _ => ct))) j - (x j : ℂ)‖ ≤
      E_in / P.Δ ℓ ∧
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        ((ckksBitonicSort P rlk (k₁ + k₂) ℓ 0 ascending
          (castCtVec P (by simp [BitonicSort.numBitonicLayers]) (Vector.ofFn fun _ => ct))).get
          ⟨0, Nat.one_pos⟩) j - (x j : ℂ)‖ ≤
      E_in / P.Δ ℓ := by
  have hcl := ckksBitonicCompareLayer_phase_and_error_le (n := 0) P s_key rlk k₁ ℓ
    (fun h => absurd rfl h) ascending cts0 Fin.elim0 Fin.elim0 (fun p => p.elim0)
    (fun p => p.elim0) (E_in := E_in) (fun p => p.elim0)
  have hbase (p : Fin (BitonicSort.arity 0)) :
      ((Vector.ofFn fun _ : Fin (BitonicSort.arity 0) => ct).get p).phase
        (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v := by
    rw [Vector.get_ofFn]
    exact hph
  have htm0 := castCtVec_phase_and_err P (show ℓ = ℓ + 0 * (1 + 3 * (k₁ + k₂ + 1)) by simp)
    (Vector.ofFn fun _ => ct) (vs := fun _ => v) (t := fun _ => x) (E := E_in) hbase
    (fun _ => hE)
  have htm := decrypt_ckksTournamentMax_error_le P s_key rlk k₁ k₂ ℓ 0 (fun h => absurd rfl h)
    (castCtVec P (by simp) (Vector.ofFn fun _ => ct)) (fun _ => v) (fun _ => x) (E_in := E_in)
    (δ := 0) (fun p => (htm0 p).1) (fun _ => hx) (fun p => (htm0 p).2)
    (by simpa only [ckksTournamentMaxErr] using hnowrap) (fun h => absurd rfl h) j
  have hbs0 := castCtVec_phase_and_err P
    (show ℓ = ℓ + BitonicSort.numBitonicLayers 0 * (1 + 3 * (k₁ + k₂ + 1)) by
      simp [BitonicSort.numBitonicLayers])
    (Vector.ofFn fun _ => ct) (vs := fun _ => v) (t := fun _ => x) (E := E_in) hbase
    (fun _ => hE)
  have hbs := decrypt_ckksBitonicSort_error_le P s_key rlk k₁ k₂ ℓ 0 (fun h => absurd rfl h)
    ascending (castCtVec P (by simp [BitonicSort.numBitonicLayers]) (Vector.ofFn fun _ => ct))
      (fun _ => v)
    (fun _ => x) (E_in := E_in) (δ := 0) (fun p => (hbs0 p).1) (fun _ => hx)
    (fun p => (hbs0 p).2) (by simpa only [ckksBitonicSortErr] using hnowrap)
    (fun h => absurd rfl h) ⟨0, Nat.one_pos⟩ j
  have hsup : Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow 0 ▸ Nat.two_pow_pos 0⟩⟩)
      (fun _ : Fin (BitonicSort.arity 0) => x j) = x j :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ => le_rfl)
      (Finset.le_sup' (fun _ : Fin (BitonicSort.arity 0) => x j)
        (Finset.mem_univ (⟨0, Nat.one_pos⟩ : Fin (BitonicSort.arity 0))))
  refine ⟨hcl, by simpa only [ckksTournamentMaxErr, hsup, Nat.cast_zero, zero_mul, add_zero]
      using htm,
    by simpa only [ckksBitonicSortErr, BitonicSort.numBitonicLayers, BitonicSort.sort,
      Nat.zero_mul, Nat.zero_div, Nat.cast_zero, zero_mul, add_zero] using hbs⟩

end Cslib.Crypto.RLWE.CKKS
