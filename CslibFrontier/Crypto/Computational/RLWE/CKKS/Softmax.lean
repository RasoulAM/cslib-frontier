/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpApprox
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.InverseApprox
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.TotalSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic Leveled CKKS Softmax

Composes `ckksExp`
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpApprox.lean`),
`totalSumsCt` (`CslibFrontier/Crypto/Computational/RLWE/BSGS.lean`, with
`ckksTotalSums_phase_and_error_le` in `CslibFrontier/Crypto/Computational/RLWE/TotalSums.lean`),
`ckksDropLevels` (`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`), and
`ckksDiv` (`CslibFrontier/Crypto/Computational/RLWE/CKKS/InverseApprox.lean`) into a leveled
homomorphic CKKS softmax evaluation with shift invariance (background: [CheonKimKimSong2017]):

1. **Real softmax and analytic error bound** (`softmax`, `softmax_pos`, `softmax_apply_le_one`,
   `sum_softmax_eq_one`, `softmax_sub_const`, `softmaxApprox`, `abs_softmaxApprox_sub_softmax_le`):
   defines `softmax x j = Real.exp (x j) / ∑ i, Real.exp (x i)`, proves positivity, unit bound,
   normalization, and exact pointwise shift invariance `softmax (fun i => x i - c) j = softmax x j`,
   and bounds the composed approximation
   `expApprox r_exp (x j) * invApprox r_inv (∑ i, expApprox r_exp (x i))` with no upper cap on `x`
   and no `|1 - S| ≤ 1 / 2` cap.
2. **Leveled homomorphic softmax** (`ckksSumErr`, `ckksSoftmaxErr`, `ckksSoftmax`,
   `ckksSoftmax_phase_and_error_le`, `decrypt_ckksSoftmax_error_le`): subtracts a public real shift
   `c` at level `ℓ + 1 + r_inv + r_exp + 1`, evaluates `ckksExp` to level `ℓ_sum := ℓ + 1 + r_inv`,
   sums all `2 ^ m / 2` complex slots with `totalSumsCt`, drops the numerator `r_inv` levels via
   `ckksDropLevels`, and evaluates `ckksDiv` to level `ℓ`.

## Scope

* All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on real slot vectors
  `Fin (2 ^ m / 2) → ℝ`. Choosing the shift `c` (for instance near `max_i x_i + log n` so that
  `∑ i, exp (x i - c) ∈ (0, 2)`) keeps the denominator inside the convergence disk of `invApprox`
  without consuming an extra multiplication level; exact shift invariance leaves the target
  `softmax x` unchanged.
* `ckksSoftmax` is kept unexposed (matching `ckksExp`, `ckksInv`, and `ckksDiv`), while
  `ckksSumErr` and `ckksSoftmaxErr` are `@[expose]` (reusing `dropLevelsErr` from
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`) so ordinary `module` clients can
  unfold and verify concrete noise budgets.
* On `ckksSoftmax_phase_and_error_le` and `decrypt_ckksSoftmax_error_le`, the rotation-key and
  denominator-radius premises (`rotKeys` validity and `|1 - S_app| ≤ M_y`) are guarded by
  `r_inv ≠ 0 →` because `ckksDiv` ignores its denominator ciphertext at `r_inv = 0`; the
  relinearization-key hypothesis `P.ValidRelinKeys s_key rlk` is always used by the outer
  multiplication in `ckksDiv` (and already supplies the secret-key bound).
  `ckksSoftmax_phase_and_error_le` holds for all `m : ℕ` (at `m = 0`, `totalSumsCt` is the
  identity via `totalSumsCt_zero` and all slot bounds are vacuous), and
  `decrypt_ckksSoftmax_error_le` derives `1 ≤ m` internally from `j : Fin (2 ^ m / 2)`.
* Probabilistic tail bounds, optimal shift selection, and multi-batch matrix softmax are out of
  scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.softmax`: real softmax `Real.exp (x j) / ∑ i, Real.exp (x i)`.
* `Cslib.Crypto.RLWE.CKKS.softmaxApprox`: real composition of `expApprox r_exp` and
  `invApprox r_inv`.
* `Cslib.Crypto.RLWE.CKKS.ckksSumErr`, `Cslib.Crypto.RLWE.CKKS.ckksSoftmaxErr`: `@[expose]`
  canonical-embedding `ℓ_∞` error bounds.
* `Cslib.Crypto.RLWE.CKKS.ckksSoftmax`: leveled homomorphic CKKS softmax from level
  `ℓ + 1 + r_inv + r_exp + 1` to level `ℓ`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.softmax_pos`, `Cslib.Crypto.RLWE.CKKS.softmax_apply_le_one`,
  `Cslib.Crypto.RLWE.CKKS.sum_softmax_eq_one`, `Cslib.Crypto.RLWE.CKKS.softmax_sub_const`: basic
  properties and exact shift invariance of `softmax`.
* `Cslib.Crypto.RLWE.CKKS.abs_softmaxApprox_sub_softmax_le`: exact analytic error bound for
  `softmaxApprox` against `softmax`.
* `Cslib.Crypto.RLWE.CKKS.ckksSoftmax_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSoftmax_error_le`: phase, canonical-embedding, and decryption
  error bounds for `ckksSoftmax` against `softmax x j`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Real Softmax and Analytic Approximation Bound -/

/-- Real softmax `Real.exp (x j) / ∑ i, Real.exp (x i)`. -/
@[expose] noncomputable def softmax {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  Real.exp (x j) / ∑ i : Fin n, Real.exp (x i)

/-- Every entry of `softmax x` is strictly positive. -/
theorem softmax_pos {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : 0 < softmax x j :=
  div_pos (Real.exp_pos (x j))
    (Finset.sum_pos (fun i _ => Real.exp_pos (x i)) ⟨j, Finset.mem_univ j⟩)

/-- Every entry of `softmax x` is at most `1`. -/
theorem softmax_apply_le_one {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : softmax x j ≤ 1 := by
  have hS : 0 < ∑ i : Fin n, Real.exp (x i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (x i)) ⟨j, Finset.mem_univ j⟩
  exact (div_le_one hS).mpr
    (Finset.single_le_sum (fun i _ => (Real.exp_pos (x i)).le) (Finset.mem_univ j))

/-- For any nonempty input (`n ≠ 0`), the entries of `softmax x` sum to `1`. -/
theorem sum_softmax_eq_one {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) :
    ∑ j : Fin n, softmax x j = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have hS : (∑ i : Fin n, Real.exp (x i)) ≠ 0 :=
    (Finset.sum_pos (fun i _ => Real.exp_pos (x i)) hne).ne'
  simp only [softmax, ← Finset.sum_div, div_self hS]

/-- Exact shift invariance of `softmax`: subtracting a constant `c` from every entry leaves
`softmax` unchanged. -/
theorem softmax_sub_const {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (j : Fin n) :
    softmax (fun i => x i - c) j = softmax x j := by
  have hc : (Real.exp c)⁻¹ ≠ 0 := inv_ne_zero (Real.exp_pos c).ne'
  simp only [softmax, sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← Finset.sum_mul,
    mul_div_mul_right _ _ hc]

/-- Real composition of `expApprox r_exp` and `invApprox r_inv` approximating `softmax`. -/
@[expose] noncomputable def softmaxApprox {n : ℕ} (r_exp r_inv : ℕ) (x : Fin n → ℝ) (j : Fin n) :
    ℝ :=
  expApprox r_exp (x j) * invApprox r_inv (∑ i : Fin n, expApprox r_exp (x i))

/-- Analytic error bound for `softmaxApprox r_exp r_inv x j` against `softmax x j`: holds for
all `r_exp, r_inv : ℕ` and all `x` with `-(2 ^ r_exp : ℝ) < x i`, with no upper cap on `x` and no
domain cap on `∑ i, expApprox r_exp (x i)`. -/
theorem abs_softmaxApprox_sub_softmax_le {n r_exp r_inv : ℕ} (x : Fin n → ℝ) (j : Fin n)
    (hlow : ∀ i : Fin n, -(2 ^ r_exp : ℝ) < x i) :
    |softmaxApprox r_exp r_inv x j - softmax x j| ≤
      expApprox r_exp (x j) *
          (|1 - ∑ i : Fin n, expApprox r_exp (x i)| ^ (2 ^ r_inv) /
            ∑ i : Fin n, expApprox r_exp (x i)) +
        (∑ i : Fin n, (x i ^ 2 / 2 ^ r_exp) * Real.exp (x i)) /
          ∑ i : Fin n, Real.exp (x i) := by
  set ej := expApprox r_exp (x j)
  set Ej := Real.exp (x j)
  set Sa := ∑ i : Fin n, expApprox r_exp (x i)
  set S := ∑ i : Fin n, Real.exp (x i)
  have hej : 0 < ej := expApprox_pos (hlow j)
  have hSa : 0 < Sa := Finset.sum_pos (fun i _ => expApprox_pos (hlow i)) ⟨j, Finset.mem_univ j⟩
  have hS : 0 < S := Finset.sum_pos (fun i _ => Real.exp_pos (x i)) ⟨j, Finset.mem_univ j⟩
  have hinv : |ej * invApprox r_inv Sa - ej / Sa| =
      ej * (|1 - Sa| ^ (2 ^ r_inv) / Sa) := by
    rw [div_eq_mul_inv, ← mul_sub, abs_mul, abs_of_pos hej, ← Real.norm_eq_abs,
      norm_invApprox_sub_inv_eq r_inv hSa.ne', Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hSa]
  have hterm (i : Fin n) := exp_sub_expApprox_bounds (hlow i).le
  have hdiff_nn : 0 ≤ S - Sa := by
    rw [show S - Sa = ∑ i : Fin n, (Real.exp (x i) - expApprox r_exp (x i)) by
      rw [Finset.sum_sub_distrib]]
    exact Finset.sum_nonneg fun i _ => (hterm i).1
  have hdiff_le : S - Sa ≤ ∑ i : Fin n, (x i ^ 2 / 2 ^ r_exp) * Real.exp (x i) := by
    rw [show S - Sa = ∑ i : Fin n, (Real.exp (x i) - expApprox r_exp (x i)) by
      rw [Finset.sum_sub_distrib]]
    exact Finset.sum_le_sum fun i _ => (hterm i).2
  have hej_le_Sa : ej ≤ Sa :=
    Finset.single_le_sum (fun i _ => (expApprox_pos (hlow i)).le) (Finset.mem_univ j)
  have hEj_diff_le : Ej - ej ≤ S - Sa := by
    rw [show S - Sa = ∑ i : Fin n, (Real.exp (x i) - expApprox r_exp (x i)) by
      rw [Finset.sum_sub_distrib]]
    exact Finset.single_le_sum (fun i _ => (hterm i).1) (Finset.mem_univ j)
  have hrat : |ej / Sa - Ej / S| ≤ (S - Sa) / S := by
    have hrewrite : ej / Sa - Ej / S =
        (ej * (S - Sa) - (Ej - ej) * Sa) / (Sa * S) := by
      field_simp [hSa.ne', hS.ne']
      ring
    rw [hrewrite, abs_div, abs_of_pos (mul_pos hSa hS),
      show (S - Sa) / S = ((S - Sa) * Sa) / (Sa * S) by field_simp [hSa.ne', hS.ne']]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hSa hS).le
    rw [abs_le]
    have hA0 : 0 ≤ ej * (S - Sa) := mul_nonneg hej.le hdiff_nn
    have hB0 : 0 ≤ (Ej - ej) * Sa := mul_nonneg (hterm j).1 hSa.le
    have hA1 : ej * (S - Sa) ≤ (S - Sa) * Sa := by
      rw [mul_comm (S - Sa) Sa]
      exact mul_le_mul_of_nonneg_right hej_le_Sa hdiff_nn
    have hB1 : (Ej - ej) * Sa ≤ (S - Sa) * Sa :=
      mul_le_mul_of_nonneg_right hEj_diff_le hSa.le
    constructor <;> linarith
  have hexp : |ej / Sa - softmax x j| ≤
      (∑ i : Fin n, (x i ^ 2 / 2 ^ r_exp) * Real.exp (x i)) / S :=
    hrat.trans (div_le_div_of_nonneg_right hdiff_le hS.le)
  exact (abs_sub_le (softmaxApprox r_exp r_inv x j) (ej / Sa) (softmax x j)).trans
    (add_le_add hinv.le hexp)

/-! ### 2. Leveled Homomorphic CKKS Softmax -/

/-- Canonical-embedding `ℓ_∞` error bound for `totalSumsCt` over all `2 ^ m / 2` complex slots at
level `ℓ_sum`, starting from input slot error `E_e`. -/
@[expose] noncomputable def ckksSumErr {m : ℕ} (P : LeveledParams m) (ℓ_sum : ℕ) (E_e : ℝ) : ℝ :=
  (2 : ℝ) ^ (m - 1) * E_e +
    ((2 ^ (m - 1) - 1 : ℕ) : ℝ) *
      (((2 ^ m : ℕ) : ℝ) * ((P.ksLen ℓ_sum * 2 ^ m * (2 ^ P.b - 1) * P.kskBound : ℕ) : ℝ))

/-- Canonical-embedding `ℓ_∞` error bound for `ckksSoftmax` from input shift bound `B`, denominator
radius `M_y`, and input error `E_in`. -/
@[expose] noncomputable def ckksSoftmaxErr {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv ℓ : ℕ) (B M_y E_in : ℝ) : ℝ :=
  let ℓ_sum := ℓ + 1 + r_inv
  let E_e := ckksExpErr P r_exp ℓ_sum B (E_in + 1 / 2)
  let E_a := dropLevelsErr P (Real.exp B) r_inv (ℓ + 1) E_e
  let E_b := ckksSumErr P ℓ_sum E_e
  ckksDivErr P (Real.exp B) M_y r_inv ℓ E_a E_b

/-- Leveled homomorphic CKKS softmax with public real shift `c`: subtracts `ckksScalar` of `c` at
level `ℓ + 1 + r_inv + r_exp + 1`, evaluates `ckksExp` to level `ℓ_sum := ℓ + 1 + r_inv`, sums all
`2 ^ m / 2` complex slots via `totalSumsCt`, drops the numerator `r_inv` levels via
`ckksDropLevels`, and computes `ckksDiv` to level `ℓ`. -/
noncomputable def ckksSoftmax {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv ℓ : ℕ)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv)) (P.ksLen (ℓ + 1 + r_inv)))
    (c : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + r_exp + 1))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ℓ_sum := ℓ + 1 + r_inv
  let ct_shifted := ct_x - ckksScalar P (ℓ_sum + r_exp + 1) c
  let ct_e := ckksExp P rlk r_exp ℓ_sum ct_shifted
  let ct_s := totalSumsCt P.b (P.ksLen ℓ_sum) rotKeys ct_e
  ckksDiv P rlk r_inv ℓ (ckksDropLevels P r_inv (ℓ + 1) ct_e) ct_s

private theorem ckksSoftmax_exp_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) (c : ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + r_exp + 1)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B E_in : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) s_key) =
      castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) v_x)
    (hE_in : ∀ i, ‖embedInt (pow_ne_zero m two_ne_zero) v_x i -
      (P.Δ (ℓ + 1 + r_inv + r_exp + 1) : ℂ) * (x i : ℂ)‖ ≤ E_in) :
    let ℓ_sum := ℓ + 1 + r_inv
    let ct_e := ckksExp P rlk r_exp ℓ_sum (ct_x - ckksScalar P (ℓ_sum + r_exp + 1) c)
    ∃ v_e : Negacyclic ℤ (2 ^ m),
      ct_e.phase (castPoly (q := P.q ℓ_sum) s_key) = castPoly (q := P.q ℓ_sum) v_e ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_e j -
        (P.Δ ℓ_sum : ℂ) * (expApprox r_exp (x j - c) : ℂ)‖ ≤
        ckksExpErr P r_exp ℓ_sum B (E_in + 1 / 2) := by
  let ℓ_sum := ℓ + 1 + r_inv
  obtain ⟨v_c, hph_c, hE_c⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ_sum + r_exp + 1) s_key c
  have hph_sh : (ct_x - ckksScalar P (ℓ_sum + r_exp + 1) c).phase
      (castPoly (q := P.q (ℓ_sum + r_exp + 1)) s_key) =
      castPoly (q := P.q (ℓ_sum + r_exp + 1)) (v_x - v_c) := by
    rw [Ciphertext.phase_sub, hph, hph_c, map_sub]
  have hE_sh j : ‖embedInt (pow_ne_zero m two_ne_zero) (v_x - v_c) j -
      (P.Δ (ℓ_sum + r_exp + 1) : ℂ) * ((x j - c : ℝ) : ℂ)‖ ≤ E_in + 1 / 2 := by
    rw [map_sub, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hE_in j) (hE_c j))
  exact ckksExp_phase_and_error_le P s_key rlk r_exp ℓ_sum (fun _ => hrlk.secret_le)
    (fun _ => hrlk) _ (v_x - v_c) (fun i => x i - c) hph_sh hx hE_sh

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksSoftmax` against
`softmaxApprox r_exp r_inv (fun i => x i - c) j`. Holds for all `m : ℕ`; rotation-key and
denominator-radius hypotheses are guarded by `r_inv ≠ 0 →`. -/
theorem ckksSoftmax_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv)) (P.ksLen (ℓ + 1 + r_inv)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 1 + r_inv)) → Negacyclic ℤ (2 ^ m))
    (hrot : r_inv ≠ 0 → ∀ r : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key))
        (rotKeys r) (e_rot r))
    (he_rot : r_inv ≠ 0 → ∀ r j i, |(e_rot r j).coeffs i| ≤ P.kskBound)
    (c : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + r_exp + 1)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hM_y : r_inv ≠ 0 → |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ≤ M_y)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) s_key) =
      castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) v_x)
    (hE_in : ∀ i, ‖embedInt (pow_ne_zero m two_ne_zero) v_x i -
      (P.Δ (ℓ + 1 + r_inv + r_exp + 1) : ℂ) * (x i : ℂ)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (softmaxApprox r_exp r_inv (fun i => x i - c) j : ℂ)‖ ≤
        ckksSoftmaxErr P r_exp r_inv ℓ B M_y E_in := by
  let ℓ_sum := ℓ + 1 + r_inv
  let ct_e := ckksExp P rlk r_exp ℓ_sum (ct_x - ckksScalar P (ℓ_sum + r_exp + 1) c)
  obtain ⟨v_e, hph_e, hE_e⟩ := ckksSoftmax_exp_phase_and_error_le P hrlk c ct_x v_x x hx hph hE_in
  have hM_e j : |expApprox r_exp (x j - c)| ≤ Real.exp B := abs_expApprox_le_exp_of_abs_le (hx j)
  obtain ⟨v_a, hph_a, hE_a⟩ := ckksDropLevels_phase_and_error_le P hrlk.secret_le r_inv (ℓ + 1)
    ct_e v_e (fun j => expApprox r_exp (x j - c)) hM_e hph_e hE_e
  have hM_aC j : ‖(expApprox r_exp (x j - c) : ℂ)‖ ≤ Real.exp B := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM_e j
  by_cases hr : r_inv = 0
  · obtain ⟨v', hph', hE'⟩ := ckksDiv_phase_and_error_le P hrlk
      (ckksDropLevels P r_inv (ℓ + 1) ct_e) _ v_a 0
      (fun j => (expApprox r_exp (x j - c) : ℂ))
      (fun _ => ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ))
      hM_aC (fun h => absurd hr h) hph_a (fun h => absurd hr h) hE_a (fun h => absurd hr h)
    exact ⟨v', hph', fun j => by
      simpa only [softmaxApprox, ckksSoftmaxErr, Complex.ofReal_mul, hr, invApprox_zero,
        Complex.ofReal_one] using hE' j⟩
  · by_cases hm0 : m = 0
    · subst hm0
      have hph_s : (totalSumsCt P.b (P.ksLen ℓ_sum) rotKeys ct_e).phase (castPoly s_key) =
          castPoly v_e := by
        simpa only [Nat.zero_sub, totalSumsCt_zero] using hph_e
      obtain ⟨v', hph', _⟩ := ckksDiv_phase_and_error_le (M_y := M_y) (E_b := 0) P hrlk
        (ckksDropLevels P r_inv (ℓ + 1) ct_e) (totalSumsCt P.b (P.ksLen ℓ_sum) rotKeys ct_e)
        v_a v_e (fun j => (expApprox r_exp (x j - c) : ℂ))
        (fun _ => ((∑ i : Fin (2 ^ 0 / 2), expApprox r_exp (x i - c) : ℝ) : ℂ))
        hM_aC (fun _ j => Fin.elim0 j) hph_a (fun _ => hph_s) hE_a (fun _ j => Fin.elim0 j)
      exact ⟨v', hph', fun j => Fin.elim0 j⟩
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨v_s, hph_s, hE_s⟩ := ckksTotalSums_phase_and_error_le hm P.b (P.ksLen ℓ_sum)
        P.kskBound (fun _ => P.q_pos ℓ_sum) (fun _ => P.q_le_gadget ℓ_sum) (castPoly s_key)
        rotKeys e_rot (hrot hr) (he_rot hr) _ v_e (fun i => (expApprox r_exp (x i - c) : ℂ))
        hph_e hE_e
      have hE_s' j : ‖embedInt (pow_ne_zero m two_ne_zero) v_s j -
          (P.Δ ℓ_sum : ℂ) * ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ)‖ ≤
          ckksSumErr P ℓ_sum (ckksExpErr P r_exp ℓ_sum B (E_in + 1 / 2)) := by
        have hsum : (∑ r : Fin (2 ^ (m - 1)),
              (expApprox r_exp (x ⟨(j.val + r.val) % (2 ^ m / 2),
                Nat.mod_lt _ (halfDim_pos hm)⟩ - c) : ℂ)) =
            ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ) := by
          simpa only [Complex.ofReal_sum] using
            sum_rot_eq_sum hm (fun i => (expApprox r_exp (x i - c) : ℂ)) j
        simpa only [hsum, ckksSumErr] using hE_s j
      have hM_yC (_ : r_inv ≠ 0) (_ : Fin (2 ^ m / 2)) :
          ‖1 - ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ)‖ ≤ M_y := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hM_y hr
      obtain ⟨v', hph', hE'⟩ := ckksDiv_phase_and_error_le P hrlk
        (ckksDropLevels P r_inv (ℓ + 1) _) _ v_a v_s
        (fun j => (expApprox r_exp (x j - c) : ℂ))
        (fun _ => ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ))
        hM_aC hM_yC hph_a (fun _ => hph_s) hE_a (fun _ => hE_s')
      exact ⟨v', hph', fun j => by
        have hcast : ((expApprox r_exp (x j - c) : ℂ) *
            invApprox r_inv ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ)) =
            (softmaxApprox r_exp r_inv (fun i => x i - c) j : ℂ) := by
          simp only [softmaxApprox, invApprox]
          push_cast
          rfl
        simpa only [hcast, ckksSoftmaxErr] using hE' j⟩

/-- End-to-end slotwise decryption error bound for `ckksSoftmax` against `softmax x j`, combining
tracked homomorphic error (`ckksSoftmaxErr / P.Δ ℓ`), product-form reciprocal error, and
repeated-squaring exponential error (using exact shift invariance `softmax_sub_const`). Derives
`1 ≤ m` internally from `j`, and guards rotation-key and denominator-radius hypotheses by
`r_inv ≠ 0 →`. -/
theorem decrypt_ckksSoftmax_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv)) (P.ksLen (ℓ + 1 + r_inv)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 1 + r_inv)) → Negacyclic ℤ (2 ^ m))
    (hrot : r_inv ≠ 0 → ∀ r : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key))
        (rotKeys r) (e_rot r))
    (he_rot : r_inv ≠ 0 → ∀ r j i, |(e_rot r j).coeffs i| ≤ P.kskBound)
    (c : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + r_exp + 1)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hlow : ∀ i, -(2 ^ r_exp : ℝ) < x i - c)
    (hM_y : r_inv ≠ 0 → |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ≤ M_y)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) s_key) =
      castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) v_x)
    (hE_in : ∀ i, ‖embedInt (pow_ne_zero m two_ne_zero) v_x i -
      (P.Δ (ℓ + 1 + r_inv + r_exp + 1) : ℂ) * (x i : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c ct_x) j - (softmax x j : ℂ)‖ ≤
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y E_in / P.Δ ℓ +
        expApprox r_exp (x j - c) *
          (|1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)) +
        (∑ i : Fin (2 ^ m / 2), ((x i - c) ^ 2 / 2 ^ r_exp) * Real.exp (x i - c)) /
          ∑ i : Fin (2 ^ m / 2), Real.exp (x i - c) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 =>
    Nat.not_lt_zero _ (by simpa only [hm0, pow_zero, Nat.reduceDiv] using j.isLt)
  obtain ⟨v', hph', hE'⟩ := ckksSoftmax_phase_and_error_le P hrlk rotKeys e_rot hrot he_rot
    c ct_x v_x x hx hM_y hph hE_in
  have hM_out j' : ‖(softmaxApprox r_exp r_inv (fun i => x i - c) j' : ℂ)‖ ≤
      Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, softmaxApprox, abs_mul]
    have h1 := abs_expApprox_le_exp_of_abs_le (r := r_exp) (hx j')
    have h2 : |invApprox r_inv (∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c))| ≤
        ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) := by
      rcases eq_or_ne r_inv 0 with rfl | hr
      · simp
      · rw [← Real.norm_eq_abs]
        refine (norm_invApprox_le r_inv _).trans
          (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_)
        rw [Real.norm_eq_abs]
        exact add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) (hM_y hr) _) 1
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos B).le
  have hnw i : |(v'.coeffs i : ℝ)| < (P.q ℓ : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v'
      (fun j' => (softmaxApprox r_exp r_inv (fun i => x i - c) j' : ℂ)) hM_out hE' i).trans_lt
      hnowrap
  have hdec := decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ)
    (castPoly (q := P.q ℓ) s_key) _ v' _ hph' hnw hE' j
  have hana := abs_softmaxApprox_sub_softmax_le (r_exp := r_exp) (r_inv := r_inv)
    (fun i => x i - c) j hlow
  rw [softmax_sub_const x c j] at hana
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (softmaxApprox r_exp r_inv (fun i => x i - c) j : ℂ) _).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-! ### 3. Non-Degenerate, Boundary, and Shift-Invariance Witnesses -/

private noncomputable def witParams : LeveledParams 2 where
  q k := 2 ^ (40 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (40 + 30 * (k + 1)) = (2 : ℝ) ^ (40 + 30 * k) * (2 : ℝ) ^ 30 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 4 + 3 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 1
  secretBound := 1
  freshBound := 4

private theorem witEncode_err_le (ℓ : ℕ) (u : Fin (2 ^ 2 / 2) → ℝ)
    (e : Negacyclic ℤ (2 ^ 2)) (he : ∀ i : Fin (2 ^ 2), |e.coeffs i| ≤ (1 : ℕ))
    (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (m := 2) (by decide) (witParams.Δ ℓ) (fun i => (u i : ℂ)) + e) j -
      (witParams.Δ ℓ : ℂ) * (u j : ℂ)‖ ≤ 6 :=
  (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 2) (by decide) (witParams.Δ ℓ) (B := 1)
    (fun i => (u i : ℂ)) e (fun i => by exact_mod_cast he i) j).trans (by norm_num)

private noncomputable def witKey : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]

private noncomputable def witErr : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]

private noncomputable def witMask (k : ℕ) : Negacyclic (ZMod (witParams.q k)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![3, 5, 7, 11]

private theorem abs_witKey_le : ∀ i : Fin (2 ^ 2), |witKey.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private theorem abs_witErr_le : ∀ i : Fin (2 ^ 2), |witErr.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private noncomputable def witRlk (k : ℕ) :
    KeySwitchKey (2 ^ 2) (witParams.q k) (witParams.ksLen k) :=
  kskEncrypt witParams.b (castPoly witKey) (castPoly witKey ^ 2) (fun _ => witMask k)
    (fun _ => witErr)

private theorem witRlk_valid : witParams.ValidRelinKeys witKey witRlk :=
  ⟨abs_witKey_le, fun _ => ⟨fun _ => witErr, isKSK_kskEncrypt _ _ _ _ _,
    fun _ => abs_witErr_le⟩⟩

private noncomputable def witRotKeys :
    Fin (2 - 1) → KeySwitchKey (2 ^ 2) (witParams.q 3) (witParams.ksLen 3) := fun r =>
  let s' := castPoly (q := witParams.q 3) witKey
  let target := galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 2))
    (odd_powMod_five 2 (2 ^ r.val)) s'
  kskEncrypt witParams.b s' target (fun _ => witMask 3) (fun _ => witErr)

private theorem wit_softmax_err_lt :
    ckksSoftmaxErr witParams 2 2 0 1 (1 / 3) 6 < 2 ^ 23 := by
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, ckksInvLoopErr, dropLevelsErr, dropErr,
    ckksSumErr, ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr, rescaleNoise,
    Fin.sum_univ_one, Fin.prod_univ_two, witParams]
  norm_num
  linarith

-- Witness 1 (Shifted leveled homomorphic softmax, `r_exp = 2, r_inv = 2, c = 1`): non-constant
-- input `x = (0, 1)` with distinct softmax outputs, ternary secret, nonzero KSK/rot/fresh noise,
-- and both slots decrypted strictly within `< 1 / 10` of `softmax x j`.
private example :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then 0 else 1
    let ct_x := encrypt (castPoly (q := witParams.q 6) witKey) (witMask 6)
      (encode (m := 2) (by decide) (witParams.Δ 6) (fun j => (x j : ℂ))) witErr
    softmax x ⟨0, by decide⟩ ≠ softmax x ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (witParams.Δ 0) (castPoly (q := witParams.q 0) witKey)
          (ckksSoftmax witParams witRlk 2 2 0 witRotKeys 1 ct_x) j - (softmax x j : ℂ)‖ <
          1 / 10 := by
  intro x ct_x
  have hrot (r : Fin (2 - 1)) :
      IsKSK witParams.b (castPoly (q := witParams.q 3) witKey)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 2))
          (odd_powMod_five 2 (2 ^ r.val)) (castPoly (q := witParams.q 3) witKey))
        (witRotKeys r) (fun _ => witErr) :=
    isKSK_kskEncrypt _ _ _ _ _
  have hx i : |x i - 1| ≤ 1 := by fin_cases i <;> norm_num [x]
  have hlow i : -(2 ^ 2 : ℝ) < x i - 1 := by fin_cases i <;> norm_num [x]
  have hSa : ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1) = 337 / 256 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, expApprox, x]
    norm_num
  have hMy : |1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)| ≤ 1 / 3 := by
    rw [hSa]
    norm_num
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hE_soft : ckksSoftmaxErr witParams 2 2 0 1 (1 / 3) 6 < 2 ^ 23 := wit_softmax_err_lt
  have hnowrap : witParams.Δ 0 * (Real.exp 1 * ∏ i : Fin 2, (1 + (1 / 3 : ℝ) ^ (2 ^ i.val))) +
      ckksSoftmaxErr witParams 2 2 0 1 (1 / 3) 6 < (witParams.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [witParams] at hE_soft ⊢
    norm_num at he1 ⊢
    linarith
  have hdistinct : softmax x ⟨0, by decide⟩ ≠ softmax x ⟨1, by decide⟩ := by
    intro heq
    have hpos : 0 < ∑ i : Fin (2 ^ 2 / 2), Real.exp (x i) :=
      Finset.sum_pos (fun i _ => Real.exp_pos (x i)) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    have h01 : Real.exp (x ⟨0, by decide⟩) = Real.exp (x ⟨1, by decide⟩) :=
      (div_left_inj₀ hpos.ne').mp heq
    have hval := Real.exp_injective h01
    norm_num [x] at hval
  refine ⟨hdistinct, fun j => ?_⟩
  have hdec := decrypt_ckksSoftmax_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0)
    witParams witRlk_valid witRotKeys (fun _ _ => witErr)
    (fun _ => hrot) (fun _ _ _ => abs_witErr_le) 1 ct_x _ x hx hlow (fun _ => hMy)
    (phase_encrypt _ _ _ _) (witEncode_err_le 6 x witErr abs_witErr_le) hnowrap j
  refine lt_of_le_of_lt hdec ?_
  have hinv_ana : expApprox 2 (x j - 1) *
      (|1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)| ^ (2 ^ 2) /
        ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)) < 1 / 130 := by
    rw [hSa]
    fin_cases j <;> norm_num [expApprox, x]
  have hexp_ana :
      (∑ i : Fin (2 ^ 2 / 2), ((x i - 1) ^ 2 / 2 ^ 2) * Real.exp (x i - 1)) /
        ∑ i : Fin (2 ^ 2 / 2), Real.exp (x i - 1) < 1 / 12 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, Nat.reduceLT, ↓reduceDIte, zero_add]
    have h0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hx0 : x ⟨0, by decide⟩ - 1 = -1 := by norm_num [x]
    have hx1 : x ⟨1, by decide⟩ - 1 = 0 := by norm_num [x]
    simp only [hx0, hx1, Real.exp_zero, zero_pow two_ne_zero, zero_div, zero_mul, add_zero]
    rw [div_lt_iff₀ (by positivity)]
    have hlt := Real.exp_neg_one_lt_half
    linarith
  have hdiv_bound : ckksSoftmaxErr witParams 2 2 0 1 (1 / 3) 6 / witParams.Δ 0 < 1 / 128 := by
    simp only [witParams] at hE_soft ⊢
    norm_num
    linarith
  linarith

-- Witness 2 (`r_exp = 0, r_inv = 0` boundary): universally quantified over all `rotKeys`, proving
-- rotation keys and denominator-radius bounds are unused at `r_inv = 0`.
private example
    (rotKeys : Fin (2 - 1) → KeySwitchKey (2 ^ 2) (witParams.q 1) (witParams.ksLen 1))
    (j : Fin (2 ^ 2 / 2)) :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun _ => 0
    let ct_x := encrypt (castPoly (q := witParams.q 2) witKey) (witMask 2)
      (encode (m := 2) (by decide) (witParams.Δ 2) (fun i => (x i : ℂ))) witErr
    ‖decrypt (pow_ne_zero 2 two_ne_zero) (witParams.Δ 0) (castPoly (q := witParams.q 0) witKey)
        (ckksSoftmax witParams witRlk 0 0 0 rotKeys 0 ct_x) j - (softmax x j : ℂ)‖ ≤
      ckksSoftmaxErr witParams 0 0 0 0 0 6 / witParams.Δ 0 + 1 / 2 := by
  intro x ct_x
  have hnowrap : witParams.Δ 0 * (Real.exp 0 * ∏ i : Fin 0, (1 + (0 : ℝ) ^ (2 ^ i.val))) +
      ckksSoftmaxErr witParams 0 0 0 0 0 6 < (witParams.q 0 : ℝ) / 2 := by
    simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, dropLevelsErr, ckksExpErr, repeatSquareErr,
      expBaseErr, linCombErr, mulRescaleErr, rescaleNoise, Fin.sum_univ_one, Fin.prod_univ_zero,
      Real.exp_zero, witParams]
    norm_num
  have hdec := decrypt_ckksSoftmax_error_le (r_exp := 0) (r_inv := 0) (ℓ := 0)
    witParams witRlk_valid rotKeys (fun _ _ => 0)
    (fun h => absurd rfl h) (fun h => absurd rfl h) 0 ct_x _ x (B := 0) (M_y := 0) (E_in := 6)
    (fun i => by norm_num [x]) (fun i => by norm_num [x]) (fun h => absurd rfl h)
    (phase_encrypt _ _ _ _) (witEncode_err_le 2 x witErr abs_witErr_le) hnowrap j
  refine le_trans hdec ?_
  have hSa : ∑ i : Fin (2 ^ 2 / 2), expApprox 0 (x i - 0) = 2 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, expApprox, x]
    norm_num
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [hSa]
  norm_num [expApprox, x]

-- Witness 3 (Shift invariance and necessity of shifting): subtracting `1` preserves `softmax`
-- exactly on `x = (0, 1)`, whereas without shifting on `y = (1, 1)` at `r_exp = 1, r_inv = 1`,
-- `softmaxApprox` turns negative (`-45 / 8 < 0`) and diverges from `softmax y 0 = 1 / 2`.
private example :
    let x : Fin 2 → ℝ := fun j => if j.val = 0 then 0 else 1
    let y : Fin 2 → ℝ := fun _ => 1
    (∀ j : Fin 2, softmax (fun i => x i - 1) j = softmax x j) ∧
      softmaxApprox 1 1 y 0 < 0 ∧ softmaxApprox 1 1 y 0 ≠ softmax y 0 := by
  intro x y
  have hneg : softmaxApprox 1 1 y 0 < 0 := by
    simp only [softmaxApprox, expApprox, invApprox, Fin.sum_univ_two, Fin.prod_univ_one, y]
    norm_num
  exact ⟨fun j => softmax_sub_const x 1 j, hneg, by linarith [softmax_pos y 0]⟩

end Cslib.Crypto.RLWE.CKKS
