/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Probability.IID.Fintype
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Algebra.Order.Round
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Polynomial.Chebyshev
import CslibFrontier.Foundations.Data.Polynomial.CoeffSumBounds
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplaceHistogram
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Releasing marginals via low-degree Chebyshev polynomial approximation

This module formalizes the information-theoretic and compact-summary core of the low-degree
polynomial approximation approach to privately releasing all monotone `t`-way disjunctions and
general (non-monotone) `t`-way conjunctions (marginals) over `{0, 1}^d`, inspired by Salil Vadhan's
*The Complexity of Differential Privacy* [Vadhan2016] (§7.3, Theorem 7.5 and Fact 7.6, August 9,
2016 tutorial manuscript, printed pp. 60–62 / PDF pp. 61–63) and Justin Thaler, Jonathan Ullman,
and Salil Vadhan's *Faster Algorithms for Privately Releasing Marginals* [ThalerUllmanVadhan2012]
(ICALP 2012; arXiv:1205.1758v3, March 17, 2014, Theorem 1.1, Lemma 2.3, Theorem 3.1, Fact 4.2, and
Lemma 4.3, pp. 2 and 6–11).

The construction proceeds in four modular stages:

1. **Univariate Chebyshev approximation of `OR_t`** (`chebyshevOrDeg`, `chebyshevOrPoly`):
   for every `t : ℕ` and `γ > 0`, `chebyshevOrPoly t γ` is a univariate real polynomial of degree
   at most `s = chebyshevOrDeg t γ = min t ((⌊√t⌋ + 1) * (⌊log₂ ⌈1 / γ⌉₊⌋ + 1))` (with
   `(s : ℝ) ≤ 6 * √t * log (2 / γ)` for `0 < γ ≤ 1`, `chebyshevOrDeg_le_real`) satisfying
   `g(0) = 0` (`eval_zero_chebyshevOrPoly`), `|g(k) - 1| ≤ γ` for all `k ∈ {1, …, t}`
   (`abs_eval_chebyshevOrPoly_sub_one_le`), and `ℓ₁` coefficient norm at most `2 ^ (4 * s)`
   (`sum_abs_coeff_chebyshevOrPoly_le`). When `t` is at most the Chebyshev degree bound, it uses
   the exact Lagrange polynomial `1 - ∏_{r=1}^t (1 - X / r)` so that `s ≤ t` holds unconditionally
   for arbitrarily small `γ > 0`.
2. **Multilinear monomial expansion** (`MonomialIndex`, `evalMultilinear`, `polyRowCoeff`):
   over any finite attribute index type `α`, reducing `y_j ^ 2 = y_j` on `{0, 1}^α` represents
   `y ↦ g (∑ j, w_j · y_j)` exactly in the multilinear basis of subsets `I ⊆ α` with `|I| ≤ s`
   (`evalMultilinear_polyRowCoeff`). There are
   `C = ∑_{r=0}^s C(|α|, r) ≤ (|α| + 1) ^ s` monomials (`card_monomialIndex_le`), and every
   coefficient has magnitude at most `(g.sum |·|) * s ^ s` (`abs_polyRowCoeff_le`).
3. **Quantized discrete-Laplace vector release** (`discreteLaplaceVec`):
   for any real-valued vector query `v : D → κ → ℝ` of coordinatewise sensitivity `Δ`
   (`PointwiseSensitivity Adj v Δ`), quantizing to grid step `η = Δ / max 1 ⌈ε⌉₊` and adding
   independent `discreteLaplace (|κ| * max 1 ⌈ε⌉₊ / ε)` noise gives a pure `(ε, 0)`-DP mechanism
   under `Cslib.Privacy.DifferentiallyPrivate` (`differentiallyPrivate_discreteLaplaceVec`) whose
   `ℓ₁` error exceeds `2 * |κ|² * Δ * log (2 * |κ| / β) / ε` with probability at most `β`
   (`discreteLaplaceVec_l1_accuracy`, the discrete counterpart of [ThalerUllmanVadhan2012]
   Lemma 2.3).
4. **Private release of monotone `t`-way disjunctions and general `t`-way marginals**
   (`chebyshevDisjMechanism`, `chebyshevMarginalsMechanism`):
   averaging `polyRowCoeff` across the dataset and perturbing with `discreteLaplaceVec` releases a
   compact polynomial summary (`C ≤ (2 * d + 1) ^ s` real coefficients) that is pure `(ε, 0)`-DP
   under `HammingAdjacent` (`differentiallyPrivate_chebyshevDisjMechanism`,
   `differentiallyPrivate_chebyshevMarginalsMechanism`) and simultaneously answers every `t`-way
   monotone disjunction (`chebyshevDisjMechanism_accuracy`) and every (non-monotone) `t`-way
   conjunction / marginal query via literal doubling on `Fin d × Bool`
   (`chebyshevMarginalsMechanism_accuracy`). For `2 ≤ d`, `1 ≤ t ≤ d`, `0 < α ≤ 1`, and `0 < ε`,
   sufficient sample size `n ≥ d ^ (110 * √t * log (4 / α)) * (1 + log (1 / β)) / ε` yields
   simultaneous `(α, β)`-accuracy (`chebyshevMarginalsMechanism_accuracy_of_sample_bound`), and
   `n ≥ d ^ (112 * √t * log (4 / α)) / ε` yields simultaneous `(α, 1 / 3)`-accuracy
   (`chebyshevMarginals_accuracy_two_thirds`).

## Scope and literature attribution

This module is an independent, information-theoretic `PMF` formalization (`original := true`,
`sources := []` in the results registry). It does **not** formalize a Turing-machine, Word-RAM, or
Boolean-circuit runtime model: Vadhan (2016) §7.3 Theorem 7.5 (`poly(n)` runtime and circuit
summary) and Fact 7.6 (`poly(t, log(1/α))` polynomial construction time), as well as
Thaler–Ullman–Vadhan (ICALP 2012 / arXiv:1205.1758v3) Theorems 1.1 and 3.1, Fact 4.2, and
Lemma 4.3 runtime claims, remain open. Without a runtime model, the sufficient sample size
`d ^ (112 * √t * log (4 / α)) / ε` is far larger than what information-theoretic mechanisms
(such as SmallDB/PMW or the `O(t * d ^ 0.51)` rate noted in [Vadhan2016] §7.3) achieve. Additional
model choices and deviations relative to the literature prose:
* **Discrete quantized noise on `PMF`:** uses grid-quantized `discreteLaplace` noise (with ideal
  infinite-support `PMF` laws; finite-coin sampling cost is not modelled) rather than continuous
  `Lap(2 M C / (ε n))`, so all privacy theorems target the canonical
  `Cslib.Privacy.DifferentiallyPrivate` predicate.
* **Exact degree-`t` cap and multilinear basis:** caps the univariate degree at `t` via
  `1 - ∏_{r=1}^t (1 - X / r)` so `s ≤ t ≤ d` holds for all `γ > 0`, and expands in the square-free
  multilinear basis `MonomialIndex α s` (`∑_{r ≤ s} C(|α|, r) ≤ (|α| + 1) ^ s` coefficients).
* **Explicit non-asymptotic constants and deviations:** proves `ℓ₁` coefficient norm `≤ 2 ^ (4 * s)`
  (weaker than Vadhan Fact 7.6's stated per-coefficient `2 ^ s`, while consistent with
  Thaler–Ullman–Vadhan Fact 4.2's `2 ^ O(√t log (1 / γ))`), degree constant `6`, and sufficient
  sample-size exponents `110` / `112` with `log (4 / α)` in place of `log (1 / α)` (which also
  covers `α` near `1`, where `log (1 / α) → 0`).

## Main definitions

* `Cslib.Privacy.chebyshevOrDeg`, `Cslib.Privacy.chebyshevOrPoly`: degree bound and explicit
  univariate `OR_t`-approximating polynomial.
* `Cslib.Privacy.MonomialIndex`, `Cslib.Privacy.evalMultilinear`,
  `Cslib.Privacy.surjCount`, `Cslib.Privacy.polyRowCoeff`: multilinear monomial basis (over
  `Cslib.BitString.monomial ℝ`) and exact row-wise expansion of `y ↦ g (∑ j, w_j · y_j)`.
* `Cslib.Privacy.roundGridStep`, `Cslib.Privacy.discreteLaplaceVec`: pure-DP quantized
  discrete-Laplace release for real-valued vectors.
* `Cslib.Privacy.monotoneDisj`, `Cslib.Privacy.chebyshevDisjCoeffs`,
  `Cslib.Privacy.chebyshevDisjMechanism`: monotone `t`-way disjunctions (bounded via
  `Cslib.BitString.weight`) and private polynomial summary mechanism.
* `Cslib.Privacy.evalMarginalQuery`, `Cslib.Privacy.liftLiterals`,
  `Cslib.Privacy.marginalNegDisj`, `Cslib.Privacy.evalMarginalSummary`,
  `Cslib.Privacy.chebyshevMarginalsMechanism`: general `t`-way conjunction (marginal) queries
  modeled as canonical partial assignments `Cslib.BitString.PartialAssignment (Fin d)`
  (`q.support.card ≤ t`) and private polynomial summary mechanism.

## Main results

* `Cslib.Privacy.natDegree_chebyshevOrPoly_le`, `Cslib.Privacy.eval_zero_chebyshevOrPoly`,
  `Cslib.Privacy.abs_eval_chebyshevOrPoly_sub_one_le`,
  `Cslib.Privacy.sum_abs_coeff_chebyshevOrPoly_le`, `Cslib.Privacy.abs_coeff_chebyshevOrPoly_le`,
  `Cslib.Privacy.chebyshevOrDeg_le_real`: univariate Chebyshev `OR_t` approximation with explicit
  degree and coefficient bounds.
* `Cslib.Privacy.card_monomialIndex_le`, `Cslib.Privacy.evalMultilinear_polyRowCoeff`,
  `Cslib.Privacy.abs_polyRowCoeff_le`: multilinear expansion size, identity, and coefficient norm.
* `Cslib.Privacy.differentiallyPrivate_discreteLaplaceVec`,
  `Cslib.Privacy.discreteLaplaceVec_linf_accuracy`,
  `Cslib.Privacy.discreteLaplaceVec_l1_accuracy`: privacy and `ℓ∞`/`ℓ₁` accuracy of
  `discreteLaplaceVec`.
* `Cslib.Privacy.differentiallyPrivate_chebyshevDisjMechanism`,
  `Cslib.Privacy.chebyshevDisjMechanism_accuracy`: privacy and simultaneous accuracy for monotone
  `t`-way disjunctions.
* `Cslib.Privacy.differentiallyPrivate_chebyshevMarginalsMechanism`,
  `Cslib.Privacy.chebyshevMarginalsMechanism_accuracy`,
  `Cslib.Privacy.chebyshevMarginalsMechanism_accuracy_of_sample_bound`,
  `Cslib.Privacy.chebyshevMarginals_accuracy_two_thirds`: privacy and simultaneous uniform accuracy
  for all `t`-way marginals / conjunctions with sufficient sample size
  `d ^ (112 * √t * log (4 / α)) / ε`.

## References

* [Vadhan2016] Salil Vadhan, *The Complexity of Differential Privacy*, August 9, 2016 manuscript,
  §7.3 (Theorem 7.5 and Fact 7.6, printed pp. 60–62).
* [ThalerUllmanVadhan2012] Justin Thaler, Jonathan Ullman, and Salil Vadhan, *Faster Algorithms for
  Privately Releasing Marginals*, ICALP 2012 / arXiv:1205.1758v3 (Theorem 1.1, Lemma 2.3,
  Theorem 3.1, Fact 4.2, and Lemma 4.3, pp. 2 and 6–11).
-/

open scoped ENNReal
open Polynomial hiding funext
open Polynomial.Chebyshev
open Cslib.ForMathlib.Polynomial (sum_C_mul_le_of_submultiplicative sum_X_mul_eq
  sum_comp_le_mul_pow sum_eq_sum_range_of_natDegree_le sum_mul_le_of_submultiplicative
  sum_sub_le_of_subadditive)
open Cslib.ForMathlib.Polynomial.Chebyshev (sum_abs_coeff_T_le two_pow_le_eval_T_mul_sqrt)

public section

namespace Cslib.Privacy

/-! ### Section 1: Univariate Chebyshev approximation of `OR_t` -/

section UnivariateChebyshev

/-- Degree bound for the univariate polynomial approximating `OR_t` to accuracy `γ`:
`min t ((⌊√t⌋ + 1) * (⌊log₂ ⌈1 / γ⌉₊⌋ + 1))`. -/
@[expose] noncomputable def chebyshevOrDeg (t : ℕ) (γ : ℝ) : ℕ :=
  min t ((Nat.sqrt t + 1) * (Nat.log 2 ⌈1 / γ⌉₊ + 1))

/-- Raw Chebyshev degree `(⌊√t⌋ + 1) * (⌊log₂ ⌈1 / γ⌉₊⌋ + 1)` before capping at `t`. -/
private noncomputable def rawChebyshevOrDeg (t : ℕ) (γ : ℝ) : ℕ :=
  (Nat.sqrt t + 1) * (Nat.log 2 ⌈1 / γ⌉₊ + 1)

/-- Exact degree-`t` polynomial `1 - ∏_{r=1}^t (1 - X / r)` vanishing at `0` and equalling `1` on
`{1, …, t}`. -/
private noncomputable def exactOrPoly (t : ℕ) : ℝ[X] :=
  1 - ∏ r ∈ Finset.range t, (1 - C (((r + 1 : ℕ) : ℝ)⁻¹) * X)

/-- Affine map `z ↦ (t + 1 - 2 z) / (t - 1)` sending `[1, t]` onto `[-1, 1]` and `0` to
`1 + 2 / (t - 1)`. -/
private noncomputable def chebyshevOrAffine (t : ℕ) : ℝ[X] :=
  C (((t : ℝ) + 1) / ((t : ℝ) - 1)) - C (2 / ((t : ℝ) - 1)) * X

/-- Explicit univariate real polynomial approximating `OR_t` on `{0, 1, …, t}` to accuracy `γ`:
uses `1 - ∏_{r=1}^t (1 - X / r)` when `t ≤ (⌊√t⌋ + 1) * (⌊log₂ ⌈1 / γ⌉₊⌋ + 1)` and
`1 - τ⁻¹ · T_s((t + 1 - 2 X) / (t - 1))` otherwise, where `s = chebyshevOrDeg t γ` and
`τ = T_s((t + 1) / (t - 1))`. -/
noncomputable def chebyshevOrPoly (t : ℕ) (γ : ℝ) : ℝ[X] :=
  if t ≤ rawChebyshevOrDeg t γ then
    exactOrPoly t
  else
    let s := rawChebyshevOrDeg t γ
    let L := chebyshevOrAffine t
    let τ := (T ℝ s).eval (L.eval 0)
    1 - C τ⁻¹ * (T ℝ s).comp L

private theorem natDegree_exactOrPoly_le (t : ℕ) : (exactOrPoly t).natDegree ≤ t := by
  unfold exactOrPoly
  have hfac (r : ℕ) : ((1 : ℝ[X]) - C (((r + 1 : ℕ) : ℝ)⁻¹) * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_mul_le (p := C (((r + 1 : ℕ) : ℝ)⁻¹)) (q := X)).trans
      (by simp [natDegree_C, natDegree_X])
  have hsum : ∑ r ∈ Finset.range t, ((1 : ℝ[X]) - C (((r + 1 : ℕ) : ℝ)⁻¹) * X).natDegree ≤ t :=
    (Finset.sum_le_sum fun r _ => hfac r).trans_eq (by simp)
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_prod_le (Finset.range t) _).trans hsum

private theorem eval_zero_exactOrPoly (t : ℕ) : (exactOrPoly t).eval 0 = 0 := by
  simp [exactOrPoly, eval_prod]

private theorem eval_exactOrPoly_of_mem {t k : ℕ} (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    (exactOrPoly t).eval (k : ℝ) = 1 := by
  simp only [exactOrPoly, eval_sub, eval_one, eval_prod, eval_mul, eval_C, eval_X]
  have hzero : ∏ r ∈ Finset.range t, (1 - ((r + 1 : ℕ) : ℝ)⁻¹ * (k : ℝ)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k - 1 < t)) ?_
    have hk_ne : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub, inv_mul_cancel₀ hk_ne, sub_self]
  rw [hzero, sub_zero]

private theorem sum_abs_coeff_exactOrPoly_le (t : ℕ) :
    ((exactOrPoly t).sum fun _ a => |a|) ≤ (2 : ℝ) ^ (4 * t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [exactOrPoly]
  have h1 : ((1 : ℝ[X]).sum fun _ a => |a|) = 1 := by
    rw [← C_1, sum_C_index abs_zero]
    norm_num
  have hprod : ∀ n : ℕ,
      ((∏ r ∈ Finset.range n, (1 - C (((r + 1 : ℕ) : ℝ)⁻¹) * X)).sum fun _ a => |a|) ≤
        (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have hmul := sum_mul_le_of_submultiplicative abs_zero abs_add_le
        (fun a b => (abs_mul a b).le)
        (∏ r ∈ Finset.range n, (1 - C (((r + 1 : ℕ) : ℝ)⁻¹) * X))
        (1 - C (((n + 1 : ℕ) : ℝ)⁻¹) * X)
      have hsub := sum_sub_le_of_subadditive abs_zero abs_neg abs_add_le
        (1 : ℝ[X]) (C (((n + 1 : ℕ) : ℝ)⁻¹) * X)
      have h2 : ((C (((n + 1 : ℕ) : ℝ)⁻¹) * X).sum fun _ a => |a|) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        rw [mul_comm, sum_X_mul_eq abs_zero, sum_C_index abs_zero,
          abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))]
      have hfac : ((1 - C (((n + 1 : ℕ) : ℝ)⁻¹) * X).sum fun _ a => |a|) ≤
          1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by linarith
      have hstep : ((n : ℝ) + 1) * (1 + ((n + 1 : ℕ) : ℝ)⁻¹) = (n + 1 : ℕ) + 1 := by
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        push_cast
        field_simp
      exact hmul.trans
        ((mul_le_mul ih hfac (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (by positivity)).trans_eq hstep)
  have hsub := sum_sub_le_of_subadditive abs_zero abs_neg abs_add_le
    (1 : ℝ[X]) (∏ r ∈ Finset.range t, (1 - C (((r + 1 : ℕ) : ℝ)⁻¹) * X))
  have hpow : (t : ℝ) + 2 ≤ (2 : ℝ) ^ (4 * t) := by
    exact_mod_cast (by omega : t + 2 ≤ 4 * t).trans Nat.lt_two_pow_self.le
  unfold exactOrPoly
  linarith [hprod t]

private theorem eval_chebyshevOrAffine {t : ℕ} (z : ℝ) :
    (chebyshevOrAffine t).eval z = ((t : ℝ) + 1 - 2 * z) / ((t : ℝ) - 1) := by
  simp only [chebyshevOrAffine, eval_sub, eval_C, eval_mul, eval_X]
  ring

private theorem eval_chebyshevOrAffine_zero {t : ℕ} (ht : 2 ≤ t) :
    (chebyshevOrAffine t).eval 0 = 1 + 2 / ((t : ℝ) - 1) := by
  have hsub : (t : ℝ) - 1 ≠ 0 := by cast_linarith
  rw [eval_chebyshevOrAffine]
  field_simp
  ring

private theorem sum_abs_coeff_chebyshevOrAffine_le {t : ℕ} (ht : 2 ≤ t) :
    ((chebyshevOrAffine t).sum fun _ a => |a|) ≤ 5 := by
  have hpos : (0 : ℝ) < (t : ℝ) - 1 := by cast_linarith
  have hsub := sum_sub_le_of_subadditive abs_zero abs_neg abs_add_le
    (C (((t : ℝ) + 1) / ((t : ℝ) - 1))) (C (2 / ((t : ℝ) - 1)) * X)
  rw [sum_C_index abs_zero, abs_of_pos (div_pos (by positivity) hpos), mul_comm (Polynomial.C _),
    sum_X_mul_eq abs_zero, sum_C_index abs_zero, abs_of_pos (div_pos (by norm_num) hpos)] at hsub
  have h5 : ((t : ℝ) + 1) / ((t : ℝ) - 1) + 2 / ((t : ℝ) - 1) ≤ 5 := by
    rw [← add_div, div_le_iff₀ hpos]
    cast_linarith
  unfold chebyshevOrAffine
  rw [mul_comm (Polynomial.C (2 / ((t : ℝ) - 1))) X]
  linarith

private theorem two_pow_le_eval_T_chebyshevOrAffine {t : ℕ} (ht : 2 ≤ t) (γ : ℝ) :
    (2 : ℝ) ^ (Nat.log 2 ⌈1 / γ⌉₊ + 1) ≤
      (T ℝ (rawChebyshevOrDeg t γ)).eval ((chebyshevOrAffine t).eval 0) := by
  rw [eval_chebyshevOrAffine_zero ht, rawChebyshevOrDeg]
  exact two_pow_le_eval_T_mul_sqrt ht _

/-- Degree bound for `chebyshevOrPoly`: `(chebyshevOrPoly t γ).natDegree ≤ chebyshevOrDeg t γ`. -/
theorem natDegree_chebyshevOrPoly_le (t : ℕ) (γ : ℝ) :
    (chebyshevOrPoly t γ).natDegree ≤ chebyshevOrDeg t γ := by
  unfold chebyshevOrPoly chebyshevOrDeg
  by_cases h : t ≤ rawChebyshevOrDeg t γ
  · have hmin : min t ((Nat.sqrt t + 1) * (Nat.log 2 ⌈1 / γ⌉₊ + 1)) = t := min_eq_left h
    rw [ite_eq_left h, hmin]
    exact natDegree_exactOrPoly_le t
  · rw [ite_eq_right h]
    have hlt : rawChebyshevOrDeg t γ ≤ t := le_of_not_ge h
    have hmin : min t ((Nat.sqrt t + 1) * (Nat.log 2 ⌈1 / γ⌉₊ + 1)) = rawChebyshevOrDeg t γ :=
      min_eq_right hlt
    rw [hmin]
    have hT : (T ℝ (rawChebyshevOrDeg t γ)).natDegree = rawChebyshevOrDeg t γ := by
      rw [natDegree_T, Int.natAbs_natCast]
    have hL : (chebyshevOrAffine t).natDegree ≤ 1 := by
      unfold chebyshevOrAffine
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_mul_le (p := C (2 / ((t : ℝ) - 1))) (q := X)).trans
          (by simp [natDegree_C, natDegree_X])))
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact natDegree_comp_le.trans (by
      rw [hT]
      nlinarith)

/-- `chebyshevOrPoly t γ` vanishes at `0` for all `t : ℕ` and `γ : ℝ`. -/
theorem eval_zero_chebyshevOrPoly (t : ℕ) (γ : ℝ) :
    (chebyshevOrPoly t γ).eval 0 = 0 := by
  unfold chebyshevOrPoly
  split_ifs with h
  · exact eval_zero_exactOrPoly t
  · have ht2 : 2 ≤ t := by
      have hpos : 1 ≤ rawChebyshevOrDeg t γ :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega
    have hτ : (2 : ℝ) ≤ (T ℝ (rawChebyshevOrDeg t γ)).eval ((chebyshevOrAffine t).eval 0) :=
      (by norm_num : (2 : ℝ) ≤ 2 ^ 1).trans
        ((pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))).trans
          (two_pow_le_eval_T_chebyshevOrAffine ht2 γ))
    have hτ_ne : (T ℝ (rawChebyshevOrDeg t γ)).eval ((chebyshevOrAffine t).eval 0) ≠ 0 := by
      linarith
    simp [eval_sub, eval_one, eval_mul, eval_C, eval_comp, inv_mul_cancel₀ hτ_ne]

/-- **Uniform approximation of `OR_t` on `{1, …, t}`**: for every `t : ℕ`, `γ > 0`, and
`k ∈ {1, …, t}`, `|(chebyshevOrPoly t γ).eval k - 1| ≤ γ`. -/
theorem abs_eval_chebyshevOrPoly_sub_one_le (t : ℕ) {γ : ℝ} (hγ : 0 < γ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    |(chebyshevOrPoly t γ).eval (k : ℝ) - 1| ≤ γ := by
  unfold chebyshevOrPoly
  split_ifs with h
  · rw [eval_exactOrPoly_of_mem hk1 hkt, sub_self, abs_zero]
    exact hγ.le
  · have ht2 : 2 ≤ t := by
      have hpos : 1 ≤ rawChebyshevOrDeg t γ := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega
    have hsub : (0 : ℝ) < (t : ℝ) - 1 := by cast_linarith
    have hu : |(chebyshevOrAffine t).eval (k : ℝ)| ≤ 1 := by
      rw [eval_chebyshevOrAffine, abs_le, le_div_iff₀ hsub, div_le_iff₀ hsub]
      constructor <;> cast_linarith
    have hT := abs_eval_T_real_le_one (rawChebyshevOrDeg t γ) hu
    set τ := (T ℝ (rawChebyshevOrDeg t γ)).eval ((chebyshevOrAffine t).eval 0)
    have hinv_le : 1 / γ ≤ τ := by
      have hceil : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil (1 / γ)
      have hpow : (⌈1 / γ⌉₊ : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 ⌈1 / γ⌉₊ + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two ⌈1 / γ⌉₊).le
      exact hceil.trans (hpow.trans (two_pow_le_eval_T_chebyshevOrAffine ht2 γ))
    have hτpos : 0 < τ := lt_of_lt_of_le (div_pos one_pos hγ) hinv_le
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_comp, sub_sub_cancel_left, abs_neg,
      abs_mul, abs_inv]
    change |τ|⁻¹ * |(T ℝ (rawChebyshevOrDeg t γ)).eval ((chebyshevOrAffine t).eval (k : ℝ))| ≤ γ
    rw [abs_of_pos hτpos]
    refine (mul_le_of_le_one_right (inv_nonneg.mpr hτpos.le) hT).trans ?_
    rwa [inv_le_comm₀ hτpos hγ, ← one_div]

/-- **`ℓ₁` coefficient norm bound for `chebyshevOrPoly`**:
`∑_i |(chebyshevOrPoly t γ).coeff i| ≤ 2 ^ (4 * chebyshevOrDeg t γ)`. -/
theorem sum_abs_coeff_chebyshevOrPoly_le (t : ℕ) (γ : ℝ) :
    ((chebyshevOrPoly t γ).sum fun _ a => |a|) ≤ (2 : ℝ) ^ (4 * chebyshevOrDeg t γ) := by
  unfold chebyshevOrPoly chebyshevOrDeg
  by_cases h : t ≤ rawChebyshevOrDeg t γ
  · rw [ite_eq_left h, show min t ((Nat.sqrt t + 1) * (Nat.log 2 ⌈1 / γ⌉₊ + 1)) = t from
      min_eq_left h]
    exact sum_abs_coeff_exactOrPoly_le t
  · rw [ite_eq_right h, show min t ((Nat.sqrt t + 1) * (Nat.log 2 ⌈1 / γ⌉₊ + 1)) =
      rawChebyshevOrDeg t γ from min_eq_right (le_of_not_ge h)]
    set s := rawChebyshevOrDeg t γ
    have hs1 : 1 ≤ s := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have ht2 : 2 ≤ t := by omega
    set τ := (T ℝ s).eval ((chebyshevOrAffine t).eval 0)
    have hτ : (2 : ℝ) ≤ τ :=
      (by norm_num : (2 : ℝ) ≤ 2 ^ 1).trans
        ((pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))).trans
          (two_pow_le_eval_T_chebyshevOrAffine ht2 γ))
    have hτ_inv : |τ⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hcomp : (((T ℝ s).comp (chebyshevOrAffine t)).sum fun _ a => |a|) ≤ (15 : ℝ) ^ s := by
      have hTdeg : (T ℝ s).natDegree ≤ s := by rw [natDegree_T, Int.natAbs_natCast]
      have h1 := sum_comp_le_mul_pow abs_zero (by norm_num) abs_nonneg abs_add_le
        (fun a b => (abs_mul a b).le) hTdeg (by norm_num : (1 : ℝ) ≤ 5)
        (sum_abs_coeff_chebyshevOrAffine_le ht2)
      exact h1.trans ((mul_le_mul_of_nonneg_right (sum_abs_coeff_T_le s) (by positivity)).trans_eq
        (by
          rw [← mul_pow]
          norm_num))
    have hscaled : ((C τ⁻¹ * (T ℝ s).comp (chebyshevOrAffine t)).sum fun _ a => |a|) ≤
        (15 : ℝ) ^ s :=
      (sum_C_mul_le_of_submultiplicative abs_zero abs_add_le (fun a b => (abs_mul a b).le)
        τ⁻¹ ((T ℝ s).comp (chebyshevOrAffine t))).trans
        ((mul_le_mul hτ_inv hcomp (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          zero_le_one).trans_eq (one_mul _))
    have hsub := sum_sub_le_of_subadditive abs_zero abs_neg abs_add_le
      (1 : ℝ[X]) (C τ⁻¹ * (T ℝ s).comp (chebyshevOrAffine t))
    have h1 : ((1 : ℝ[X]).sum fun _ a => |a|) = 1 := by
      rw [← C_1, sum_C_index abs_zero]
      norm_num
    have h16 : (1 : ℝ) + (15 : ℝ) ^ s ≤ (2 : ℝ) ^ (4 * s) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hle : (15 : ℝ) ^ k ≤ 16 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have h1k : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
      rw [hk, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num, pow_succ', pow_succ']
      linarith
    linarith

/-- Every individual coefficient of `chebyshevOrPoly t γ` has absolute value at most
`2 ^ (4 * chebyshevOrDeg t γ)`. -/
theorem abs_coeff_chebyshevOrPoly_le (t : ℕ) (γ : ℝ) (i : ℕ) :
    |(chebyshevOrPoly t γ).coeff i| ≤ (2 : ℝ) ^ (4 * chebyshevOrDeg t γ) := by
  by_cases hi : i ∈ (chebyshevOrPoly t γ).support
  · exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) hi).trans
      (sum_abs_coeff_chebyshevOrPoly_le t γ)
  · rw [notMem_support_iff.mp hi, abs_zero]
    positivity

/-- The degree bound `chebyshevOrDeg t γ` never exceeds `t`. -/
theorem chebyshevOrDeg_le_left (t : ℕ) (γ : ℝ) : chebyshevOrDeg t γ ≤ t :=
  min_le_left _ _

/-- `chebyshevOrDeg t γ` is positive whenever `1 ≤ t`. -/
theorem chebyshevOrDeg_pos {t : ℕ} (ht : 1 ≤ t) (γ : ℝ) : 0 < chebyshevOrDeg t γ :=
  lt_min (Nat.pos_of_ne_zero (by omega)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- Explicit real-valued `O(√t · log (2 / γ))` upper bound on `chebyshevOrDeg t γ` for all `t : ℕ`
and `0 < γ ≤ 1`. -/
theorem chebyshevOrDeg_le_real (t : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (chebyshevOrDeg t γ : ℝ) ≤ 6 * Real.sqrt t * Real.log (2 / γ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [chebyshevOrDeg]
  have hdeg_le : (chebyshevOrDeg t γ : ℝ) ≤
      ((Nat.sqrt t + 1 : ℕ) : ℝ) * ((Nat.log 2 ⌈1 / γ⌉₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast min_le_right t ((Nat.sqrt t + 1) * (Nat.log 2 ⌈1 / γ⌉₊ + 1))
  have hsqrt : ((Nat.sqrt t + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt t := by
    have h1 : (Nat.sqrt t : ℝ) ≤ Real.sqrt t := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le t
    have h2 : (1 : ℝ) ≤ Real.sqrt t := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
      exact_mod_cast ht
    cast_linarith
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : ((Nat.log 2 ⌈1 / γ⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 / γ) := by
    have h2γ : 2 ≤ 2 / γ := by
      rw [le_div_iff₀ hγ]
      linarith
    have hceil_pos : 0 < ⌈1 / γ⌉₊ := Nat.ceil_pos.mpr (div_pos one_pos hγ)
    have hceil_le : (⌈1 / γ⌉₊ : ℝ) ≤ 2 / γ := by
      have h1 : (⌈1 / γ⌉₊ : ℝ) < 1 / γ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 / γ + 1 ≤ 2 / γ := by
        rw [le_div_iff₀ hγ, add_mul, div_mul_cancel₀ _ hγ.ne', one_mul]
        linarith
      linarith
    have hpow_le : (2 : ℝ) ^ Nat.log 2 ⌈1 / γ⌉₊ ≤ 2 / γ :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hceil_pos.ne' :
        (2 : ℝ) ^ Nat.log 2 ⌈1 / γ⌉₊ ≤ (⌈1 / γ⌉₊ : ℝ)).trans hceil_le
    have hlog_pow : (Nat.log 2 ⌈1 / γ⌉₊ : ℝ) * Real.log 2 ≤ Real.log (2 / γ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le
    have hlog2_le : Real.log 2 ≤ Real.log (2 / γ) := Real.log_le_log (by norm_num) h2γ
    push_cast
    nlinarith
  have hlog_nn : 0 ≤ Real.log (2 / γ) := Real.log_nonneg (by
    rw [le_div_iff₀ hγ]
    linarith)
  calc (chebyshevOrDeg t γ : ℝ)
      ≤ ((Nat.sqrt t + 1 : ℕ) : ℝ) * ((Nat.log 2 ⌈1 / γ⌉₊ + 1 : ℕ) : ℝ) := hdeg_le
    _ ≤ (2 * Real.sqrt t) * (3 * Real.log (2 / γ)) :=
        mul_le_mul hsqrt hlog (by positivity) (by positivity)
    _ = 6 * Real.sqrt t * Real.log (2 / γ) := by ring

end UnivariateChebyshev

/-! ### Section 2: Multilinear monomial basis and expansion of `g (∑ j, w_j · y_j)` -/

section MultilinearBasis

variable {α : Type*}

/-- A multilinear monomial index of degree at most `s` on `α`: a finite subset `I ⊆ α` with
`|I| ≤ s`. -/
abbrev MonomialIndex (α : Type*) (s : ℕ) := {I : Finset α // I.card ≤ s}

/-- `MonomialIndex α s` is always nonempty (witnessed by `∅`). -/
instance nonempty_monomialIndex (s : ℕ) : Nonempty (MonomialIndex α s) :=
  ⟨⟨∅, Nat.zero_le s⟩⟩

/-- Exact cardinality of `MonomialIndex α s`: `∑ r ≤ s, (Fintype.card α).choose r`. -/
theorem card_monomialIndex_eq_sum_choose [Fintype α] (s : ℕ) :
    Fintype.card (MonomialIndex α s) =
      ∑ r ∈ Finset.range (s + 1), (Fintype.card α).choose r := by
  classical
  rw [Fintype.card_subtype]
  exact Finset.card_filter_card_le_eq_sum_choose s

/-- Cardinality upper bound for `MonomialIndex α s`: `|MonomialIndex α s| ≤ (|α| + 1) ^ s`. -/
theorem card_monomialIndex_le [Fintype α] (s : ℕ) :
    Fintype.card (MonomialIndex α s) ≤ (Fintype.card α + 1) ^ s := by
  classical
  rw [Fintype.card_subtype]
  exact Cslib.BitString.card_filter_card_le_le_pow s

/-- Evaluate a degree-`s` multilinear polynomial with coefficient vector `c` at `y : α → Bool`. -/
@[expose] def evalMultilinear [Fintype α] {s : ℕ}
    (c : MonomialIndex α s → ℝ) (y : α → Bool) : ℝ :=
  ∑ I : MonomialIndex α s, c I * Cslib.BitString.monomial ℝ I.val y

/-- Evaluating the difference of two multilinear polynomials on any Boolean point `y` is bounded
by the `ℓ₁` distance between their coefficient vectors. -/
theorem abs_evalMultilinear_sub_le [Fintype α] {s : ℕ}
    (c₁ c₂ : MonomialIndex α s → ℝ) (y : α → Bool) :
    |evalMultilinear c₁ y - evalMultilinear c₂ y| ≤ ∑ I : MonomialIndex α s, |c₁ I - c₂ I| := by
  rw [evalMultilinear, evalMultilinear, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [← sub_mul, abs_mul]
  have hm : |Cslib.BitString.monomial ℝ I.val y| ≤ 1 := by
    rw [Cslib.BitString.monomial_apply]
    split_ifs <;> norm_num
  exact mul_le_of_le_one_right (abs_nonneg _) hm

/-- Number of surjective maps `Fin k → I` (`|I|! · S(k, |I|)`). -/
@[expose] def surjCount [DecidableEq α] (k : ℕ) (I : Finset α) : ℕ :=
  (Finset.univ.filter fun f : Fin k → I => Finset.univ.image f = Finset.univ).card

/-- `surjCount k I ≤ I.card ^ k`. -/
theorem surjCount_le_card_pow [DecidableEq α] (k : ℕ) (I : Finset α) :
    surjCount k I ≤ I.card ^ k := by
  calc surjCount k I
      ≤ (Finset.univ : Finset (Fin k → I)).card := Finset.card_filter_le _ _
    _ = I.card ^ k := by simp

private theorem prod_bit_eq_monomial [DecidableEq α] {S : Finset α} {k : ℕ}
    (f : Fin k → S) (y : α → Bool) :
    (∏ r : Fin k, if y (f r).val = true then (1 : ℝ) else 0) =
      Cslib.BitString.monomial ℝ (Finset.univ.image fun r => (f r).val) y := by
  rw [Cslib.BitString.monomial_apply]
  split_ifs with h
  · refine Finset.prod_eq_one fun r _ => ?_
    rw [ite_eq_left (h (f r).val (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))]
  · push Not at h
    obtain ⟨j, hj, hy⟩ := h
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hy])

private theorem card_fiber_image_eq [DecidableEq α] {S : Finset α} {k : ℕ}
    (I : Finset α) (hIS : I ⊆ S) :
    ((Finset.univ : Finset (Fin k → S)).filter
        fun f => Finset.univ.image (fun r => (f r).val) = I).card = surjCount k I := by
  refine Finset.card_bij
    (fun f hf r => ⟨(f r).val, by
      rw [← (Finset.mem_filter.mp hf).2]
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩)
    (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.eq_univ_iff_forall.mpr fun j => by
      have hj : j.val ∈ Finset.univ.image (fun r => (f r).val) := by
        rw [(Finset.mem_filter.mp hf).2]
        exact j.property
      obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Subtype.ext hr⟩⟩)
    (fun f₁ _ f₂ _ heq => funext fun r =>
      Subtype.ext (congrArg (fun x : I => x.val) (congrFun heq r)))
    (fun g hg => ⟨fun r => ⟨(g r).val, hIS (g r).property⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext a
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨r, hr⟩ => hr ▸ (g r).property, fun ha => ?_⟩
        have hmem : (⟨a, ha⟩ : I) ∈ Finset.univ.image g := by
          rw [(Finset.mem_filter.mp hg).2]
          exact Finset.mem_univ _
        obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hmem
        exact ⟨r, congrArg Subtype.val hr⟩⟩,
      funext fun _ => Subtype.ext rfl⟩)

private theorem pow_sum_bit_eq_sum_surjCount [Fintype α] [DecidableEq α]
    (S : Finset α) (y : α → Bool) {k s : ℕ} (hks : k ≤ s) :
    (∑ j ∈ S, if y j = true then (1 : ℝ) else 0) ^ k =
      ∑ I : MonomialIndex α s,
        (if I.val ⊆ S then (surjCount k I.val : ℝ) else 0) *
          Cslib.BitString.monomial ℝ I.val y := by
  have hexp : (∑ j ∈ S, if y j = true then (1 : ℝ) else 0) ^ k =
      ∑ f : Fin k → S, ∏ r : Fin k, if y (f r).val = true then (1 : ℝ) else 0 := by
    rw [← Finset.sum_attach S, Finset.sum_pow']
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
  rw [hexp]
  let img : (Fin k → S) → MonomialIndex α s := fun f =>
    ⟨Finset.univ.image fun r => (f r).val, (Finset.card_image_le.trans (by simp)).trans hks⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := img) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hterm : ∀ f ∈ Finset.univ.filter (fun f : Fin k → S => img f = I),
      (∏ r : Fin k, if y (f r).val = true then (1 : ℝ) else 0) =
        Cslib.BitString.monomial ℝ I.val y :=
    fun f hf => (prod_bit_eq_monomial f y).trans
      (congrArg (fun J => Cslib.BitString.monomial ℝ J y)
        (congrArg Subtype.val (Finset.mem_filter.mp hf).2))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  split_ifs with hIS
  · rw [Finset.filter_congr (fun _ _ => Subtype.ext_iff), card_fiber_image_eq I.val hIS]
  · have hempty : Finset.univ.filter (fun f : Fin k → S => img f = I) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun f _ heq => hIS fun a ha => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (congrArg Subtype.val heq ▸ ha)
        exact (f r).property
    simp [hempty]

/-- Multilinear coefficient vector of `y ↦ g (∑ j, w_j · y_j)` for a univariate polynomial `g` of
degree at most `s` and a Boolean row `w : α → Bool`. -/
@[expose] def polyRowCoeff [DecidableEq α] (g : ℝ[X]) (s : ℕ) (w : α → Bool)
    (I : MonomialIndex α s) : ℝ :=
  if ∀ j ∈ I.val, w j = true then
    ∑ k ∈ Finset.range (s + 1), g.coeff k * (surjCount k I.val : ℝ)
  else 0

/-- Exact multilinear evaluation identity: for `g.natDegree ≤ s` and any `w, y : α → Bool`,
`evalMultilinear (polyRowCoeff g s w) y = g.eval |{j | w j = true ∧ y j = true}|`. -/
theorem evalMultilinear_polyRowCoeff [Fintype α] [DecidableEq α] {g : ℝ[X]} {s : ℕ}
    (hdeg : g.natDegree ≤ s) (w y : α → Bool) :
    evalMultilinear (polyRowCoeff g s w) y =
      g.eval ((Finset.univ.filter fun j => w j = true ∧ y j = true).card : ℝ) := by
  set S := Finset.univ.filter fun j : α => w j = true
  have hcount : ((Finset.univ.filter fun j => w j = true ∧ y j = true).card : ℝ) =
      ∑ j ∈ S, if y j = true then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext j
    simp [S]
  rw [hcount, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  have hpow : ∀ k ∈ Finset.range (s + 1),
      g.coeff k * (∑ j ∈ S, if y j = true then (1 : ℝ) else 0) ^ k =
        ∑ I : MonomialIndex α s,
          (if I.val ⊆ S then g.coeff k * (surjCount k I.val : ℝ) else 0) *
            Cslib.BitString.monomial ℝ I.val y := fun k hk => by
    rw [pow_sum_bit_eq_sum_surjCount S y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hpow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  unfold polyRowCoeff
  by_cases hI : I.val ⊆ S
  · rw [ite_eq_left (by simpa [S, Finset.subset_iff] using hI)]
    exact (Finset.sum_congr rfl fun _ _ => ite_eq_left hI).symm
  · rw [ite_eq_right (by simpa [S, Finset.subset_iff] using hI)]
    simp [hI]

/-- Uniform coefficient bound for `polyRowCoeff`: for any `g : ℝ[X]` and `s : ℕ`, every multilinear
coefficient has magnitude at most `(g.sum fun _ a => |a|) * s ^ s`. -/
theorem abs_polyRowCoeff_le [DecidableEq α] {g : ℝ[X]} {s : ℕ}
    (w : α → Bool) (I : MonomialIndex α s) :
    |polyRowCoeff g s w I| ≤ (g.sum fun _ a => |a|) * (s : ℝ) ^ s := by
  unfold polyRowCoeff
  split_ifs with h
  · have hsum_le : ∑ k ∈ Finset.range (s + 1), |g.coeff k| ≤ g.sum fun _ a => |a| := by
      rw [sum_eq_sum_range_of_natDegree_le abs_zero (le_max_left g.natDegree s)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ (le_max_right g.natDegree s)))
        fun _ _ _ => abs_nonneg _
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)).trans
      ((Finset.sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right hsum_le (by positivity)))
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (surjCount k I.val))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsurj : surjCount k I.val ≤ s ^ s := by
      refine (surjCount_le_card_pow k I.val).trans ((Nat.pow_le_pow_left I.property k).trans ?_)
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · obtain rfl : k = 0 := Nat.le_zero.mp hks
        simp
      · exact Nat.pow_le_pow_right hs hks
    exact_mod_cast hsurj
  · rw [abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

end MultilinearBasis

/-! ### Section 3: Pure-DP quantized discrete-Laplace vector mechanism -/

section DiscreteLaplaceVec

/-- Grid resolution `Δ / max 1 ⌈ε⌉₊` used to quantize real-valued vectors of pointwise
sensitivity `Δ` onto an integer lattice prior to adding discrete Laplace noise. -/
@[expose] noncomputable def roundGridStep (Δ ε : ℝ) : ℝ :=
  Δ / ((max 1 ⌈ε⌉₊ : ℕ) : ℝ)

/-- Pure `(ε, 0)`-differentially private mechanism releasing a noisy version of a real-valued vector
query `v : D → κ → ℝ` of coordinatewise sensitivity `Δ`: quantizes each coordinate to grid step
`η = roundGridStep Δ ε`, adds independent `discreteLaplace (|κ| * max 1 ⌈ε⌉₊ / ε)` noise, and
rescales by `η`. Falls back to `PMF.pure (v x)` when `Δ ≤ 0` or `κ` is empty. -/
noncomputable def discreteLaplaceVec {D κ : Type*} [Fintype κ]
    (v : D → κ → ℝ) (Δ ε : ℝ) (hε : 0 < ε) (x : D) : PMF (κ → ℝ) :=
  if h : 0 < Δ ∧ 0 < Fintype.card κ then
    let K : ℕ := max 1 ⌈ε⌉₊
    let η : ℝ := roundGridStep Δ ε
    let t : ℝ := (Fintype.card κ * K : ℝ) / ε
    have ht : 0 < t := by
      have hC : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr h.2
      have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      exact div_pos (mul_pos hC hK) hε
    (Probability.PMF.piFintype fun _ : κ => discreteLaplace t ht).map fun z k =>
      η * ((round (v x k / η) + z k : ℤ) : ℝ)
  else
    PMF.pure (v x)

/-- Specification equation for `discreteLaplaceVec` in the active (`0 < Δ ∧ 0 < |κ|`) branch. -/
theorem discreteLaplaceVec_of_pos {D κ : Type*} [Fintype κ]
    (v : D → κ → ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hκ : 0 < Fintype.card κ) (hε : 0 < ε) (x : D)
    (ht : 0 < (Fintype.card κ * (max 1 ⌈ε⌉₊ : ℕ) : ℝ) / ε) :
    discreteLaplaceVec v Δ ε hε x =
      (Probability.PMF.piFintype fun _ : κ =>
          discreteLaplace ((Fintype.card κ * (max 1 ⌈ε⌉₊ : ℕ) : ℝ) / ε) ht).map fun z k =>
        roundGridStep Δ ε * ((round (v x k / roundGridStep Δ ε) + z k : ℤ) : ℝ) := by
  rw [discreteLaplaceVec, dite_eq_left (And.intro hΔ hκ)]

/-- Specification equation for `discreteLaplaceVec` in the degenerate (`Δ ≤ 0 ∨ |κ| = 0`) branch. -/
theorem discreteLaplaceVec_of_not_pos {D κ : Type*} [Fintype κ]
    (v : D → κ → ℝ) {Δ ε : ℝ} (hε : 0 < ε) (h : ¬ (0 < Δ ∧ 0 < Fintype.card κ)) (x : D) :
    discreteLaplaceVec v Δ ε hε x = PMF.pure (v x) := by
  rw [discreteLaplaceVec, dite_eq_right h]

/-- **Privacy of `discreteLaplaceVec`**: releasing a real-valued vector query `v : D → κ → ℝ` of
coordinatewise sensitivity `Δ` via `discreteLaplaceVec v Δ ε hε` is `(ε, 0)`-differentially
private for every `ε > 0` (without requiring `0 < Δ` or `Nonempty κ`). -/
theorem differentiallyPrivate_discreteLaplaceVec {D κ : Type*} [Fintype κ]
    {Adj : D → D → Prop} {v : D → κ → ℝ} {Δ ε : ℝ}
    (hv : PointwiseSensitivity Adj v Δ) (hε : 0 < ε) :
    DifferentiallyPrivate Adj (discreteLaplaceVec v Δ ε hε) ε 0 := by
  by_cases h : 0 < Δ ∧ 0 < Fintype.card κ
  · obtain ⟨hΔ, hκ⟩ := h
    set K : ℕ := max 1 ⌈ε⌉₊
    set η : ℝ := roundGridStep Δ ε
    set t : ℝ := (Fintype.card κ * (K : ℕ) : ℝ) / ε
    have hKpos : (0 : ℝ) < K :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    have hCpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hκ
    have hηpos : 0 < η := div_pos hΔ hKpos
    have ht : 0 < t := div_pos (mul_pos hCpos hKpos) hε
    let q : D → κ → ℤ := fun x k => round (v x k / η)
    let Mint : D → PMF (κ → ℤ) := fun x =>
      (Probability.PMF.piFintype fun _ : κ => discreteLaplace t ht).map fun z k => q x k + z k
    have hMint : DifferentiallyPrivate Adj Mint ε 0 := by
      refine DifferentiallyPrivate.of_apply_le fun x y hxy r => ?_
      have happly (w : D) : Mint w r = ∏ k : κ, discreteLaplace t ht (r k - q w k) := by
        rw [show Mint w r = _ from rfl,
          Probability.PMF.map_apply_eq_of_unique _ (a₀ := fun k => r k - q w k)
            (funext fun k => by simp) fun z _ hz => funext fun k => by
              have := congrFun hz k
              omega,
          Probability.PMF.piFintype_apply]
      rw [happly x, happly y]
      have hcoord (k : κ) :
          discreteLaplace t ht (r k - q x k) ≤
            ENNReal.ofReal (Real.exp ((K : ℝ) / t)) * discreteLaplace t ht (r k - q y k) := by
        have hdiff : |((q x k - q y k : ℤ) : ℝ)| ≤ K := by
          refine Cslib.abs_round_sub_le_of_abs_sub_le ?_
          rw [← sub_div, abs_div, abs_of_pos hηpos, div_le_iff₀ hηpos]
          exact (hv hxy k).trans_eq (by
            change Δ = (K : ℝ) * (Δ / (K : ℝ))
            field_simp)
        simpa only [show r k - q x k + (q x k - q y k) = r k - q y k by ring] using
          discreteLaplace_apply_le t ht (r k - q x k) (q x k - q y k) hdiff
      calc ∏ k : κ, discreteLaplace t ht (r k - q x k)
          ≤ ∏ k : κ, (ENNReal.ofReal (Real.exp ((K : ℝ) / t)) *
              discreteLaplace t ht (r k - q y k)) := Finset.prod_le_prod fun k _ => hcoord k
        _ = ENNReal.ofReal (Real.exp ε) * ∏ k : κ, discreteLaplace t ht (r k - q y k) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
            congr 3
            simp only [t]
            field_simp
    have hmap : discreteLaplaceVec v Δ ε hε = fun x => (Mint x).map fun out k => η * (out k : ℝ) :=
      funext fun x => by
        rw [discreteLaplaceVec_of_pos v hΔ hκ hε x ht, PMF.map_comp]
        rfl
    exact hmap ▸ hMint.map _
  · refine DifferentiallyPrivate.of_apply_le fun x y hxy r => ?_
    rw [discreteLaplaceVec_of_not_pos v hε h x, discreteLaplaceVec_of_not_pos v hε h y]
    have hveq : v x = v y := funext fun k => by
      have hΔ : Δ ≤ 0 := le_of_not_gt fun hΔpos => h ⟨hΔpos, Fintype.card_pos_iff.mpr ⟨k⟩⟩
      exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hv hxy k).trans hΔ))
    rw [hveq]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le))

/-- **Simultaneous `ℓ∞` accuracy of `discreteLaplaceVec`**: for every `Δ ≥ 0`, `ε > 0`, `β > 0`,
and `x : D`,
`Pr[∃ k, Δ / (2 * ε) + |κ| * Δ * log (2 * |κ| / β) / ε < |out k - v x k|] ≤ β`. -/
theorem discreteLaplaceVec_linf_accuracy {D κ : Type*} [Fintype κ]
    (v : D → κ → ℝ) {Δ ε β : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε) (hβ : 0 < β) (x : D) :
    (discreteLaplaceVec v Δ ε hε x).toOuterMeasure
        {out | ∃ k : κ, Δ / (2 * ε) + (Fintype.card κ : ℝ) * Δ *
            Real.log (2 * Fintype.card κ / β) / ε < |out k - v x k|} ≤
      ENNReal.ofReal β := by
  by_cases hβ1 : 1 < β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr hβ1.le)
  push Not at hβ1
  by_cases h : 0 < Δ ∧ 0 < Fintype.card κ
  · obtain ⟨hΔpos, hκ⟩ := h
    set K : ℕ := max 1 ⌈ε⌉₊
    set η : ℝ := roundGridStep Δ ε
    set t : ℝ := (Fintype.card κ * (K : ℕ) : ℝ) / ε
    have hKpos : (0 : ℝ) < K :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    have hεK : ε ≤ (K : ℝ) := (Nat.le_ceil ε).trans (by exact_mod_cast le_max_right 1 ⌈ε⌉₊)
    have hηpos : 0 < η := div_pos hΔpos hKpos
    have ht : 0 < t := div_pos (mul_pos (Nat.cast_pos.mpr hκ) hKpos) hε
    set L : ℝ := Real.log (2 * Fintype.card κ / β)
    have hLnn : 0 ≤ L := Real.log_nonneg ((one_le_div hβ).mpr (by cast_nlinarith))
    rw [discreteLaplaceVec_of_pos v hΔpos hκ hε x ht, PMF.toOuterMeasure_map_apply]
    have hsub : (fun z : κ → ℤ => fun k => η * ((round (v x k / η) + z k : ℤ) : ℝ)) ⁻¹'
          {out | ∃ k : κ, Δ / (2 * ε) + (Fintype.card κ : ℝ) * Δ * L / ε < |out k - v x k|} ⊆
        {z : κ → ℤ | ∃ k : κ, t * L < |(z k : ℝ)|} := by
      rintro z ⟨k, hk⟩
      refine ⟨k, lt_of_not_ge fun hz => not_lt_of_ge ?_ hk⟩
      have hround : |η * (round (v x k / η) : ℝ) - v x k| ≤ Δ / (2 * ε) := by
        have h1 : |η * (round (v x k / η) : ℝ) - v x k| ≤ η / 2 :=
          (abs_sub_comm _ _).trans_le (Cslib.distMul_le_half (x := v x k) hηpos)
        exact h1.trans (by
          change Δ / (K : ℝ) / 2 ≤ Δ / (2 * ε)
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith)
      have hnoise : |η * (z k : ℝ)| ≤ (Fintype.card κ : ℝ) * Δ * L / ε := by
        rw [abs_mul, abs_of_pos hηpos]
        exact (mul_le_mul_of_nonneg_left hz hηpos.le).trans_eq (by
          change Δ / (K : ℝ) * ((Fintype.card κ * (K : ℝ)) / ε * L) = _
          field_simp)
      rw [show η * ((round (v x k / η) + z k : ℤ) : ℝ) - v x k =
          (η * (round (v x k / η) : ℝ) - v x k) + η * (z k : ℝ) by
            push_cast
            ring]
      exact (abs_add_le _ _).trans (add_le_add hround hnoise)
    refine ((Probability.PMF.piFintype fun _ : κ => discreteLaplace t ht).toOuterMeasure.mono
      hsub).trans (toOuterMeasure_exists_le_of_card _ _ fun _ _ k => ?_)
    rw [show {z : κ → ℤ | t * L < |(z k : ℝ)|} =
        (fun z : κ → ℤ => z k) ⁻¹' {u : ℤ | t * L < |(u : ℝ)|} from rfl,
      ← PMF.toOuterMeasure_map_apply, Probability.PMF.piFintype_map_eval]
    refine (discreteLaplace_toOuterMeasure_lt_abs_le t ht (mul_nonneg ht.le hLnn)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [show -(t * L) / t = -L by field_simp, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  · rw [discreteLaplaceVec_of_not_pos v hε h x, PMF.toOuterMeasure_pure_apply, ite_eq_right]
    · exact zero_le
    · rintro ⟨k, hk⟩
      obtain rfl : Δ = 0 :=
        le_antisymm (le_of_not_gt fun hΔp => h ⟨hΔp, Fintype.card_pos_iff.mpr ⟨k⟩⟩) hΔ
      simp at hk

/-- **Simultaneous `ℓ₁` accuracy of `discreteLaplaceVec`** (discrete counterpart of
[ThalerUllmanVadhan2012] Lemma 2.3): for every `Δ ≥ 0`, `ε > 0`, `β > 0`, and `x : D`,
`Pr[2 * |κ|² * Δ * log (2 * |κ| / β) / ε < ∑ k, |out k - v x k|] ≤ β`. -/
theorem discreteLaplaceVec_l1_accuracy {D κ : Type*} [Fintype κ]
    (v : D → κ → ℝ) {Δ ε β : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε) (hβ : 0 < β) (x : D) :
    (discreteLaplaceVec v Δ ε hε x).toOuterMeasure
        {out | 2 * (Fintype.card κ : ℝ) ^ 2 * Δ * Real.log (2 * Fintype.card κ / β) / ε <
          ∑ k : κ, |out k - v x k|} ≤
      ENNReal.ofReal β := by
  by_cases hβ1 : 1 < β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr hβ1.le)
  push Not at hβ1
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hκ0 | hκ
  · have hE : IsEmpty κ := Fintype.card_eq_zero_iff.mp hκ0
    have hempty : {out : κ → ℝ |
        2 * (Fintype.card κ : ℝ) ^ 2 * Δ * Real.log (2 * Fintype.card κ / β) / ε <
          ∑ k : κ, |out k - v x k|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun out hout => by
        simp at hout
    rw [hempty]
    simp
  have hC1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
  set L : ℝ := Real.log (2 * Fintype.card κ / β)
  have hLhalf : (1 / 2 : ℝ) ≤ L := by
    have h2 : (2 : ℝ) ≤ 2 * Fintype.card κ / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans (Real.log_le_log (by norm_num) h2)
  have hsub :
      {out : κ → ℝ | 2 * (Fintype.card κ : ℝ) ^ 2 * Δ * L / ε < ∑ k : κ, |out k - v x k|} ⊆
      {out | ∃ k : κ, Δ / (2 * ε) + (Fintype.card κ : ℝ) * Δ * L / ε < |out k - v x k|} := by
    intro out hout
    by_contra hall
    simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hall
    have hsum : ∑ k : κ, |out k - v x k| ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * Δ * L / ε := by
      calc ∑ k : κ, |out k - v x k|
          ≤ ∑ _k : κ, (Δ / (2 * ε) + (Fintype.card κ : ℝ) * Δ * L / ε) :=
            Finset.sum_le_sum fun k _ => hall k
        _ = (Fintype.card κ : ℝ) * Δ / (2 * ε) + (Fintype.card κ : ℝ) ^ 2 * Δ * L / ε := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ (Fintype.card κ : ℝ) ^ 2 * Δ * L / ε + (Fintype.card κ : ℝ) ^ 2 * Δ * L / ε := by
            refine add_le_add ?_ le_rfl
            rw [div_le_div_iff₀ (by positivity) hε]
            have h1 : (Fintype.card κ : ℝ) * Δ ≤ (Fintype.card κ : ℝ) ^ 2 * Δ :=
              mul_le_mul_of_nonneg_right (by nlinarith) hΔ
            have h2 : (Fintype.card κ : ℝ) ^ 2 * Δ ≤ (Fintype.card κ : ℝ) ^ 2 * Δ * (2 * L) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
            have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hε.le
            linarith
        _ = 2 * (Fintype.card κ : ℝ) ^ 2 * Δ * L / ε := by ring
    exact not_lt_of_ge hsum hout
  exact ((discreteLaplaceVec v Δ ε hε x).toOuterMeasure.mono hsub).trans
    (discreteLaplaceVec_linf_accuracy v hΔ hε hβ x)

end DiscreteLaplaceVec

/-! ### Section 4: Monotone `t`-way disjunctions via low-degree Chebyshev approximation -/

section MonotoneDisjunctions

variable {ι α : Type*}

/-- Monotone disjunction query specified by indicator `y : α → Bool`: evaluates to `true` on row
`w : α → Bool` iff some coordinate `j` has `y j = true` and `w j = true`. -/
@[expose] def monotoneDisj [Fintype α] (y w : α → Bool) : Bool :=
  decide (∃ j : α, y j = true ∧ w j = true)

/-- Coefficient magnitude bound `2 ^ (4 * s) * s ^ s` for each row polynomial at degree
`s = chebyshevOrDeg t γ`. -/
@[expose] noncomputable def chebyshevCoeffBound (t : ℕ) (γ : ℝ) : ℝ :=
  let s := chebyshevOrDeg t γ
  (2 : ℝ) ^ (4 * s) * (s : ℝ) ^ s

/-- Empirical average of the row-wise Chebyshev multilinear polynomial coefficients on dataset
`x : ι → α → Bool`. -/
@[expose] noncomputable def chebyshevDisjCoeffs [Fintype ι] [DecidableEq α]
    (t : ℕ) (γ : ℝ) (x : ι → α → Bool) : MonomialIndex α (chebyshevOrDeg t γ) → ℝ :=
  fun I => (Fintype.card ι : ℝ)⁻¹ *
    ∑ i : ι, polyRowCoeff (chebyshevOrPoly t γ) (chebyshevOrDeg t γ) (x i) I

/-- Row-wise uniform approximation error of the Chebyshev polynomial on monotone `t`-way
disjunctions: for every `w, y : α → Bool` with `Cslib.BitString.weight y ≤ t` and `γ > 0`,
`|evalMultilinear (polyRowCoeff (chebyshevOrPoly t γ) (chebyshevOrDeg t γ) w) y -
  (if monotoneDisj y w then 1 else 0)| ≤ γ`. -/
theorem abs_evalMultilinear_polyRowCoeff_sub_disj_le [Fintype α] [DecidableEq α]
    (t : ℕ) {γ : ℝ} (hγ : 0 < γ) (w y : α → Bool) (hy : Cslib.BitString.weight y ≤ t) :
    |evalMultilinear (polyRowCoeff (chebyshevOrPoly t γ) (chebyshevOrDeg t γ) w) y -
        (if monotoneDisj y w then 1 else 0)| ≤ γ := by
  rw [evalMultilinear_polyRowCoeff (natDegree_chebyshevOrPoly_le t γ) w y]
  set k := (Finset.univ.filter fun j : α => w j = true ∧ y j = true).card
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hfalse : monotoneDisj y w = false := by
      rw [monotoneDisj, decide_eq_false_iff_not]
      rintro ⟨j, hyj, hwj⟩
      have hmem : j ∈ Finset.univ.filter fun j : α => w j = true ∧ y j = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj, hyj⟩
      exact (Finset.card_pos.mpr ⟨j, hmem⟩).ne' hk0
    rw [hk0, Nat.cast_zero, eval_zero_chebyshevOrPoly, hfalse, ite_eq_right (by decide), sub_self,
      abs_zero]
    exact hγ.le
  · have htrue : monotoneDisj y w = true := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hkpos
      have ⟨hwj, hyj⟩ := (Finset.mem_filter.mp hj).2
      exact decide_eq_true ⟨j, hyj, hwj⟩
    have hkt : k ≤ t := by
      refine (Finset.card_le_card fun j hj => ?_).trans hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩
    rw [htrue, ite_eq_left rfl]
    exact abs_eval_chebyshevOrPoly_sub_one_le t hγ hkpos hkt

/-- Empirical average Chebyshev approximation error on monotone `t`-way disjunctions: on any
nonempty dataset `x : ι → α → Bool`, `chebyshevDisjCoeffs t γ x` approximates
`countingQueryVec monotoneDisj x y` uniformly within `γ` for every `y` of weight at most `t`. -/
theorem abs_evalMultilinear_chebyshevDisjCoeffs_sub_le [Fintype ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] (t : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : ι → α → Bool)
    (y : α → Bool) (hy : Cslib.BitString.weight y ≤ t) :
    |evalMultilinear (chebyshevDisjCoeffs t γ x) y - countingQueryVec monotoneDisj x y| ≤ γ := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have heval : evalMultilinear (chebyshevDisjCoeffs t γ x) y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        evalMultilinear (polyRowCoeff (chebyshevOrPoly t γ) (chebyshevOrDeg t γ) (x i)) y := by
    simp only [evalMultilinear, chebyshevDisjCoeffs, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => by ring
  have hcount : countingQueryVec monotoneDisj x y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if monotoneDisj y (x i) then (1 : ℝ) else 0 := by
    rw [countingQueryVec, div_eq_inv_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [heval, hcount, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hn]
  calc (Fintype.card ι : ℝ)⁻¹ *
        |∑ i : ι, (evalMultilinear
            (polyRowCoeff (chebyshevOrPoly t γ) (chebyshevOrDeg t γ) (x i)) y -
          if monotoneDisj y (x i) then 1 else 0)|
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          |evalMultilinear
              (polyRowCoeff (chebyshevOrPoly t γ) (chebyshevOrDeg t γ) (x i)) y -
            if monotoneDisj y (x i) then 1 else 0| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, γ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ =>
            abs_evalMultilinear_polyRowCoeff_sub_disj_le t hγ (x i) y hy)
          (inv_nonneg.mpr hn.le)
    _ = γ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']

/-- Pointwise sensitivity of `chebyshevDisjCoeffs t γ` under `HammingAdjacent`: at most
`2 * chebyshevCoeffBound t γ / |ι|`. -/
theorem pointwiseSensitivity_chebyshevDisjCoeffs [Fintype ι] [DecidableEq α]
    (t : ℕ) (γ : ℝ) :
    PointwiseSensitivity HammingAdjacent (chebyshevDisjCoeffs (ι := ι) (α := α) t γ)
      (2 * chebyshevCoeffBound t γ / Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · intro x y _ I
    have hxy : x = y := funext fun i => hE.elim i
    rw [hxy, sub_self, abs_zero]
    simp [Fintype.card_eq_zero]
  · rw [pointwiseSensitivity_iff]
    intro I
    let f : (α → Bool) → ℝ := fun w => polyRowCoeff (chebyshevOrPoly t γ) (chebyshevOrDeg t γ) w I
    have hbound (w : α → Bool) : |f w| ≤ chebyshevCoeffBound t γ := by
      change |polyRowCoeff (chebyshevOrPoly t γ) (chebyshevOrDeg t γ) w I| ≤
        (2 : ℝ) ^ (4 * chebyshevOrDeg t γ) * (chebyshevOrDeg t γ : ℝ) ^ chebyshevOrDeg t γ
      exact (abs_polyRowCoeff_le w I).trans
        (mul_le_mul_of_nonneg_right (sum_abs_coeff_chebyshevOrPoly_le t γ) (by positivity))
    refine sensitivity_average_of_abs_sub_le (ι := ι) (f := f) fun a b => ?_
    calc |f a - f b|
        ≤ |f a| + |f b| := abs_sub (f a) (f b)
      _ ≤ chebyshevCoeffBound t γ + chebyshevCoeffBound t γ := add_le_add (hbound a) (hbound b)
      _ = 2 * chebyshevCoeffBound t γ := by ring

/-- Pure `(ε, 0)`-differentially private mechanism releasing a noisy degree-`chebyshevOrDeg t γ`
multilinear polynomial summary for all monotone `t`-way disjunctions on `α → Bool`. -/
noncomputable def chebyshevDisjMechanism [Fintype ι] [Fintype α] [DecidableEq α]
    (t : ℕ) (γ ε : ℝ) (hε : 0 < ε) (x : ι → α → Bool) :
    PMF (MonomialIndex α (chebyshevOrDeg t γ) → ℝ) :=
  discreteLaplaceVec (chebyshevDisjCoeffs t γ) (2 * chebyshevCoeffBound t γ / Fintype.card ι)
    ε hε x

/-- Defining equation for `chebyshevDisjMechanism`. -/
theorem chebyshevDisjMechanism_eq [Fintype ι] [Fintype α] [DecidableEq α]
    (t : ℕ) (γ ε : ℝ) (hε : 0 < ε) (x : ι → α → Bool) :
    chebyshevDisjMechanism t γ ε hε x =
      discreteLaplaceVec (chebyshevDisjCoeffs t γ)
        (2 * chebyshevCoeffBound t γ / Fintype.card ι) ε hε x := by
  rw [chebyshevDisjMechanism]

/-- **Privacy of `chebyshevDisjMechanism`**: pure `(ε, 0)`-differential privacy under
`HammingAdjacent` for every `ε > 0`. -/
theorem differentiallyPrivate_chebyshevDisjMechanism [Fintype ι] [Fintype α] [DecidableEq α]
    (t : ℕ) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent (chebyshevDisjMechanism (ι := ι) (α := α) t γ ε hε)
      ε 0 :=
  differentiallyPrivate_discreteLaplaceVec (pointwiseSensitivity_chebyshevDisjCoeffs t γ) hε

/-- **Simultaneous uniform accuracy of `chebyshevDisjMechanism`**: on any nonempty dataset
`x : ι → α → Bool`, for every `t : ℕ`, `γ > 0`, `ε > 0`, and `β > 0`, evaluating the released
summary answers all monotone `t`-way disjunctions simultaneously within
`γ + 4 * C² * M * log (2 * C / β) / (ε * |ι|)` except with probability at most `β`, where
`C = |MonomialIndex α (chebyshevOrDeg t γ)|` and `M = chebyshevCoeffBound t γ`. -/
theorem chebyshevDisjMechanism_accuracy [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
    (t : ℕ) {γ ε β : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hβ : 0 < β) (x : ι → α → Bool) :
    (chebyshevDisjMechanism t γ ε hε x).toOuterMeasure
        {summary | ∃ y : α → Bool, Cslib.BitString.weight y ≤ t ∧
          γ + 4 * (Fintype.card (MonomialIndex α (chebyshevOrDeg t γ)) : ℝ) ^ 2 *
              chebyshevCoeffBound t γ *
              Real.log (2 * Fintype.card (MonomialIndex α (chebyshevOrDeg t γ)) / β) /
              (ε * Fintype.card ι) <
            |evalMultilinear summary y - countingQueryVec monotoneDisj x y|} ≤
      ENNReal.ofReal β := by
  set C : ℝ := (Fintype.card (MonomialIndex α (chebyshevOrDeg t γ)) : ℝ)
  set M : ℝ := chebyshevCoeffBound t γ
  have hM : 0 ≤ M := by
    simp only [M, chebyshevCoeffBound]
    positivity
  have hΔ : 0 ≤ 2 * M / Fintype.card ι := div_nonneg (by positivity) (Nat.cast_nonneg _)
  have hsub :
      {summary : MonomialIndex α (chebyshevOrDeg t γ) → ℝ |
        ∃ y : α → Bool, Cslib.BitString.weight y ≤ t ∧
          γ + 4 * C ^ 2 * M * Real.log (2 * C / β) / (ε * Fintype.card ι) <
            |evalMultilinear summary y - countingQueryVec monotoneDisj x y|} ⊆
      {summary | 2 * C ^ 2 * (2 * M / Fintype.card ι) * Real.log (2 * C / β) / ε <
        ∑ I : MonomialIndex α (chebyshevOrDeg t γ),
          |summary I - chebyshevDisjCoeffs t γ x I|} := by
    intro summary ⟨y, hy, herr⟩
    have happrox := abs_evalMultilinear_chebyshevDisjCoeffs_sub_le t hγ x y hy
    have hpert := abs_evalMultilinear_sub_le summary (chebyshevDisjCoeffs t γ x) y
    have htri : |evalMultilinear summary y - countingQueryVec monotoneDisj x y| ≤
        |evalMultilinear summary y - evalMultilinear (chebyshevDisjCoeffs t γ x) y| +
          |evalMultilinear (chebyshevDisjCoeffs t γ x) y - countingQueryVec monotoneDisj x y| :=
      abs_sub_le _ _ _
    have hrew : 2 * C ^ 2 * (2 * M / Fintype.card ι) * Real.log (2 * C / β) / ε =
        4 * C ^ 2 * M * Real.log (2 * C / β) / (ε * Fintype.card ι) := by ring
    rw [Set.mem_ofPred_eq, hrew]
    linarith
  exact ((chebyshevDisjMechanism t γ ε hε x).toOuterMeasure.mono hsub).trans
    (discreteLaplaceVec_l1_accuracy (chebyshevDisjCoeffs t γ) hΔ hε hβ x)

end MonotoneDisjunctions

/-! ### Section 5: General (non-monotone) `t`-way conjunctions / marginals -/

section GeneralMarginals

/-- Evaluate a conjunction (marginal) query `q : Cslib.BitString.PartialAssignment (Fin d)` on a
Boolean record `w : Fin d → Bool`: `true` iff `q.Agrees w` (every fixed coordinate `j` with
`q j = some b` satisfies `w j = b`). -/
@[expose] def evalMarginalQuery {d : ℕ} (q : Cslib.BitString.PartialAssignment (Fin d))
    (w : Fin d → Bool) : Bool :=
  decide (q.Agrees w)

/-- Literal-doubling lift `Fin d → Bool` into `Fin d × Bool → Bool`: coordinate `(j, b)` indicates
whether `w j = b`. -/
@[expose] def liftLiterals {d : ℕ} (w : Fin d → Bool) : Fin d × Bool → Bool :=
  fun jb => decide (w jb.1 = jb.2)

/-- Disjunction indicator on `Fin d × Bool` corresponding to the negation of `q`: sets
`(j, !b)` to `true` whenever `q j = some b`. -/
@[expose] def marginalNegDisj {d : ℕ} (q : Cslib.BitString.PartialAssignment (Fin d)) :
    Fin d × Bool → Bool :=
  fun jb => decide (q jb.1 = some !jb.2)

/-- The negated-disjunction indicator of `q` has Hamming weight `q.support.card`. -/
theorem weight_marginalNegDisj {d : ℕ} (q : Cslib.BitString.PartialAssignment (Fin d)) :
    Cslib.BitString.weight (marginalNegDisj q) = q.support.card := by
  unfold Cslib.BitString.weight marginalNegDisj
  refine Finset.card_bij (fun jb _ => jb.1) (fun jb hjb => ?_) (fun jb₁ h₁ jb₂ h₂ heq => ?_)
    (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hjb
    rw [Cslib.BitString.PartialAssignment.mem_support, hjb]
    rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at h₁ h₂
    rw [heq] at h₁
    have hopt : (!jb₁.2 : Bool) = !jb₂.2 := Option.some.inj (h₁.symm.trans h₂)
    exact Prod.ext heq (by cases hb₁ : jb₁.2 <;> cases hb₂ : jb₂.2 <;> simp_all)
  · rw [Cslib.BitString.PartialAssignment.mem_support] at hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hj
    exact ⟨(j, !b), by simp [hb], rfl⟩

/-- `evalMarginalQuery q w` equals the negation of the monotone disjunction `marginalNegDisj q` on
`liftLiterals w`. -/
theorem evalMarginalQuery_eq_not_monotoneDisj {d : ℕ}
    (q : Cslib.BitString.PartialAssignment (Fin d)) (w : Fin d → Bool) :
    evalMarginalQuery q w = !monotoneDisj (marginalNegDisj q) (liftLiterals w) := by
  unfold evalMarginalQuery monotoneDisj marginalNegDisj liftLiterals
  by_cases h : q.Agrees w
  · rw [decide_eq_true h]
    have hno : ¬ ∃ jb : Fin d × Bool,
        decide (q jb.1 = some !jb.2) = true ∧ decide (w jb.1 = jb.2) = true := by
      rintro ⟨⟨j, b⟩, h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2
      have hwj := h j (!b) h1
      cases b <;> simp_all
    rw [decide_eq_false hno]
    rfl
  · rw [decide_eq_false h]
    simp only [Cslib.BitString.PartialAssignment.Agrees, not_forall] at h
    obtain ⟨j, b, hq, hne⟩ := h
    have hex : ∃ jb : Fin d × Bool,
        decide (q jb.1 = some !jb.2) = true ∧ decide (w jb.1 = jb.2) = true := by
      refine ⟨(j, !b), by simp [hq], ?_⟩
      cases hw : w j <;> cases b <;> simp_all
    rw [decide_eq_true hex]
    rfl

/-- On a nonempty dataset `x : ι → Fin d → Bool`, the empirical answer to `q` equals `1` minus the
empirical answer to its negated monotone disjunction on `liftLiterals ∘ x`. -/
theorem countingQueryVec_evalMarginalQuery {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (x : ι → Fin d → Bool) (q : Cslib.BitString.PartialAssignment (Fin d)) :
    countingQueryVec evalMarginalQuery x q =
      1 - countingQueryVec monotoneDisj (fun i => liftLiterals (x i)) (marginalNegDisj q) := by
  classical
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold countingQueryVec
  have hcompl :
      (Finset.univ.filter fun i : ι => evalMarginalQuery q (x i) = true).card +
        (Finset.univ.filter fun i : ι =>
          monotoneDisj (marginalNegDisj q) (liftLiterals (x i)) = true).card =
      Fintype.card ι := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : ι => evalMarginalQuery q (x i) = true)
        (Finset.univ.filter fun i : ι =>
          monotoneDisj (marginalNegDisj q) (liftLiterals (x i)) = true) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => by
        rw [evalMarginalQuery_eq_not_monotoneDisj, h2] at h1
        exact Bool.false_ne_true h1
    have hunion :
        (Finset.univ.filter fun i : ι => evalMarginalQuery q (x i) = true) ∪
          (Finset.univ.filter fun i : ι =>
            monotoneDisj (marginalNegDisj q) (liftLiterals (x i)) = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        evalMarginalQuery_eq_not_monotoneDisj]
      cases monotoneDisj (marginalNegDisj q) (liftLiterals (x i)) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hcast :
      ((Finset.univ.filter fun i : ι => evalMarginalQuery q (x i) = true).card : ℝ) +
        ((Finset.univ.filter fun i : ι =>
          monotoneDisj (marginalNegDisj q) (liftLiterals (x i)) = true).card : ℝ) =
      (Fintype.card ι : ℝ) := by exact_mod_cast hcompl
  field_simp
  linarith

/-- Evaluate a conjunction (marginal) query `q` from a noisy multilinear polynomial summary over
`Fin d × Bool`: returns `1 - evalMultilinear summary (marginalNegDisj q)`. -/
@[expose] def evalMarginalSummary {d s : ℕ}
    (summary : MonomialIndex (Fin d × Bool) s → ℝ)
    (q : Cslib.BitString.PartialAssignment (Fin d)) : ℝ :=
  1 - evalMultilinear summary (marginalNegDisj q)

/-- Pure `(ε, 0)`-differentially private mechanism releasing a low-degree polynomial summary
(`MonomialIndex (Fin d × Bool) (chebyshevOrDeg t (α / 2)) → ℝ`) for all `t`-way conjunction
(marginal) queries on `{0, 1}^d`. -/
noncomputable def chebyshevMarginalsMechanism {ι : Type*} [Fintype ι]
    (d t : ℕ) (α ε : ℝ) (hε : 0 < ε) (x : ι → Fin d → Bool) :
    PMF (MonomialIndex (Fin d × Bool) (chebyshevOrDeg t (α / 2)) → ℝ) :=
  chebyshevDisjMechanism t (α / 2) ε hε (fun i => liftLiterals (x i))

/-- Defining equation for `chebyshevMarginalsMechanism`. -/
theorem chebyshevMarginalsMechanism_eq {ι : Type*} [Fintype ι]
    (d t : ℕ) (α ε : ℝ) (hε : 0 < ε) (x : ι → Fin d → Bool) :
    chebyshevMarginalsMechanism d t α ε hε x =
      chebyshevDisjMechanism t (α / 2) ε hε (fun i => liftLiterals (x i)) := by
  rw [chebyshevMarginalsMechanism]

/-- **Privacy of `chebyshevMarginalsMechanism`**: pure `(ε, 0)`-differential privacy under
`HammingAdjacent` on `ι → Fin d → Bool` for every `ε > 0`. -/
theorem differentiallyPrivate_chebyshevMarginalsMechanism {ι : Type*} [Fintype ι]
    (d t : ℕ) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent (chebyshevMarginalsMechanism (ι := ι) d t α ε hε)
      ε 0 := by
  intro x y hxy S
  have hlift : HammingAdjacent (fun i => liftLiterals (x i)) (fun i => liftLiterals (y i)) := by
    intro i hi j hj
    exact hxy (fun heq => hi (congrArg liftLiterals heq))
      (fun heq => hj (congrArg liftLiterals heq))
  exact differentiallyPrivate_chebyshevDisjMechanism (ι := ι) (α := Fin d × Bool) t (α / 2) hε
    hlift S

/-- **Simultaneous finite-sample accuracy of `chebyshevMarginalsMechanism`**: on any nonempty
dataset `x : ι → Fin d → Bool`, for every `d, t : ℕ`, `α > 0`, `ε > 0`, and `β > 0`, evaluating
the released summary via `evalMarginalSummary` answers all `t`-way conjunction (marginal) queries
simultaneously within `α / 2 + 4 * C² * M * log (2 * C / β) / (ε * |ι|)` except with probability
at most `β`, where `C = |MonomialIndex (Fin d × Bool) (chebyshevOrDeg t (α / 2))|` and
`M = chebyshevCoeffBound t (α / 2)`. -/
theorem chebyshevMarginalsMechanism_accuracy {ι : Type*} [Fintype ι] [Nonempty ι]
    (d t : ℕ) {α ε β : ℝ} (hα : 0 < α) (hε : 0 < ε) (hβ : 0 < β) (x : ι → Fin d → Bool) :
    (chebyshevMarginalsMechanism d t α ε hε x).toOuterMeasure
        {summary | ∃ q : Cslib.BitString.PartialAssignment (Fin d), q.support.card ≤ t ∧
          α / 2 + 4 * (Fintype.card (MonomialIndex (Fin d × Bool)
              (chebyshevOrDeg t (α / 2))) : ℝ) ^ 2 *
              chebyshevCoeffBound t (α / 2) *
              Real.log (2 * Fintype.card (MonomialIndex (Fin d × Bool)
                (chebyshevOrDeg t (α / 2))) / β) /
              (ε * Fintype.card ι) <
            |evalMarginalSummary summary q - countingQueryVec evalMarginalQuery x q|} ≤
      ENNReal.ofReal β := by
  set C : ℝ := (Fintype.card (MonomialIndex (Fin d × Bool) (chebyshevOrDeg t (α / 2))) : ℝ)
  set M : ℝ := chebyshevCoeffBound t (α / 2)
  have hsub :
      {summary : MonomialIndex (Fin d × Bool) (chebyshevOrDeg t (α / 2)) → ℝ |
        ∃ q : Cslib.BitString.PartialAssignment (Fin d), q.support.card ≤ t ∧
          α / 2 + 4 * C ^ 2 * M * Real.log (2 * C / β) / (ε * Fintype.card ι) <
            |evalMarginalSummary summary q - countingQueryVec evalMarginalQuery x q|} ⊆
      {summary | ∃ y : Fin d × Bool → Bool, Cslib.BitString.weight y ≤ t ∧
        α / 2 + 4 * C ^ 2 * M * Real.log (2 * C / β) / (ε * Fintype.card ι) <
          |evalMultilinear summary y -
            countingQueryVec monotoneDisj (fun i => liftLiterals (x i)) y|} := by
    intro summary ⟨q, hq, herr⟩
    refine ⟨marginalNegDisj q, (weight_marginalNegDisj q).trans_le hq, ?_⟩
    rw [evalMarginalSummary, countingQueryVec_evalMarginalQuery x q,
      show (1 - evalMultilinear summary (marginalNegDisj q)) -
        (1 - countingQueryVec monotoneDisj (fun i => liftLiterals (x i)) (marginalNegDisj q)) =
        -(evalMultilinear summary (marginalNegDisj q) -
          countingQueryVec monotoneDisj (fun i => liftLiterals (x i)) (marginalNegDisj q)) by ring,
      abs_neg] at herr
    exact herr
  exact ((chebyshevMarginalsMechanism d t α ε hε x).toOuterMeasure.mono hsub).trans
    (chebyshevDisjMechanism_accuracy t (half_pos hα) hε hβ (fun i => liftLiterals (x i)))

/-- Summary dimension bound on the literal-doubled domain `Fin d × Bool`: for `2 ≤ d` and every
degree `s : ℕ`, `|MonomialIndex (Fin d × Bool) s| ≤ d ^ (3 * s)`. -/
theorem card_monomialIndex_prod_bool_le {d : ℕ} (hd : 2 ≤ d) (s : ℕ) :
    Fintype.card (MonomialIndex (Fin d × Bool) s) ≤ d ^ (3 * s) := by
  have hcard : Fintype.card (MonomialIndex (Fin d × Bool) s) ≤ (2 * d + 1) ^ s := by
    simpa [Fintype.card_prod, Fintype.card_bool, mul_comm] using
      card_monomialIndex_le (α := Fin d × Bool) s
  have h2d1 : 2 * d + 1 ≤ d ^ 3 := by
    have : 4 * d ≤ d ^ 3 :=
      (Nat.mul_le_mul_right d (by nlinarith : 4 ≤ d ^ 2)).trans_eq (by ring)
    omega
  exact hcard.trans ((Nat.pow_le_pow_left h2d1 s).trans_eq (pow_mul d 3 s).symm)

/-- Row-polynomial coefficient magnitude bound in terms of `d`: for `2 ≤ d` and `t ≤ d`,
`chebyshevCoeffBound t γ ≤ d ^ (5 * chebyshevOrDeg t γ)`. -/
theorem chebyshevCoeffBound_le_pow {d t : ℕ} (hd : 2 ≤ d) (htd : t ≤ d) (γ : ℝ) :
    chebyshevCoeffBound t γ ≤ (d : ℝ) ^ (5 * chebyshevOrDeg t γ) := by
  set s := chebyshevOrDeg t γ
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h16d : (16 : ℝ) * s ≤ (d : ℝ) ^ 5 := by
    have hsR : (s : ℝ) ≤ d := by exact_mod_cast (chebyshevOrDeg_le_left t γ).trans htd
    have h16 : (16 : ℝ) ≤ (d : ℝ) ^ 4 :=
      (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hdR 4)
    exact (mul_le_mul h16 hsR (Nat.cast_nonneg s) (by positivity)).trans_eq (by ring)
  have hM_eq : chebyshevCoeffBound t γ = (16 * (s : ℝ)) ^ s := by
    change (2 : ℝ) ^ (4 * s) * (s : ℝ) ^ s = (16 * (s : ℝ)) ^ s
    rw [mul_pow, pow_mul]
    norm_num
  exact hM_eq.le.trans ((pow_le_pow_left₀ (by positivity) h16d s).trans_eq (pow_mul _ 5 s).symm)

private theorem chebyshevMarginals_noise_bound_le {d t : ℕ} (hd : 2 ≤ d) (ht1 : 1 ≤ t)
    (htd : t ≤ d) {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    8 * (Fintype.card (MonomialIndex (Fin d × Bool) (chebyshevOrDeg t (α / 2))) : ℝ) ^ 2 *
        chebyshevCoeffBound t (α / 2) *
        Real.log (2 * Fintype.card (MonomialIndex (Fin d × Bool)
          (chebyshevOrDeg t (α / 2))) / β) / α ≤
      (d : ℝ) ^ (110 * Real.sqrt t * Real.log (4 / α)) * (1 + Real.log (1 / β)) := by
  set s := chebyshevOrDeg t (α / 2)
  set C : ℝ := (Fintype.card (MonomialIndex (Fin d × Bool) s) : ℝ)
  set M : ℝ := chebyshevCoeffBound t (α / 2)
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hs1 : 1 ≤ s := chebyshevOrDeg_pos ht1 (α / 2)
  have hC1 : (1 : ℝ) ≤ C :=
    Nat.one_le_cast.mpr (Fintype.card_pos (α := MonomialIndex (Fin d × Bool) s))
  have hC_le : C ≤ (d : ℝ) ^ (3 * s) :=
    (Nat.cast_le.mpr (card_monomialIndex_prod_bool_le hd s)).trans_eq (Nat.cast_pow d (3 * s))
  have h8CM : 8 * C ^ 2 * M ≤ (d : ℝ) ^ (14 * s) := by
    have h8 : (8 : ℝ) ≤ (d : ℝ) ^ (3 * s) :=
      ((by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hdR 3)).trans
        (pow_le_pow_right₀ hd1 (by omega : 3 ≤ 3 * s))
    refine (mul_le_mul (mul_le_mul h8 (pow_le_pow_left₀ (by linarith) hC_le 2)
      (by positivity) (by positivity)) (chebyshevCoeffBound_le_pow hd htd (α / 2))
      (by
        unfold chebyshevCoeffBound
        positivity)
      (by positivity)).trans_eq ?_
    rw [← pow_mul, ← pow_add, ← pow_add, show 3 * s + 3 * s * 2 + 5 * s = 14 * s by omega]
  have hlogβ : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ).mpr hβ1)
  have hlog_le : Real.log (2 * C / β) ≤ (d : ℝ) ^ (4 * s) * (1 + Real.log (1 / β)) := by
    have h2C : 2 * C ≤ (d : ℝ) ^ (4 * s) :=
      (mul_le_mul (hdR.trans (by simpa using pow_le_pow_right₀ hd1 hs1)) hC_le
        (by linarith) (by positivity)).trans_eq (by rw [← pow_add, show s + 3 * s = 4 * s by omega])
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    nlinarith [(Real.log_le_self (by positivity)).trans h2C, one_le_pow₀ hd1 (n := 4 * s)]
  have hinvα : 1 / α ≤ (d : ℝ) ^ (2 * Real.sqrt t * Real.log (4 / α)) := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt t :=
      (Real.le_sqrt zero_le_one (Nat.cast_nonneg _)).mpr (by exact_mod_cast ht1)
    have hlogα_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
    have hlog4 : Real.log (1 / α) ≤ Real.log (4 / α) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hα.le)
    have hlog_prod : Real.log (1 / α) ≤ Real.sqrt t * Real.log (4 / α) := by
      nlinarith [hlogα_nn.trans hlog4]
    have h2logd : (1 : ℝ) ≤ 2 * Real.log d := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hdR]
    rw [Real.rpow_def_of_pos hdpos, ← Real.exp_log (div_pos one_pos hα)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h18s : (d : ℝ) ^ (14 * s) * (d : ℝ) ^ (4 * s) ≤
      (d : ℝ) ^ (108 * Real.sqrt t * Real.log (4 / α)) := by
    have hs_real : (s : ℝ) ≤ 6 * Real.sqrt t * Real.log (4 / α) := by
      simpa [show 2 / (α / 2) = 4 / α by ring] using
        chebyshevOrDeg_le_real t (half_pos hα) (by linarith)
    rw [← pow_add, show 14 * s + 4 * s = 18 * s by omega, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by cast_linarith)
  have hlogCβ_nn : 0 ≤ Real.log (2 * C / β) := Real.log_nonneg ((one_le_div hβ).mpr (by nlinarith))
  have h2 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h18s
      (Real.rpow_nonneg hdpos.le (2 * Real.sqrt t * Real.log (4 / α))))
    (by linarith : 0 ≤ 1 + Real.log (1 / β))).trans_eq (by
      rw [← Real.rpow_add hdpos, show 108 * Real.sqrt t * Real.log (4 / α) +
        2 * Real.sqrt t * Real.log (4 / α) = 110 * Real.sqrt t * Real.log (4 / α) by ring])
  exact (div_eq_mul_one_div _ _).trans_le (((mul_le_mul (mul_le_mul h8CM hlog_le hlogCβ_nn
    (by positivity)) hinvα (by positivity) (by positivity)).trans_eq (by ring)).trans h2)

/-- **Simultaneous `(α, β)`-accuracy under explicit sufficient sample size**: for `2 ≤ d`,
`1 ≤ t ≤ d`, `0 < α ≤ 1`, `0 < β`, and `0 < ε`, whenever
`d ^ (110 * √t * log (4 / α)) * (1 + log (1 / β)) / ε ≤ |ι|`,
`chebyshevMarginalsMechanism d t α ε hε` answers all `t`-way conjunction (marginal) queries
simultaneously within additive error `α` except with probability at most `β`. -/
theorem chebyshevMarginalsMechanism_accuracy_of_sample_bound {ι : Type*} [Fintype ι]
    {d t : ℕ} (hd : 2 ≤ d) (ht1 : 1 ≤ t) (htd : t ≤ d)
    {α ε β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hβ : 0 < β)
    (hn : (d : ℝ) ^ (110 * Real.sqrt t * Real.log (4 / α)) * (1 + Real.log (1 / β)) / ε ≤
      Fintype.card ι) (x : ι → Fin d → Bool) :
    (chebyshevMarginalsMechanism d t α ε hε x).toOuterMeasure
        {summary | ∃ q : Cslib.BitString.PartialAssignment (Fin d), q.support.card ≤ t ∧
          α < |evalMarginalSummary summary q - countingQueryVec evalMarginalQuery x q|} ≤
      ENNReal.ofReal β := by
  by_cases hβ1 : 1 < β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr hβ1.le)
  push Not at hβ1
  have hlogβ : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ).mpr hβ1)
  have hdpos : (0 : ℝ) < d := by cast_linarith
  have hnum_pos : 0 < (d : ℝ) ^ (110 * Real.sqrt t * Real.log (4 / α)) *
      (1 + Real.log (1 / β)) / ε :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hdpos _) (by linarith)) hε
  have hcard_pos : (0 : ℝ) < Fintype.card ι := lt_of_lt_of_le hnum_pos hn
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hcard_pos)
  set C : ℝ := (Fintype.card (MonomialIndex (Fin d × Bool) (chebyshevOrDeg t (α / 2))) : ℝ)
  set M : ℝ := chebyshevCoeffBound t (α / 2)
  have hnoise_le :
      4 * C ^ 2 * M * Real.log (2 * C / β) / (ε * Fintype.card ι) ≤ α / 2 := by
    have hbound := chebyshevMarginals_noise_bound_le hd ht1 htd hα hα1 hβ hβ1
    have h8 : 8 * C ^ 2 * M * Real.log (2 * C / β) / (ε * α) ≤ Fintype.card ι := by
      have hdiv := div_le_div_of_nonneg_right hbound hε.le
      rw [div_div, mul_comm α ε] at hdiv
      exact hdiv.trans hn
    rw [div_le_iff₀ (mul_pos hε hα)] at h8
    rw [div_le_iff₀ (mul_pos hε hcard_pos)]
    linarith
  have hsub :
      {summary : MonomialIndex (Fin d × Bool) (chebyshevOrDeg t (α / 2)) → ℝ |
        ∃ q : Cslib.BitString.PartialAssignment (Fin d), q.support.card ≤ t ∧
          α < |evalMarginalSummary summary q - countingQueryVec evalMarginalQuery x q|} ⊆
      {summary | ∃ q : Cslib.BitString.PartialAssignment (Fin d), q.support.card ≤ t ∧
        α / 2 + 4 * C ^ 2 * M * Real.log (2 * C / β) / (ε * Fintype.card ι) <
          |evalMarginalSummary summary q - countingQueryVec evalMarginalQuery x q|} := by
    intro summary ⟨q, hq, herr⟩
    exact ⟨q, hq, lt_of_le_of_lt (by linarith) herr⟩
  exact ((chebyshevMarginalsMechanism d t α ε hε x).toOuterMeasure.mono hsub).trans
    (chebyshevMarginalsMechanism_accuracy d t hα hε hβ x)

/-- **Combined privacy and simultaneous `(α, 1 / 3)`-accuracy for `t`-way marginals**:
for `2 ≤ d`, `1 ≤ t ≤ d`, `0 < α ≤ 1`, and `0 < ε`, whenever
`d ^ (112 * √t * log (4 / α)) / ε ≤ |ι|`, the single mechanism
`chebyshevMarginalsMechanism d t α ε hε` is both `(ε, 0)`-differentially private under
`HammingAdjacent` and answers all `t`-way conjunction (marginal) queries simultaneously within
additive error `α` except with probability at most `1 / 3`. -/
theorem chebyshevMarginals_accuracy_two_thirds {ι : Type*} [Fintype ι]
    {d t : ℕ} (hd : 2 ≤ d) (ht1 : 1 ≤ t) (htd : t ≤ d)
    {α ε : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε)
    (hn : (d : ℝ) ^ (112 * Real.sqrt t * Real.log (4 / α)) / ε ≤ Fintype.card ι) :
    DifferentiallyPrivate HammingAdjacent (chebyshevMarginalsMechanism (ι := ι) d t α ε hε) ε 0 ∧
      ∀ x : ι → Fin d → Bool,
        (chebyshevMarginalsMechanism d t α ε hε x).toOuterMeasure
            {summary | ∃ q : Cslib.BitString.PartialAssignment (Fin d), q.support.card ≤ t ∧
              α < |evalMarginalSummary summary q - countingQueryVec evalMarginalQuery x q|} ≤
          ENNReal.ofReal (1 / 3) := by
  refine ⟨differentiallyPrivate_chebyshevMarginalsMechanism d t α hε, fun x => ?_⟩
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hlog3 : 1 + Real.log (1 / (1 / 3 : ℝ)) ≤ (d : ℝ) ^ (2 * Real.sqrt t * Real.log (4 / α)) := by
    have h3 : Real.log 3 ≤ 2 := by
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        nlinarith
      exact (Real.log_le_log (by norm_num) he2).trans_eq (Real.log_exp 2)
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt t := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
      exact_mod_cast ht1
    have hlog4 : (1 : ℝ) ≤ Real.log (4 / α) := by
      have h4 : Real.exp 1 ≤ 4 / α := by
        have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have h4le : (4 : ℝ) ≤ 4 / α := by
          rw [le_div_iff₀ hα]
          linarith
        linarith
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h4)
    have hexp2 : (2 : ℝ) ≤ 2 * Real.sqrt t * Real.log (4 / α) := by nlinarith
    have h4le : (4 : ℝ) ≤ (d : ℝ) ^ (2 * Real.sqrt t * Real.log (4 / α)) := by
      calc (4 : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            nlinarith
        _ ≤ (d : ℝ) ^ (2 * Real.sqrt t * Real.log (4 / α)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp2
    rw [show (1 / (1 / 3 : ℝ)) = 3 by norm_num]
    linarith
  have hn' :
      (d : ℝ) ^ (110 * Real.sqrt t * Real.log (4 / α)) * (1 + Real.log (1 / (1 / 3 : ℝ))) / ε ≤
        Fintype.card ι := by
    refine (div_le_div_of_nonneg_right ?_ hε.le).trans hn
    calc (d : ℝ) ^ (110 * Real.sqrt t * Real.log (4 / α)) * (1 + Real.log (1 / (1 / 3 : ℝ)))
        ≤ (d : ℝ) ^ (110 * Real.sqrt t * Real.log (4 / α)) *
            (d : ℝ) ^ (2 * Real.sqrt t * Real.log (4 / α)) :=
          mul_le_mul_of_nonneg_left hlog3 (Real.rpow_nonneg hdpos.le _)
      _ = (d : ℝ) ^ (112 * Real.sqrt t * Real.log (4 / α)) := by
          rw [← Real.rpow_add hdpos]
          congr 1
          ring
  exact chebyshevMarginalsMechanism_accuracy_of_sample_bound hd ht1 htd hα hα1 hε
    (by norm_num) hn' x

end GeneralMarginals

/-! ### Non-vacuity witnesses -/

/-- Non-vacuous concrete witness for `chebyshevOrPoly` at `t = 4`, `γ = 1 / 4`:
`g(0) = 0`, `|g(k) - 1| ≤ 1 / 4` on `{1, 2, 3, 4}`, degree `≤ 4`, and `ℓ₁` norm `≤ 2 ^ 16`. -/
private example :
    (chebyshevOrPoly 4 (1 / 4)).eval 0 = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 4 → |(chebyshevOrPoly 4 (1 / 4)).eval (k : ℝ) - 1| ≤ 1 / 4) ∧
      (chebyshevOrPoly 4 (1 / 4)).natDegree ≤ 4 ∧
      ((chebyshevOrPoly 4 (1 / 4)).sum fun _ a => |a|) ≤ (2 : ℝ) ^ 16 := by
  have hdeg : chebyshevOrDeg 4 (1 / 4) ≤ 4 := chebyshevOrDeg_le_left 4 (1 / 4)
  refine ⟨eval_zero_chebyshevOrPoly 4 (1 / 4),
    fun k hk1 hk4 => abs_eval_chebyshevOrPoly_sub_one_le 4 (by norm_num) hk1 hk4,
    (natDegree_chebyshevOrPoly_le 4 (1 / 4)).trans hdeg,
    (sum_abs_coeff_chebyshevOrPoly_le 4 (1 / 4)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))⟩

/-- Non-vacuous concrete witness for `chebyshevMarginalsMechanism` on `d = 2`, `t = 1`, `α = 1 / 2`,
`ε = 1`, and a dataset `x : Fin 10 → Fin 2 → Bool`, verifying simultaneous accuracy over all `1`-way
partial-assignment marginal queries and concretely evaluating a negated literal `x₀ = false`. -/
private example (x : Fin 10 → Fin 2 → Bool) :
    let q₀ : Cslib.BitString.PartialAssignment (Fin 2) :=
      Function.update Cslib.BitString.PartialAssignment.empty 0 (some false)
    q₀.support.card = 1 ∧
      evalMarginalQuery q₀ (fun _ => false) = true ∧
      evalMarginalQuery q₀ (fun _ => true) = false ∧
      DifferentiallyPrivate HammingAdjacent
          (chebyshevMarginalsMechanism (ι := Fin 10) 2 1 (1 / 2) 1 one_pos) 1 0 ∧
      (chebyshevMarginalsMechanism (ι := Fin 10) 2 1 (1 / 2) 1 one_pos x).toOuterMeasure
          {summary | ∃ q : Cslib.BitString.PartialAssignment (Fin 2), q.support.card ≤ 1 ∧
            (1 / 2 : ℝ) / 2 +
                4 * (Fintype.card (MonomialIndex (Fin 2 × Bool)
                    (chebyshevOrDeg 1 ((1 / 2) / 2))) : ℝ) ^ 2 *
                  chebyshevCoeffBound 1 ((1 / 2) / 2) *
                  Real.log (2 * Fintype.card (MonomialIndex (Fin 2 × Bool)
                    (chebyshevOrDeg 1 ((1 / 2) / 2))) / (1 / 3)) /
                  (1 * Fintype.card (Fin 10)) <
              |evalMarginalSummary summary q - countingQueryVec evalMarginalQuery x q|} ≤
        ENNReal.ofReal (1 / 3) := by
  refine ⟨by decide, by decide, by decide,
    differentiallyPrivate_chebyshevMarginalsMechanism 2 1 (1 / 2) one_pos,
    chebyshevMarginalsMechanism_accuracy 2 1 (by norm_num) one_pos (by norm_num) x⟩

/-- Non-vacuous concrete witness for the Chebyshev branch (`rawChebyshevOrDeg t γ < t`) at `t = 20`,
`γ = 1 / 2`, where `chebyshevOrDeg 20 (1 / 2) = 10 < 20` strictly beats the exact degree `20`. -/
private example :
    chebyshevOrDeg 20 (1 / 2) = 10 ∧
      (chebyshevOrPoly 20 (1 / 2)).natDegree ≤ 10 ∧
      (chebyshevOrPoly 20 (1 / 2)).eval 0 = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 20 → |(chebyshevOrPoly 20 (1 / 2)).eval (k : ℝ) - 1| ≤ 1 / 2 := by
  have hceil : ⌈(1 : ℝ) / (1 / 2 : ℝ)⌉₊ = 2 := by norm_num
  have hsqrt : Nat.sqrt 20 = 4 :=
    ((Nat.eq_sqrt (a := 4) (n := 20)).mpr ⟨by norm_num, by norm_num⟩).symm
  have hlog : Nat.log 2 2 = 1 :=
    le_antisymm
      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num : 2 < 2 ^ 2)))
      (Nat.le_log_of_pow_le one_lt_two (by norm_num : 2 ^ 1 ≤ 2))
  have hdeg : chebyshevOrDeg 20 (1 / 2) = 10 := by
    simp only [chebyshevOrDeg, hceil, hsqrt, hlog]
    norm_num
  refine ⟨hdeg, hdeg ▸ natDegree_chebyshevOrPoly_le 20 (1 / 2),
    eval_zero_chebyshevOrPoly 20 (1 / 2),
    fun k hk1 hk20 => abs_eval_chebyshevOrPoly_sub_one_le 20 (by norm_num) hk1 hk20⟩

/-- Non-vacuous concrete witness for `chebyshevMarginals_accuracy_two_thirds` in the `< 1` error
regime (`d = 2`, `t = 1`, `α = 1 / 2`, `ε = 1`, `ι = Fin (2 ^ 240)`). -/
private example :
    DifferentiallyPrivate HammingAdjacent
        (chebyshevMarginalsMechanism (ι := Fin (2 ^ 240)) 2 1 (1 / 2) 1 one_pos) 1 0 ∧
      ∀ x : Fin (2 ^ 240) → Fin 2 → Bool,
        (chebyshevMarginalsMechanism 2 1 (1 / 2) 1 one_pos x).toOuterMeasure
            {summary | ∃ q : Cslib.BitString.PartialAssignment (Fin 2), q.support.card ≤ 1 ∧
              (1 / 2 : ℝ) <
                |evalMarginalSummary summary q - countingQueryVec evalMarginalQuery x q|} ≤
          ENNReal.ofReal (1 / 3) := by
  refine chebyshevMarginals_accuracy_two_thirds (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) one_pos ?_
  have hlog8 : Real.log (4 / (1 / 2 : ℝ)) ≤ 3 * (7 / 10 : ℝ) := by
    rw [show (4 / (1 / 2 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hexp : 112 * Real.sqrt ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 2 : ℝ)) ≤ (240 : ℕ) := by
    rw [Nat.cast_one, Real.sqrt_one, mul_one]
    push_cast
    linarith
  calc ((2 : ℕ) : ℝ) ^ (112 * Real.sqrt ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 2 : ℝ))) / 1
      = (2 : ℝ) ^ (112 * Real.sqrt ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 2 : ℝ))) := by simp
    _ ≤ (2 : ℝ) ^ ((240 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (Fintype.card (Fin (2 ^ 240)) : ℝ) := by
        rw [Real.rpow_natCast, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end Cslib.Privacy
