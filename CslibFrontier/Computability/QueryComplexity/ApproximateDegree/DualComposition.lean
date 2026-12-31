/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual-Polynomial Block Composition and Optimal Approximate Degree Lower Bounds for `AND_m ∘ OR_n`

This module formalizes the dual-polynomial block-composition method of
[Bun and Thaler, Section 3.2][BunThaler2015] (proving the tight `Ω(√(m · n))` lower bound of
[Sherstov, Theorems 1.1 and 3.1][Sherstov2013AndOr] and
[Bun and Thaler, Theorem 2 (lower bound)][BunThaler2015]),
together with an explicit closed-form symmetrized barycentric dual polynomial for `OR_n` and
`AND_n` on the quadratic grid of [Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]
(extending [Špalek, Section 3][Spalek2008]), directly over the canonical interfaces
`Cslib.QueryComplexity.approxDegree`, `Cslib.Communication.IsDualPoly`,
`Cslib.Communication.IsApproxByDegree`, `Cslib.BitString.lowDegree`, `Cslib.BitString.tribes`,
and `Cslib.BitString.threshold`.

Note on proof method vs. [Sherstov2013AndOr]: Sherstov (Section 3, Theorem 3.1, p. 657) derives
`deg_{1/3}(AND_m ∘ OR_n) = Ω(√(m · n))` via a primal-dual linear operator `L` built from a
one-sided dual polynomial for `OR_n` (Theorem 2.3, p. 657), whereas Bun and Thaler (Section 3.2,
pp. 5–7; Remark 6, p. 7) construct a purely dual composed witness `Ψ ★ ψ`. This module follows
Bun and Thaler's purely dual block-composition construction, yielding both explicit constructive
dual witnesses and the tight `Ω(√(m · n))` lower bounds.

1. **Canonical bridge between `QueryComplexity.approxDegree` and `Communication.IsDualPoly`**
   ([Sherstov, Fact 2.1][Sherstov2013AndOr],
   [Bun and Thaler, Section 2.1, Theorem 1][BunThaler2015],
   [Špalek, Section 2.2, Theorem 1][Spalek2008]):
   - `approxDegree_le_iff_isApproxByDegree`: `approxDegree ε f ≤ d ↔ IsApproxByDegree d (2 * ε) f`.
   - `lt_approxDegree_of_isDualPoly` and `exists_isDualPoly_of_lt_approxDegree`: weak and strong LP
     duality directly connecting `Cslib.Communication.IsDualPoly` (`PatternMatrix.lean`) to
     `Cslib.QueryComplexity.approxDegree`.
2. **Dual block-composition operator (`dualComp Ψ ψ`, denoted `Ψ ★ ψ`)**
   ([Bun and Thaler, Section 3.2, eq. (12)–(17)][BunThaler2015]):
   Given an outer dual witness `Ψ` on `BitString m` and inner balanced `ℓ¹`-unit dual witnesses
   `ψ : Fin m → BitString n → ℝ`,
   `(dualComp Ψ ψ) x := 2 ^ m * Ψ (fun i => signBit (ψ i (block x i))) * ∏ i, |ψ i (block x i)|`,
   where `signBit r := decide (r < 0)` handles zero-weight points identically
   (`signVal (signBit r) * |r| = r` for all `r : ℝ`, and both sign classes have `ℓ¹` mass `1 / 2`).
   - Exact `ℓ¹` normalization (`sum_abs_dualComp`, [Bun and Thaler, eq. (14)][BunThaler2015]):
     `∑ x, |dualComp Ψ ψ x| = 1`.
   - Exact pure high degree (`fourierCoeff_dualComp_eq_zero`,
     [Bun and Thaler, eq. (15) and Appendix A.2][BunThaler2015]): if `Ψ` is orthogonal to degree
     `≤ D` and each `ψ i` is orthogonal to degree `≤ d`, then `dualComp Ψ ψ` is orthogonal to
     every character of size `< (D + 1) * (d + 1)`.
   - Sharp one-sided correlation preservation (`isDualPoly_dualComp_and`, `isDualPoly_dualComp_or`,
     [Bun and Thaler, Section 3.2, Lemma 4 and pp. 6–7][BunThaler2015]): whenever each inner dual
     witness `ψ i` has zero false-negative mass (`falseNegMass (ψ i) (g i) = 0`) and
     false-positive mass at most `η`, composing with any balanced outer dual witness `Ψ` of `AND_m`
     with correlation `γ_F` preserves correlation at least `γ_F - (2 - γ_F) * η`, independent of
     `m`.
3. **Explicit closed-form symmetrized dual polynomial for `OR_n` and `AND_n`**
   ([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
   [Špalek, Section 3][Spalek2008]):
   Using barycentric Lagrange weights on the exact quadratic grid `{0, 1} ∪ {M * k ^ 2 : 1 ≤ k ≤ d}`
   lifted uniformly across Hamming weight layers, `orDualPoly M d n` (and `andDualPoly M d n`)
   constructs an explicit `IsDualPoly d (1 - 4 / (M + 3))` witness for `threshold n 1` (and
   `threshold n n`) whenever `2 ≤ M` and `max 1 (M * d ^ 2) ≤ n`, with zero false-negative
   (respectively false-positive) mass. Composing `andDualPoly 17 D m` with `orDualPoly 37 d n`
   (and `orDualPoly 17 D s` with `andDualPoly 37 d w`) yields fully explicit dual witnesses for
   `AND_m ∘ OR_n` and `BitString.tribes w s` without Hahn–Banach
   ([Bun and Thaler, Remark 6][BunThaler2015]).
4. **Tight `Ω(√(m · n))` approximate-degree lower bounds on canonical `approxDegree`**
   ([Sherstov, Theorems 1.1 and 3.1][Sherstov2013AndOr],
   [Bun and Thaler, Section 3, Theorem 2][BunThaler2015]):
   - `mul_le_two_hundred_mul_approxDegree_andOfOr_sq`: for all `m n : ℕ`,
     `m * n ≤ 200 * approxDegree (1 / 3) (AND_m ∘ OR_n) ^ 2`.
   - `mul_le_two_hundred_mul_approxDegree_tribes_sq`: for all `w s : ℕ`,
     `s * w ≤ 200 * approxDegree (1 / 3) (BitString.tribes w s) ^ 2`.

## Main definitions

* `Cslib.QueryComplexity.signBit`: sign-bit extraction `decide (r < 0)` satisfying
  `signVal (signBit r) * |r| = r` for every `r : ℝ`.
* `Cslib.QueryComplexity.dualComp`: the dual block-composition operator `Ψ ★ ψ` on
  `BitString (m * n)`.
* `Cslib.QueryComplexity.falsePosMass`, `Cslib.QueryComplexity.falseNegMass`: conditional
  one-sided error masses of a dual witness with respect to a Boolean function.
* `Cslib.QueryComplexity.orDualPoly`, `Cslib.QueryComplexity.andDualPoly`: explicit closed-form
  barycentric dual polynomials for `OR_n` and `AND_n`.

## Main results

* `Cslib.QueryComplexity.approxDegree_le_iff_isApproxByDegree`,
  `Cslib.QueryComplexity.lt_approxDegree_of_isDualPoly`,
  `Cslib.QueryComplexity.exists_isDualPoly_of_lt_approxDegree`: canonical bridge between
  `approxDegree` and `Communication.IsDualPoly`.
* `Cslib.QueryComplexity.sum_abs_dualComp`,
  `Cslib.QueryComplexity.fourierCoeff_dualComp_eq_zero`,
  `Cslib.QueryComplexity.isDualPoly_dualComp_and`,
  `Cslib.QueryComplexity.isDualPoly_dualComp_or`: Bun–Thaler / Sherstov dual block composition.
* `Cslib.QueryComplexity.isDualPoly_orDualPoly`,
  `Cslib.QueryComplexity.isDualPoly_andDualPoly`,
  `Cslib.QueryComplexity.isDualPoly_dualComp_andOfOr_explicit`,
  `Cslib.QueryComplexity.isDualPoly_dualComp_tribes_explicit`: explicit closed-form dual witnesses.
* `Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_andOfOr_sq`,
  `Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_tribes_sq`: tight unconditional
  `Ω(√(m · n))` approximate-degree lower bounds for `AND_m ∘ OR_n` and canonical `BitString.tribes`.

## References

* [A. A. Sherstov, *Approximating the AND-OR Tree*][Sherstov2013AndOr]
* [M. Bun and J. Thaler, *Dual Lower Bounds for Approximate Degree and Markov–Bernstein
  Inequalities*][BunThaler2015]
* [R. Špalek, *A Dual Polynomial for OR*][Spalek2008]
* [N. Nisan and M. Szegedy, *On the degree of Boolean functions as real
  polynomials*][NisanSzegedy1994]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.QueryComplexity

open Finset BitString Communication Polynomial
open scoped BigOperators NNReal

/-! ### Section 1: Canonical Bridge Between `approxDegree` and `Communication.IsDualPoly` -/

/-- Exact equivalence between `{0, 1}`-valued `approxDegree ε f ≤ d` and `{±1}`-valued
`Communication.IsApproxByDegree d (2 * ε) f`. -/
theorem approxDegree_le_iff_isApproxByDegree {n d : ℕ} {ε : ℝ≥0} {f : BooleanFunction n} :
    approxDegree ε f ≤ d ↔ IsApproxByDegree d (2 * (ε : ℝ)) f := by
  constructor
  · intro hle
    obtain ⟨p, hp_mem, hp_err⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    refine ⟨fun x => 1 - 2 * p x, ?_, fun x => ?_⟩
    · convert Submodule.sub_mem _ (const_mem_lowDegree d (1 : ℝ))
        (Submodule.smul_mem _ (2 : ℝ) (lowDegree_mono hle hp_mem)) using 1
    · have hdiff : signVal (f x) - (1 - 2 * p x) = 2 * (p x - bitVal ℝ (f x)) := by
        cases f x <;> simp only [signVal, bitVal, Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hp_err x]
  · rintro ⟨q, hq_mem, hq_err⟩
    refine approxDegree_le_of_mem_lowDegree (p := fun x => (1 - q x) / 2) ?_ fun x => ?_
    · have h1 : (1 / 2 : ℝ) • (fun x => (1 : ℝ) - q x) ∈ lowDegree ℝ (Fin n) d :=
        Submodule.smul_mem _ (1 / 2 : ℝ) (one_sub_mem_lowDegree hq_mem)
      convert h1 using 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · have hdiff : (1 - q x) / 2 - bitVal ℝ (f x) = (signVal (f x) - q x) / 2 := by
        cases f x <;> simp only [signVal, bitVal, Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hq_err x]

/-- Weak LP duality helper: if `ψ` is orthogonal to all degree-`≤ d` characters, then
`∑ x, ψ x * p x = 0` for every `p ∈ lowDegree ℝ (Fin n) d`. -/
private theorem sum_mul_eq_zero_of_orth_lowDegree {n d : ℕ} {ψ p : BitString n → ℝ}
    (horth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0)
    (hp : p ∈ lowDegree ℝ (Fin n) d) :
    ∑ x : BitString n, ψ x * p x = 0 := by
  have hp_fc := mem_lowDegree_iff_fourierCoeff_eq_zero.mp hp
  have hzero : 𝔼 x : BitString n, ψ x * p x = 0 := by
    rw [expect_mul_eq_sum_fourierCoeff_mul ψ p]
    refine sum_eq_zero fun S _ => ?_
    by_cases hS : #S ≤ d
    · rw [horth S hS, zero_mul]
    · rw [hp_fc S (Nat.lt_of_not_ge hS), mul_zero]
  rw [Fintype.expect_eq_sum_div_card] at hzero
  exact (div_eq_zero_iff.mp hzero).resolve_right (by positivity)

/-- **Weak LP duality for `approxDegree`** ([Sherstov, Fact 2.1][Sherstov2013AndOr],
[Bun and Thaler, Section 2.1, Theorem 1][BunThaler2015],
[Špalek, Section 2.2, Theorem 1][Spalek2008]): any dual polynomial `IsDualPoly d γ f ψ` with
`2 * ε < γ` certifies `d < approxDegree ε f`. -/
theorem lt_approxDegree_of_isDualPoly {n d : ℕ} {ε : ℝ≥0} {γ : ℝ} {f : BooleanFunction n}
    {ψ : BitString n → ℝ} (hdual : IsDualPoly d γ f ψ) (hγ : 2 * (ε : ℝ) < γ) :
    d < approxDegree ε f := by
  by_contra hle
  push Not at hle
  obtain ⟨q, hq_mem, hq_err⟩ := approxDegree_le_iff_isApproxByDegree.mp hle
  have hq_zero := sum_mul_eq_zero_of_orth_lowDegree hdual.orth hq_mem
  have hbound : ∑ x : BitString n, ψ x * signVal (f x) ≤ 2 * (ε : ℝ) := by
    have hrew : ∑ x : BitString n, ψ x * signVal (f x) =
        ∑ x : BitString n, ψ x * (signVal (f x) - q x) := by
      simp_rw [mul_sub, sum_sub_distrib, hq_zero, sub_zero]
    rw [hrew]
    calc ∑ x : BitString n, ψ x * (signVal (f x) - q x)
        ≤ ∑ x : BitString n, |ψ x * (signVal (f x) - q x)| :=
          sum_le_sum fun x _ => le_abs_self _
      _ ≤ ∑ x : BitString n, |ψ x| * (2 * (ε : ℝ)) :=
          sum_le_sum fun x _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hq_err x) (abs_nonneg _)
      _ = (∑ x : BitString n, |ψ x|) * (2 * (ε : ℝ)) := (sum_mul _ _ _).symm
      _ = 2 * (ε : ℝ) := by rw [hdual.l1_eq_one, one_mul]
  linarith [hdual.corr_ge]

/-- **Strong LP duality for `approxDegree`** ([Sherstov, Fact 2.1][Sherstov2013AndOr],
[Bun and Thaler, Section 2.1, Theorem 1][BunThaler2015],
[Špalek, Section 2.2, Theorem 1][Spalek2008]): whenever `d < approxDegree ε f`, there exists a dual
polynomial `ψ` with `IsDualPoly d (2 * ε) f ψ` and strictly greater correlation `2 * ε < corr`. -/
theorem exists_isDualPoly_of_lt_approxDegree {n d : ℕ} {ε : ℝ≥0} {f : BooleanFunction n}
    (hlt : d < approxDegree ε f) :
    ∃ ψ : BitString n → ℝ,
      IsDualPoly d (2 * (ε : ℝ)) f ψ ∧ 2 * (ε : ℝ) < ∑ z, ψ z * signVal (f z) :=
  exists_isDualPoly_of_not_isApproxByDegree (by positivity)
    fun h => (not_le_of_gt hlt) (approxDegree_le_iff_isApproxByDegree.mpr h)

/-- Sign-bit extraction on `ℝ`: `false` for `r ≥ 0` (`signVal = +1`) and `true` for `r < 0`
(`signVal = -1`). Zero-weight points map to `false` while preserving `signVal (signBit r) * |r| = r`
identically for every `r : ℝ`. -/
@[expose] noncomputable def signBit (r : ℝ) : Bool :=
  decide (r < 0)

@[simp] theorem signBit_eq_true_iff {r : ℝ} : signBit r = true ↔ r < 0 :=
  decide_eq_true_iff

@[simp] theorem signBit_eq_false_iff {r : ℝ} : signBit r = false ↔ 0 ≤ r :=
  decide_eq_false_iff_not.trans not_lt

theorem signVal_signBit_mul_abs (r : ℝ) : signVal (signBit r) * |r| = r := by
  unfold signBit
  by_cases hr : r < 0
  · rw [decide_eq_true hr, signVal_true, abs_of_neg hr]
    ring
  · rw [decide_eq_false hr, signVal_false, abs_of_nonneg (not_lt.mp hr)]
    ring

private theorem sum_eq_zero_of_fourierCoeff_empty {n : ℕ} {ψ : BitString n → ℝ}
    (h0 : fourierCoeff ψ ∅ = 0) : ∑ z : BitString n, ψ z = 0 := by
  rw [fourierCoeff_empty, Fintype.expect_eq_sum_div_card] at h0
  exact (div_eq_zero_iff.mp h0).resolve_right (by positivity)

/-- Every balanced `ℓ¹`-unit function (`∑ ψ = 0`, `∑ |ψ| = 1`) splits its `ℓ¹` mass equally
(`1 / 2` and `1 / 2`) across the two sign-bit classes `{z | signBit (ψ z) = false}` and
`{z | signBit (ψ z) = true}`, even when `ψ` has zero-weight points. -/
private theorem sum_abs_filter_signBit_eq_half {n : ℕ} {ψ : BitString n → ℝ}
    (hl1 : ∑ z : BitString n, |ψ z| = 1) (hbal : ∑ z : BitString n, ψ z = 0) (b : Bool) :
    ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = b), |ψ z| = 1 / 2 := by
  have hnot : univ.filter (fun z : BitString n => ¬ signBit (ψ z) = false) =
      univ.filter (fun z : BitString n => signBit (ψ z) = true) := by
    ext z
    simp
  have h1 := sum_filter_add_sum_filter_not (univ : Finset (BitString n))
    (fun z => signBit (ψ z) = false) (fun z => |ψ z|)
  have h2 := sum_filter_add_sum_filter_not (univ : Finset (BitString n))
    (fun z => signBit (ψ z) = false) ψ
  rw [hnot, hl1] at h1
  rw [hnot, hbal] at h2
  have hp : ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = false), ψ z =
      ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = false), |ψ z| :=
    sum_congr rfl fun z hz =>
      (abs_of_nonneg (signBit_eq_false_iff.mp (mem_filter.mp hz).2)).symm
  have hn : ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = true), ψ z =
      -∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = true), |ψ z| := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun z hz => by
      rw [abs_of_neg (signBit_eq_true_iff.mp (mem_filter.mp hz).2), neg_neg]
  cases b <;> linarith

/-- Negating every input bit and the output bit of a dual witness preserves `IsDualPoly`. -/
theorem isDualPoly_neg_comp_not {n d : ℕ} {γ : ℝ} {f : BooleanFunction n} {ψ : BitString n → ℝ}
    (h : IsDualPoly d γ f ψ) :
    IsDualPoly d γ (fun x => !(f fun i => !x i)) (fun x => -ψ (fun i => !x i)) := by
  let e : BitString n ≃ BitString n :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    have hneg : (fun x : BitString n => -ψ (fun i => !x i)) =
        fun x => (-1 : ℝ) * ψ (fun i => !x i) := by funext x; ring
    rw [hneg, fourierCoeff_const_mul, fourierCoeff_comp_not, h.orth S hS, mul_zero, mul_zero]
  · simp_rw [abs_neg]
    exact (Fintype.sum_equiv e (fun x => |ψ (e x)|) (fun x => |ψ x|) fun _ => rfl).trans
      h.l1_eq_one
  · have hsum : ∑ z : BitString n, (-ψ (fun i => !z i)) * signVal (!(f fun i => !z i)) =
        ∑ z : BitString n, ψ z * signVal (f z) := by
      refine Fintype.sum_equiv e _ _ fun z => ?_
      simp only [e, Equiv.coe_fn_mk, signVal_not]
      ring
    rw [hsum]
    exact h.corr_ge

/-! ### Section 2: Dual Block-Composition Operator `Ψ ★ ψ` -/

/-- **Dual block-composition operator** `Ψ ★ ψ`
([Bun and Thaler, Section 3.2, eq. (12)][BunThaler2015]): composes an outer dual witness `Ψ` on
`BitString m` with `m` inner dual witnesses `ψ : Fin m → BitString n → ℝ` on `BitString (m * n)`
under the canonical `finProdFinEquiv` block layout. -/
@[expose] noncomputable def dualComp {m n : ℕ} (Ψ : BitString m → ℝ)
    (ψ : Fin m → BitString n → ℝ) (x : BitString (m * n)) : ℝ :=
  (2 : ℝ) ^ m * Ψ (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) *
    ∏ i : Fin m, |ψ i fun j => x (finProdFinEquiv (i, j))|

/-- Equivalence splitting `BitString (m * n)` into `m` blocks of `n` bits via `finProdFinEquiv`. -/
private def blockSplitEquiv (m n : ℕ) : BitString (m * n) ≃ (Fin m → BitString n) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun X k := X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := funext fun k => by
    change x (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = x k
    rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  right_inv X := funext fun i => funext fun j => by simp

/-- Block-separable fiber factorization over sign vectors `y i = signBit (ψ i (X i))`. -/
private theorem sum_blockSplit_signBit_fiber {m n : ℕ}
    (ψ : Fin m → BitString n → ℝ) (w : BitString m → ℝ)
    (f : Fin m → BitString n → ℝ) :
    ∑ X : Fin m → BitString n,
        w (fun i => signBit (ψ i (X i))) * ∏ i : Fin m, f i (X i) =
      ∑ y : BitString m, w y *
        ∏ i : Fin m, ∑ z : BitString n, if signBit (ψ i z) = y i then f i z else 0 := by
  classical
  have hpt (X : Fin m → BitString n) :
      w (fun i => signBit (ψ i (X i))) * ∏ i : Fin m, f i (X i) =
        ∑ y : BitString m, w y *
          ∏ i : Fin m, if signBit (ψ i (X i)) = y i then f i (X i) else 0 := by
    rw [Finset.sum_eq_single (fun i => signBit (ψ i (X i)))]
    · congr 1
      exact prod_congr rfl fun i _ => by simp
    · intro y _ hne
      obtain ⟨i, hi⟩ : ∃ i : Fin m, signBit (ψ i (X i)) ≠ y i := by
        by_contra hall
        push Not at hall
        exact hne (funext fun i => (hall i).symm)
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
    · intro hnot
      exact absurd (mem_univ _) hnot
  simp_rw [hpt]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, Fintype.prod_sum]

/-- Weighted fiber factorization of `|dualComp Ψ ψ|` over outer sign vectors `y` and blockwise
factors `f i`. -/
private theorem sum_abs_dualComp_mul_prod {m n : ℕ}
    (Ψ : BitString m → ℝ) (ψ : Fin m → BitString n → ℝ)
    (w : BitString m → ℝ) (f : Fin m → BitString n → ℝ) :
    ∑ x : BitString (m * n),
        |dualComp Ψ ψ x| * w (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) *
          ∏ i : Fin m, f i (fun j => x (finProdFinEquiv (i, j))) =
      ∑ y : BitString m, (|Ψ y| * w y) *
        ∏ i : Fin m, (2 * ∑ z : BitString n,
          if signBit (ψ i z) = y i then |ψ i z| * f i z else 0) := by
  classical
  have h1 :
      ∑ x : BitString (m * n),
          |dualComp Ψ ψ x| * w (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) *
            ∏ i : Fin m, f i (fun j => x (finProdFinEquiv (i, j))) =
        ∑ X : Fin m → BitString n,
          (|Ψ (fun i => signBit (ψ i (X i)))| * w (fun i => signBit (ψ i (X i)))) *
            ∏ i : Fin m, (2 * (|ψ i (X i)| * f i (X i))) := by
    refine Fintype.sum_equiv (blockSplitEquiv m n) _ _ fun x => ?_
    dsimp only [blockSplitEquiv, Equiv.coe_fn_mk]
    simp only [dualComp, abs_mul, abs_prod, abs_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    simp_rw [prod_mul_distrib]
    simp only [prod_const, card_univ, Fintype.card_fin]
    ring
  rw [h1, sum_blockSplit_signBit_fiber ψ (fun y => |Ψ y| * w y)
    (fun i z => 2 * (|ψ i z| * f i z))]
  refine sum_congr rfl fun y _ => congrArg _ (prod_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

/-- **Exact `ℓ¹` normalization of `dualComp`**
([Bun and Thaler, Section 3.2, eq. (14)][BunThaler2015]): if `Ψ` has `ℓ¹` norm `1` and each `ψ i`
is balanced (`∑ ψ i = 0`) with `ℓ¹` norm `1`, then `∑ x, |dualComp Ψ ψ x| = 1`. -/
theorem sum_abs_dualComp {m n : ℕ} {Ψ : BitString m → ℝ} {ψ : Fin m → BitString n → ℝ}
    (hΨ : ∑ y : BitString m, |Ψ y| = 1)
    (hψ_l1 : ∀ i, ∑ z : BitString n, |ψ i z| = 1)
    (hψ_bal : ∀ i, ∑ z : BitString n, ψ i z = 0) :
    ∑ x : BitString (m * n), |dualComp Ψ ψ x| = 1 := by
  have h := sum_abs_dualComp_mul_prod Ψ ψ (fun _ => 1) (fun _ _ => 1)
  simp only [mul_one, prod_const_one] at h
  have hfac (y : BitString m) (i : Fin m) :
      2 * ∑ z : BitString n, (if signBit (ψ i z) = y i then |ψ i z| else 0) = 1 := by
    rw [← sum_filter, sum_abs_filter_signBit_eq_half (hψ_l1 i) (hψ_bal i) (y i)]
    norm_num
  simpa [hfac, hΨ] using h

/-- **Exact pure high degree of `dualComp`**
([Bun and Thaler, Section 3.2, eq. (15) and Appendix A.2][BunThaler2015]): if `Ψ` is orthogonal to
all characters of degree `≤ D` and every `ψ i` is orthogonal to all characters of degree `≤ d`,
then `dualComp Ψ ψ` is orthogonal to every character `T : Finset (Fin (m * n))` of size
`< (D + 1) * (d + 1)`. -/
theorem fourierCoeff_dualComp_eq_zero {m n D d : ℕ}
    {Ψ : BitString m → ℝ} {ψ : Fin m → BitString n → ℝ}
    (hΨ : ∀ S : Finset (Fin m), #S ≤ D → fourierCoeff Ψ S = 0)
    (hψ : ∀ i (T : Finset (Fin n)), #T ≤ d → fourierCoeff (ψ i) T = 0)
    (T : Finset (Fin (m * n))) (hT : #T < (D + 1) * (d + 1)) :
    fourierCoeff (dualComp Ψ ψ) T = 0 := by
  classical
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
  suffices hsum : ∑ x : BitString (m * n), dualComp Ψ ψ x * chi ℝ T x = 0 by rw [hsum, zero_div]
  have hrew : ∑ x : BitString (m * n), dualComp Ψ ψ x * chi ℝ T x =
      (2 : ℝ) ^ m * ∑ X : Fin m → BitString n,
        Ψ (fun i => signBit (ψ i (X i))) *
          ∏ i : Fin m, (|ψ i (X i)| * chi ℝ (tribePart T i) (X i)) := by
    rw [mul_sum]
    refine Fintype.sum_equiv (blockSplitEquiv m n) _ _ fun x => ?_
    rw [chi_eq_prod_tribePart T x]
    simp only [dualComp, blockSplitEquiv, Equiv.coe_fn_mk, prod_mul_distrib]
    ring
  rw [hrew]
  simp_rw [← sum_fourierCoeff_mul_chi Ψ _, sum_mul]
  rw [sum_comm]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun S _ => ?_)
  by_cases hS : #S ≤ D
  · simp [hΨ S hS]
  · push Not at hS
    have hterm (X : Fin m → BitString n) :
        fourierCoeff Ψ S * chi ℝ S (fun i => signBit (ψ i (X i))) *
            ∏ i : Fin m, (|ψ i (X i)| * chi ℝ (tribePart T i) (X i)) =
          fourierCoeff Ψ S * ∏ i : Fin m,
            ((if i ∈ S then ψ i (X i) else |ψ i (X i)|) * chi ℝ (tribePart T i) (X i)) := by
      rw [mul_assoc, chi_eq_prod_signVal]
      congr 1
      rw [show ∏ i ∈ S, signVal (signBit (ψ i (X i))) =
            ∏ i : Fin m, if i ∈ S then signVal (signBit (ψ i (X i))) else 1 by
          rw [← prod_filter, filter_mem_eq_inter, univ_inter], ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, ← mul_assoc, signVal_signBit_mul_abs]
      · simp only [hi, ↓reduceIte, one_mul]
    simp_rw [hterm]
    rw [← mul_sum, ← Fintype.prod_sum (f := fun i z =>
      (if i ∈ S then ψ i z else |ψ i z|) * chi ℝ (tribePart T i) z)]
    obtain ⟨i₀, hi₀S, hi₀_le⟩ : ∃ i₀ ∈ S, #(tribePart T i₀) ≤ d := by
      by_contra hall
      push Not at hall
      have hge : (D + 1) * (d + 1) ≤ #T := by
        calc (D + 1) * (d + 1) ≤ #S * (d + 1) := Nat.mul_le_mul_right _ hS
          _ = ∑ _i ∈ S, (d + 1) := by simp
          _ ≤ ∑ i ∈ S, #(tribePart T i) := sum_le_sum fun i hi => hall i hi
          _ ≤ ∑ i : Fin m, #(tribePart T i) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = #T := (card_eq_sum_card_tribePart T).symm
      omega
    have hfac0 : ∑ z : BitString n,
        (if i₀ ∈ S then ψ i₀ z else |ψ i₀ z|) * chi ℝ (tribePart T i₀) z = 0 := by
      simp only [hi₀S, ↓reduceIte]
      have hfc := hψ i₀ (tribePart T i₀) hi₀_le
      rw [fourierCoeff, Fintype.expect_eq_sum_div_card] at hfc
      exact (div_eq_zero_iff.mp hfc).resolve_right (by positivity)
    rw [prod_eq_zero (mem_univ i₀) hfac0, mul_zero]

/-- Conditional false-positive error mass of `ψ` w.r.t. `g`: twice the `ℓ¹` mass of inputs where
`signBit (ψ z) = false` (`ψ z ≥ 0`) yet `g z = true`. -/
@[expose] noncomputable def falsePosMass {n : ℕ} (ψ : BitString n → ℝ)
    (g : BooleanFunction n) : ℝ :=
  2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = false ∧ g z = true), |ψ z|

/-- Conditional false-negative error mass of `ψ` w.r.t. `g`: twice the `ℓ¹` mass of inputs where
`signBit (ψ z) = true` (`ψ z < 0`) yet `g z = false`. -/
@[expose] noncomputable def falseNegMass {n : ℕ} (ψ : BitString n → ℝ)
    (g : BooleanFunction n) : ℝ :=
  2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = true ∧ g z = false), |ψ z|

theorem falsePosMass_nonneg {n : ℕ} (ψ : BitString n → ℝ) (g : BooleanFunction n) :
    0 ≤ falsePosMass ψ g :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)

theorem falseNegMass_nonneg {n : ℕ} (ψ : BitString n → ℝ) (g : BooleanFunction n) :
    0 ≤ falseNegMass ψ g :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)

/-- Exact identity relating correlation `∑ ψ z * signVal (g z)` to the one-sided error masses
`falsePosMass` and `falseNegMass`: `∑ ψ z * signVal (g z) = 1 - (falsePosMass + falseNegMass)`. -/
theorem sum_mul_signVal_eq_one_sub_errorMasses {n : ℕ} {ψ : BitString n → ℝ}
    (hl1 : ∑ z : BitString n, |ψ z| = 1) (g : BooleanFunction n) :
    ∑ z : BitString n, ψ z * signVal (g z) = 1 - (falsePosMass ψ g + falseNegMass ψ g) := by
  have hpt (z : BitString n) :
      ψ z * signVal (g z) = |ψ z| - 2 * (if signBit (ψ z) ≠ g z then |ψ z| else 0) := by
    conv_lhs => rw [← signVal_signBit_mul_abs (ψ z)]
    cases h1 : signBit (ψ z) <;> cases h2 : g z <;> simp [signVal] <;> ring
  simp_rw [hpt, sum_sub_distrib, hl1, ← mul_sum, ← sum_filter]
  have hpart :
      univ.filter (fun z : BitString n => signBit (ψ z) ≠ g z) =
        univ.filter (fun z : BitString n => signBit (ψ z) = false ∧ g z = true) ∪
        univ.filter (fun z : BitString n => signBit (ψ z) = true ∧ g z = false) := by
    ext z
    simp only [mem_filter, mem_union, mem_univ, true_and]
    cases signBit (ψ z) <;> cases g z <;> decide
  have hdisj :
      Disjoint
        (univ.filter (fun z : BitString n => signBit (ψ z) = false ∧ g z = true))
        (univ.filter (fun z : BitString n => signBit (ψ z) = true ∧ g z = false)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have h := (mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1
    exact Bool.false_ne_true h
  rw [hpart, sum_union hdisj, falsePosMass, falseNegMass]
  ring

/-- Helper: exact correlation of `dualComp Ψ ψ` with `F ∘ (signBit ∘ ψ)` equals `corr(Ψ, F)`. -/
private theorem sum_dualComp_mul_signVal_signBit {m n : ℕ}
    (Ψ : BitString m → ℝ) {ψ : Fin m → BitString n → ℝ}
    (hψ_l1 : ∀ i, ∑ z : BitString n, |ψ i z| = 1)
    (hψ_bal : ∀ i, ∑ z : BitString n, ψ i z = 0) (F : BooleanFunction m) :
    ∑ x : BitString (m * n),
        dualComp Ψ ψ x * signVal (F fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) =
      ∑ y : BitString m, Ψ y * signVal (F y) := by
  classical
  have h1 :
      ∑ x : BitString (m * n),
          dualComp Ψ ψ x *
            signVal (F fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) =
        ∑ X : Fin m → BitString n,
          (Ψ (fun i => signBit (ψ i (X i))) * signVal (F fun i => signBit (ψ i (X i)))) *
            ∏ i : Fin m, (2 * |ψ i (X i)|) :=
    Fintype.sum_equiv (blockSplitEquiv m n) _ _ fun x => by
      simp only [dualComp, blockSplitEquiv, Equiv.coe_fn_mk, prod_mul_distrib, prod_const,
        card_univ, Fintype.card_fin]
      ring
  rw [h1, sum_blockSplit_signBit_fiber ψ (fun y => Ψ y * signVal (F y)) (fun i z => 2 * |ψ i z|)]
  refine sum_congr rfl fun y _ => ?_
  have hfac (i : Fin m) :
      ∑ z : BitString n, (if signBit (ψ i z) = y i then 2 * |ψ i z| else 0) = 1 := by
    rw [← sum_filter, ← mul_sum, sum_abs_filter_signBit_eq_half (hψ_l1 i) (hψ_bal i) (y i)]
    norm_num
  simp [hfac]

/-- For ANY balanced function `ψ` on `BitString n`, its correlation with `OR_n = threshold n 1`
equals `2 * ψ (fun _ => false)` ([Bun and Thaler, Section 3.2, Lemma 4][BunThaler2015]). -/
private theorem sum_mul_signVal_threshold_one_right {n : ℕ} {ψ : BitString n → ℝ}
    (hbal : ∑ z : BitString n, ψ z = 0) :
    ∑ z : BitString n, ψ z * signVal (threshold n 1 z) = 2 * ψ (fun _ => false) := by
  have hpt (z : BitString n) :
      ψ z * signVal (threshold n 1 z) = (if z = fun _ => false then 2 * ψ z else 0) - ψ z := by
    have hiff : threshold n 1 z = false ↔ z = fun _ => false := by
      simp [threshold_one_right, funext_iff]
    by_cases hz : z = fun _ => false
    · rw [hiff.mpr hz, hz, signVal_false]
      simp
      ring
    · have hor : threshold n 1 z = true := Bool.eq_true_of_not_eq_false (mt hiff.mp hz)
      rw [hor, signVal_true, ite_eq_right_iff.mpr fun h => absurd h hz]
      ring
  simp only [hpt, sum_sub_distrib, hbal, sub_zero, sum_ite_eq', mem_univ, ↓reduceIte]

/-- For ANY balanced function `Ψ` on `BitString m`, its correlation with `AND_m = threshold m m`
equals `-2 * Ψ (fun _ => true)` ([Bun and Thaler, Section 3.2, Lemma 4][BunThaler2015]). -/
private theorem sum_mul_signVal_threshold_self {m : ℕ} {Ψ : BitString m → ℝ}
    (hbal : ∑ y : BitString m, Ψ y = 0) :
    ∑ y : BitString m, Ψ y * signVal (threshold m m y) = -2 * Ψ (fun _ => true) := by
  have hpt (y : BitString m) :
      Ψ y * signVal (threshold m m y) = Ψ y - (if y = fun _ => true then 2 * Ψ y else 0) := by
    have hiff : threshold m m y = true ↔ y = fun _ => true := by
      simp [threshold_self, funext_iff]
    by_cases hy : y = fun _ => true
    · rw [hiff.mpr hy, hy, signVal_true]
      simp
      ring
    · have hand : threshold m m y = false := Bool.eq_false_of_not_eq_true (mt hiff.mp hy)
      rw [hand, signVal_false, ite_eq_right_iff.mpr fun h => absurd h hy]
      ring
  simp only [hpt, sum_sub_distrib, hbal, zero_sub, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- **Automatic one-sidedness for `OR_n`**
([Sherstov, Theorem 2.3][Sherstov2013AndOr], [Bun and Thaler, Section 3.2, Lemma 4][BunThaler2015]):
every dual polynomial `IsDualPoly d γ (threshold n 1) ψ` with `0 ≤ γ` automatically has zero
false-negative mass (`falseNegMass = 0`) and false-positive mass at most `1 - γ`. -/
theorem falseNegMass_eq_zero_of_isDualPoly_threshold_one_right {n d : ℕ} {γ : ℝ}
    {ψ : BitString n → ℝ} (hψ : IsDualPoly d γ (threshold n 1) ψ) (hγ : 0 ≤ γ) :
    falseNegMass ψ (threshold n 1) = 0 ∧ falsePosMass ψ (threshold n 1) ≤ 1 - γ := by
  have hbal := sum_eq_zero_of_fourierCoeff_empty (hψ.orth ∅ (Nat.zero_le d))
  have hcorr := sum_mul_signVal_threshold_one_right hbal
  have h0_nn : 0 ≤ ψ (fun _ => false) := by linarith [hψ.corr_ge]
  have hfn : falseNegMass ψ (threshold n 1) = 0 := by
    rw [falseNegMass, mul_eq_zero]
    refine Or.inr (sum_eq_zero fun z hz => ?_)
    obtain ⟨hneg, hfalse⟩ := (mem_filter.mp hz).2
    have hzeq : z = fun _ => false := by simpa [threshold_one_right, funext_iff] using hfalse
    have hlt : ψ z < 0 := signBit_eq_true_iff.mp hneg
    rw [hzeq] at hlt
    linarith
  have hid := sum_mul_signVal_eq_one_sub_errorMasses hψ.l1_eq_one (threshold n 1)
  exact ⟨hfn, by linarith [hψ.corr_ge]⟩

/-- **Automatic one-sidedness for `AND_n`** ([Bun and Thaler, Section 3.2, Lemma 4][BunThaler2015]):
every dual polynomial `IsDualPoly d γ (threshold n n) ψ` with `0 ≤ γ` automatically has zero
false-positive mass (`falsePosMass = 0`) and false-negative mass at most `1 - γ`. -/
theorem falsePosMass_eq_zero_of_isDualPoly_threshold_self {n d : ℕ} {γ : ℝ}
    {ψ : BitString n → ℝ} (hψ : IsDualPoly d γ (threshold n n) ψ) (hγ : 0 ≤ γ) :
    falsePosMass ψ (threshold n n) = 0 ∧ falseNegMass ψ (threshold n n) ≤ 1 - γ := by
  have hbal := sum_eq_zero_of_fourierCoeff_empty (hψ.orth ∅ (Nat.zero_le d))
  have hcorr := sum_mul_signVal_threshold_self hbal
  have h1_np : ψ (fun _ => true) ≤ 0 := by linarith [hψ.corr_ge]
  have hfp : falsePosMass ψ (threshold n n) = 0 := by
    rw [falsePosMass, mul_eq_zero]
    refine Or.inr (sum_eq_zero fun z hz => ?_)
    obtain ⟨hnn, htrue⟩ := (mem_filter.mp hz).2
    have hzeq : z = fun _ => true := funext (by simpa [threshold_self] using htrue)
    have hge : 0 ≤ ψ z := signBit_eq_false_iff.mp hnn
    rw [hzeq] at hge ⊢
    rw [le_antisymm h1_np hge, abs_zero]
  have hid := sum_mul_signVal_eq_one_sub_errorMasses hψ.l1_eq_one (threshold n n)
  exact ⟨hfp, by linarith [hψ.corr_ge]⟩

/-- Shared one-sided conditional-error bound for `dualComp`: for any target bit `b : Bool`, the
`|dualComp Ψ ψ|` mass of inputs whose sign vector differs from `fun _ => b` yet whose inner
outputs all equal `b` is at most `(∑_{y ≠ const b} |Ψ y|) * η`, whenever each inner witness `ψ i`
has conditional flip mass `2 * ∑_{signBit (ψ i z) = !b ∧ g i z = b} |ψ i z| ≤ η`. -/
private theorem sum_abs_dualComp_filter_ne_const_and_all {m n : ℕ} (b : Bool) {η : ℝ}
    (Ψ : BitString m → ℝ) (g : Fin m → BooleanFunction n) (ψ : Fin m → BitString n → ℝ)
    (hψ_l1 : ∀ i, ∑ z : BitString n, |ψ i z| = 1)
    (hψ_bal : ∀ i, ∑ z : BitString n, ψ i z = 0)
    (hflip : ∀ i,
      2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ i z) = !b ∧ g i z = b),
        |ψ i z| ≤ η) :
    ∑ x : BitString (m * n),
        |dualComp Ψ ψ x| *
          (if (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) ∧
              ∀ i, g i (fun j => x (finProdFinEquiv (i, j))) = b then (1 : ℝ) else 0) ≤
      (∑ y ∈ univ.filter (fun y : BitString m => y ≠ fun _ => b), |Ψ y|) * η := by
  classical
  have hpt (x : BitString (m * n)) :
      |dualComp Ψ ψ x| *
          (if (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) ∧
              ∀ i, g i (fun j => x (finProdFinEquiv (i, j))) = b then (1 : ℝ) else 0) =
        |dualComp Ψ ψ x| *
          (if (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) then
            (1 : ℝ) else 0) *
          ∏ i : Fin m,
            (if g i (fun j => x (finProdFinEquiv (i, j))) = b then (1 : ℝ) else 0) := by
    rw [Finset.prod_boole, mul_assoc]
    congr 1
    simp only [mem_univ, forall_true_left]
    split_ifs <;> first | tauto | norm_num
  simp_rw [hpt]
  rw [sum_abs_dualComp_mul_prod Ψ ψ (fun y => if y ≠ fun _ => b then 1 else 0)
    (fun i z => if g i z = b then 1 else 0), sum_mul, sum_filter]
  refine sum_le_sum fun y _ => ?_
  split_ifs with hy
  · rw [mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    let c (i : Fin m) : ℝ :=
      2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ i z) = y i ∧ g i z = b), |ψ i z|
    have hc_eq (i : Fin m) :
        2 * ∑ z : BitString n,
            (if signBit (ψ i z) = y i then |ψ i z| * (if g i z = b then 1 else 0) else 0) =
          c i := by
      dsimp only [c]
      rw [sum_filter]
      exact congrArg (2 * ·) (sum_congr rfl fun z _ => by split_ifs <;> simp_all)
    simp_rw [hc_eq]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, y i₀ = !b := by
      by_contra hall
      push Not at hall
      exact hy (funext fun i => by cases hb : b <;> cases hyi : y i <;> simp_all)
    have hnn (i : Fin m) : 0 ≤ c i :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
    have hle1 (i : Fin m) : c i ≤ 1 := by
      have hsub := sum_le_sum_of_subset_of_nonneg
        (s := univ.filter (fun z : BitString n => signBit (ψ i z) = y i ∧ g i z = b))
        (t := univ.filter (fun z : BitString n => signBit (ψ i z) = y i))
        (f := fun z => |ψ i z|)
        (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩) fun _ _ _ => abs_nonneg _
      rw [sum_abs_filter_signBit_eq_half (hψ_l1 i) (hψ_bal i) (y i)] at hsub
      linarith
    rw [← Finset.mul_prod_erase univ c (mem_univ i₀)]
    have hrest : ∏ i ∈ univ.erase i₀, c i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => hnn i) (fun i _ => hle1 i)
    exact (mul_le_mul_of_nonneg_left hrest (hnn i₀)).trans (by linarith [hi₀ ▸ hflip i₀])
  · simp

/-- Shared one-sided dual-composition engine underlying both `isDualPoly_dualComp_and` (`b = true`)
and `isDualPoly_dualComp_or` (`b = false`). -/
private theorem isDualPoly_dualComp_oneSided {m n D d : ℕ} (b : Bool) {γ_F η : ℝ}
    {F : BooleanFunction m} {Ψ : BitString m → ℝ}
    {g : Fin m → BooleanFunction n} {ψ : Fin m → BitString n → ℝ} {γ_g : Fin m → ℝ}
    (hΨ : IsDualPoly D γ_F F Ψ)
    (hψ : ∀ i, IsDualPoly d (γ_g i) (g i) (ψ i))
    (hflip : ∀ i,
      2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ i z) = !b ∧ g i z = b),
        |ψ i z| ≤ η)
    (hconst : γ_F / 2 ≤ |Ψ (fun _ => b)|)
    (hno_other : ∀ x : BitString (m * n),
      ¬ ((fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) ∧
          ∀ i, g i (fun j => x (finProdFinEquiv (i, j))) = b) →
      dualComp Ψ ψ x *
        (signVal (F fun i => g i fun j => x (finProdFinEquiv (i, j))) -
         signVal (F fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j))))) = 0) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (γ_F - (2 - γ_F) * η)
      (fun x : BitString (m * n) => F fun i => g i fun j => x (finProdFinEquiv (i, j)))
      (dualComp Ψ ψ) := by
  classical
  have hΨ_bal := sum_eq_zero_of_fourierCoeff_empty (hΨ.orth ∅ (Nat.zero_le D))
  have hψ_bal (i : Fin m) := sum_eq_zero_of_fourierCoeff_empty ((hψ i).orth ∅ (Nat.zero_le d))
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    subst hm0
    have h1 := hΨ.l1_eq_one
    simp only [Fintype.sum_unique] at h1 hΨ_bal
    norm_num [hΨ_bal] at h1
  have hη_nn : 0 ≤ η :=
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)).trans (hflip ⟨0, hm⟩)
  refine ⟨fun S hS => fourierCoeff_dualComp_eq_zero hΨ.orth (fun i => (hψ i).orth) S
      (by
        have hpos : 1 ≤ (D + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos d)
        omega),
    sum_abs_dualComp hΨ.l1_eq_one (fun i => (hψ i).l1_eq_one) hψ_bal, ?_⟩
  let Fg (x : BitString (m * n)) : Bool := F fun i => g i fun j => x (finProdFinEquiv (i, j))
  let Fy (x : BitString (m * n)) : Bool :=
    F fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))
  have hbase := sum_dualComp_mul_signVal_signBit Ψ (fun i => (hψ i).l1_eq_one) hψ_bal F
  have hdiff :
      ∑ x : BitString (m * n), dualComp Ψ ψ x * signVal (Fg x) -
          ∑ x : BitString (m * n), dualComp Ψ ψ x * signVal (Fy x) =
        ∑ x : BitString (m * n), dualComp Ψ ψ x * (signVal (Fg x) - signVal (Fy x)) := by
    simp only [← sum_sub_distrib, ← mul_sub]
  have hmass_rest :
      ∑ y ∈ univ.filter (fun y : BitString m => y ≠ fun _ => b), |Ψ y| ≤ 1 - γ_F / 2 := by
    have hpart := Finset.add_sum_erase (univ : Finset (BitString m)) (fun y => |Ψ y|)
      (mem_univ (fun _ => b))
    rw [Finset.filter_ne']
    linarith [hΨ.l1_eq_one]
  have hsum_err :=
    (sum_abs_dualComp_filter_ne_const_and_all b Ψ g ψ
      (fun i => (hψ i).l1_eq_one) hψ_bal hflip).trans
      (mul_le_mul_of_nonneg_right hmass_rest hη_nn)
  have herr_le :
      |∑ x : BitString (m * n), dualComp Ψ ψ x * (signVal (Fg x) - signVal (Fy x))| ≤
        (2 - γ_F) * η := by
    have hpt :
        ∑ x : BitString (m * n), |dualComp Ψ ψ x * (signVal (Fg x) - signVal (Fy x))| ≤
          2 * ∑ x : BitString (m * n), |dualComp Ψ ψ x| *
            (if (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) ∧
                ∀ i, g i (fun j => x (finProdFinEquiv (i, j))) = b then (1 : ℝ) else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      split_ifs with hcond
      · rw [abs_mul, mul_one]
        have h2 : |signVal (Fg x) - signVal (Fy x)| ≤ 2 := by
          cases Fg x <;> cases Fy x <;> norm_num [signVal]
        linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (dualComp Ψ ψ x))]
      · rw [hno_other x hcond, abs_zero, mul_zero, mul_zero]
    linarith [abs_sum_le_sum_abs (fun x => dualComp Ψ ψ x * (signVal (Fg x) - signVal (Fy x))) univ,
      hpt, hsum_err]
  linarith [hΨ.corr_ge, hbase, hdiff, (abs_le.mp herr_le).1]

private lemma eq_not_of_sum_abs_filter_eq_zero {n : ℕ} {ψ : BitString n → ℝ}
    {g : BooleanFunction n} {s t : Bool}
    (h0 : ∑ w ∈ univ.filter (fun w : BitString n => signBit (ψ w) = s ∧ g w = t), |ψ w| = 0)
    {z : BitString n} (hs : signBit (ψ z) = s) (hne : ψ z ≠ 0) : g z = !t := by
  by_contra hg
  have hgt : g z = t := by cases h : g z <;> cases t <;> simp_all
  have hle : |ψ z| ≤
      ∑ w ∈ univ.filter (fun w : BitString n => signBit (ψ w) = s ∧ g w = t), |ψ w| :=
    single_le_sum (f := fun w : BitString n => |ψ w|) (fun _ _ => abs_nonneg _)
      (mem_filter.mpr ⟨mem_univ z, hs, hgt⟩)
  linarith [abs_pos.mpr hne]

/-- **Bun–Thaler one-sided block composition for `AND_m ∘ g`**
([Bun and Thaler, Section 3.2, pp. 5–7][BunThaler2015]):
composing any dual witness `Ψ` for `AND_m = threshold m m` with inner dual witnesses `ψ i` having
zero false-negative mass (`falseNegMass (ψ i) (g i) = 0`) and false-positive mass at most `η`
preserves correlation at least `γ_F - (2 - γ_F) * η` (independent of `m`) and pure high degree
`> (D + 1) * (d + 1) - 1`. -/
theorem isDualPoly_dualComp_and {m n D d : ℕ} {γ_F η : ℝ}
    {Ψ : BitString m → ℝ} {g : Fin m → BooleanFunction n} {ψ : Fin m → BitString n → ℝ}
    {γ_g : Fin m → ℝ}
    (hΨ : IsDualPoly D γ_F (threshold m m) Ψ)
    (hψ : ∀ i, IsDualPoly d (γ_g i) (g i) (ψ i))
    (hfn : ∀ i, falseNegMass (ψ i) (g i) = 0)
    (hfp : ∀ i, falsePosMass (ψ i) (g i) ≤ η) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (γ_F - (2 - γ_F) * η)
      (fun x : BitString (m * n) =>
        threshold m m fun i => g i fun j => x (finProdFinEquiv (i, j)))
      (dualComp Ψ ψ) := by
  have hcorr := sum_mul_signVal_threshold_self
    (sum_eq_zero_of_fourierCoeff_empty (hΨ.orth ∅ (Nat.zero_le D)))
  have hconst : γ_F / 2 ≤ |Ψ (fun _ => true)| :=
    (by linarith [hΨ.corr_ge] : γ_F / 2 ≤ -Ψ (fun _ => true)).trans (neg_le_abs _)
  have hno_fn (i : Fin m) (z : BitString n) (hs : signBit (ψ i z) = true) : g i z = true :=
    eq_not_of_sum_abs_filter_eq_zero (s := true) (t := false) (by simpa [falseNegMass] using hfn i)
      hs (signBit_eq_true_iff.mp hs).ne
  refine isDualPoly_dualComp_oneSided true hΨ hψ (fun i => by simpa [falsePosMass] using hfp i)
    hconst fun x hcond => ?_
  have heq :
      threshold m m (fun i => g i fun j => x (finProdFinEquiv (i, j))) =
        threshold m m (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) := by
    simp only [threshold_self, decide_eq_decide]
    by_cases hy : (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) = fun _ => true
    · exact ⟨fun _ i => congrFun hy i, fun _ i => hno_fn i _ (congrFun hy i)⟩
    · exact ⟨fun hg => absurd ⟨hy, hg⟩ hcond, fun h => absurd (funext h) hy⟩
  simp [heq]

/-- **Bun–Thaler one-sided block composition for `OR_m ∘ g`** (De Morgan dual of
`isDualPoly_dualComp_and`): composing any dual witness `Ψ` for `OR_m = threshold m 1` with inner
dual witnesses `ψ i` having zero false-positive mass (`falsePosMass (ψ i) (g i) = 0`) and
false-negative mass at most `η` preserves correlation at least `γ_F - (2 - γ_F) * η`. -/
theorem isDualPoly_dualComp_or {m n D d : ℕ} {γ_F η : ℝ}
    {Ψ : BitString m → ℝ} {g : Fin m → BooleanFunction n} {ψ : Fin m → BitString n → ℝ}
    {γ_g : Fin m → ℝ}
    (hΨ : IsDualPoly D γ_F (threshold m 1) Ψ)
    (hψ : ∀ i, IsDualPoly d (γ_g i) (g i) (ψ i))
    (hfp : ∀ i, falsePosMass (ψ i) (g i) = 0)
    (hfn : ∀ i, falseNegMass (ψ i) (g i) ≤ η) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (γ_F - (2 - γ_F) * η)
      (fun x : BitString (m * n) =>
        threshold m 1 fun i => g i fun j => x (finProdFinEquiv (i, j)))
      (dualComp Ψ ψ) := by
  have hcorr := sum_mul_signVal_threshold_one_right
    (sum_eq_zero_of_fourierCoeff_empty (hΨ.orth ∅ (Nat.zero_le D)))
  have hconst : γ_F / 2 ≤ |Ψ (fun _ => false)| :=
    (by linarith [hΨ.corr_ge] : γ_F / 2 ≤ Ψ (fun _ => false)).trans (le_abs_self _)
  have hno_fp (i : Fin m) (z : BitString n) (hpos : 0 < ψ i z) : g i z = false :=
    eq_not_of_sum_abs_filter_eq_zero (s := false) (t := true) (by simpa [falsePosMass] using hfp i)
      (signBit_eq_false_iff.mpr hpos.le) hpos.ne'
  refine isDualPoly_dualComp_oneSided false hΨ hψ (fun i => by simpa [falseNegMass] using hfn i)
    hconst fun x hcond => ?_
  by_cases hzero : ∃ i, ψ i (fun j => x (finProdFinEquiv (i, j))) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hd0 : dualComp Ψ ψ x = 0 := by
      unfold dualComp
      rw [prod_eq_zero (mem_univ i₀) (by simp [hi₀]), mul_zero]
    simp [hd0]
  · push Not at hzero
    have heq :
        threshold m 1 (fun i => g i fun j => x (finProdFinEquiv (i, j))) =
          threshold m 1 (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) := by
      simp only [threshold_one_right, decide_eq_decide]
      by_cases hy : (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) = fun _ => false
      · constructor
        · rintro ⟨i, hi⟩
          have hge : 0 ≤ ψ i (fun j => x (finProdFinEquiv (i, j))) :=
            signBit_eq_false_iff.mp (congrFun hy i)
          have hgf := hno_fp i _ (lt_of_le_of_ne hge (Ne.symm (hzero i)))
          rw [hgf] at hi
          exact absurd hi Bool.false_ne_true
        · rintro ⟨i, hi⟩
          rw [congrFun hy i] at hi
          exact absurd hi Bool.false_ne_true
      · have hex_y : ∃ i, signBit (ψ i fun j => x (finProdFinEquiv (i, j))) = true := by
          by_contra hall
          push Not at hall
          exact hy (funext fun i => Bool.eq_false_of_not_eq_true (hall i))
        have hex_g : ∃ i, g i (fun j => x (finProdFinEquiv (i, j))) = true := by
          by_contra hall
          push Not at hall
          exact hcond ⟨hy, fun i => Bool.eq_false_of_not_eq_true (hall i)⟩
        exact ⟨fun _ => hex_y, fun _ => hex_g⟩
    simp [heq]

/-! ### Section 3: Explicit Closed-Form Bun–Thaler Dual Polynomial for `OR_n` and `AND_n` -/

/-- Exact quadratic grid `{0, 1} ∪ {M * k ^ 2 : 1 ≤ k ≤ d}` supporting the explicit symmetrized
dual polynomial for `OR_n` ([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
[Špalek, Section 3, Definition 3][Spalek2008]). -/
private def orDualNode (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => M * (k + 1) ^ 2

private theorem orDualNode_strictMono {M : ℕ} (hM : 2 ≤ M) : StrictMono (orDualNode M) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  match i with
  | 0 => simp [orDualNode]
  | 1 => simp only [orDualNode]; nlinarith
  | k + 2 =>
    simp only [orDualNode]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) (by omega)

/-- Unnormalized signed barycentric Lagrange weight on the `d + 2` nodes `orDualNode M 0, …,
orDualNode M (d + 1)`, oriented so that weight `0` is strictly positive and weight `i` has sign
`(-1) ^ i`. -/
private noncomputable def orDualRawWeight (M d : ℕ) (i : Fin (d + 2)) : ℝ :=
  ((-1 : ℝ) ^ (d + 1)) /
    ∏ j ∈ univ.erase i, ((orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ))

/-- `ℓ¹`-normalized univariate barycentric weight on the `d + 2` nodes `orDualNode M`. -/
private noncomputable def orDualWeight (M d : ℕ) (i : Fin (d + 2)) : ℝ :=
  orDualRawWeight M d i / ∑ l : Fin (d + 2), |orDualRawWeight M d l|

/-- **Explicit closed-form symmetrized dual polynomial for `OR_n = threshold n 1`**
([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
[Špalek, Section 3][Spalek2008]): places barycentric Lagrange weight uniformly across the Hamming
layers `{z : BitString n | weight z = s_i}` on the quadratic grid
`{0, 1} ∪ {M * k ^ 2 : 1 ≤ k ≤ d}`. -/
noncomputable def orDualPoly (M d n : ℕ) (z : BitString n) : ℝ :=
  ∑ i : Fin (d + 2),
    if weight z = orDualNode M i.val then
      orDualWeight M d i / (n.choose (orDualNode M i.val) : ℝ)
    else 0

/-- **Explicit closed-form symmetrized dual polynomial for `AND_n = threshold n n`** obtained by
negating `orDualPoly` and flipping all input bits. -/
noncomputable def andDualPoly (M d n : ℕ) (z : BitString n) : ℝ :=
  -orDualPoly M d n (fun i => !z i)

/-- Unfolding equation for `andDualPoly`. -/
theorem andDualPoly_apply (M d n : ℕ) (z : BitString n) :
    andDualPoly M d n z = -orDualPoly M d n (fun i => !z i) := by
  rw [andDualPoly]

private theorem orDualNode_le_of_bound {M d n : ℕ} (hn : max 1 (M * d ^ 2) ≤ n)
    (i : Fin (d + 2)) : orDualNode M i.val ≤ n := by
  have h1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have h2 : M * d ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => simp [orDualNode]
  | 1 => simpa [orDualNode] using h1
  | k + 2 =>
    simp only [orDualNode]
    have hsq : (k + 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

private theorem orDualNode_of_ge_two {M j : ℕ} (hj : 2 ≤ j) :
    orDualNode M j = M * (j - 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [orDualNode]

private theorem fin_filter_ge_two_eq_erase_zero_one (d : ℕ) :
    univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val) = (univ.erase (0 : Fin (d + 2))).erase 1 := by
  ext j
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  have h0val : (0 : Fin (d + 2)).val = 0 := rfl
  have h1val : (1 : Fin (d + 2)).val = 1 := by simp
  constructor
  · intro hj
    exact ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
  · rintro ⟨h1, h0⟩
    have hv0 : j.val ≠ 0 := by rw [← h0val]; exact Fin.val_ne_of_ne h0
    have hv1 : j.val ≠ 1 := by rw [← h1val]; exact Fin.val_ne_of_ne h1
    omega

private theorem injOn_val_sub_one_ge_two (d : ℕ) :
    Set.InjOn (fun j : Fin (d + 2) => j.val - 1)
      ↑(univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val)) := fun a ha b hb h => by
  have ha2 : 2 ≤ a.val := (mem_filter.mp ha).2
  have hb2 : 2 ≤ b.val := (mem_filter.mp hb).2
  dsimp only at h
  exact Fin.ext (by omega)

private theorem image_val_sub_one_ge_two (d : ℕ) :
    (univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val)).image (fun j => j.val - 1) =
      Finset.Ico 1 (d + 1) := by
  ext r
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hr1, hrd⟩
    exact ⟨⟨r + 1, by omega⟩, show 2 ≤ r + 1 by omega, Nat.add_sub_cancel r 1⟩

private theorem sum_fin_add_two {d : ℕ} (f : Fin (d + 2) → ℝ) :
    ∑ i : Fin (d + 2), f i =
      f 0 + f 1 + ∑ i ∈ univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val), f i := by
  have h1 : (1 : Fin (d + 2)) ∈ univ.erase (0 : Fin (d + 2)) :=
    mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (d + 2))), ← Finset.add_sum_erase _ _ h1,
    ← fin_filter_ge_two_eq_erase_zero_one, add_assoc]

/-- Exact closed form for node-`0` raw barycentric weight on Bun–Thaler's
`{0, 1} ∪ {M * k ^ 2}` grid: `orDualRawWeight M d 0 = 1 / (M ^ d * (d!) ^ 2)`. -/
private theorem orDualRawWeight_zero_eq (M d : ℕ) :
    orDualRawWeight M d 0 = 1 / ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2) := by
  have h1 : (1 : Fin (d + 2)) ∈ univ.erase (0 : Fin (d + 2)) :=
    mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), mem_univ _⟩
  have hden : ∏ j ∈ univ.erase (0 : Fin (d + 2)),
      ((orDualNode M (0 : Fin (d + 2)).val : ℝ) - (orDualNode M j.val : ℝ)) =
      (-1 : ℝ) ^ (d + 1) * ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2) := by
    simp_rw [Fin.val_zero, show orDualNode M 0 = 0 from rfl, Nat.cast_zero, zero_sub]
    rw [Finset.prod_neg, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      show d + 2 - 1 = d + 1 by omega, ← Finset.mul_prod_erase _ _ h1,
      show (orDualNode M (1 : Fin (d + 2)).val : ℝ) = 1 by simp [orDualNode],
      one_mul, ← fin_filter_ge_two_eq_erase_zero_one]
    have hcongr : ∏ j ∈ univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val), (orDualNode M j.val : ℝ) =
        ∏ j ∈ univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val),
          ((M : ℝ) * ((j.val - 1 : ℕ) : ℝ) ^ 2) :=
      prod_congr rfl fun j hj => by
        rw [orDualNode_of_ge_two (mem_filter.mp hj).2]
        push_cast
        rfl
    rw [hcongr, ← Finset.prod_image (f := fun r : ℕ => (M : ℝ) * (r : ℝ) ^ 2)
        (injOn_val_sub_one_ge_two d), image_val_sub_one_ge_two, prod_mul_distrib, prod_const,
      Nat.card_Ico, Nat.add_sub_cancel, prod_pow, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  rw [orDualRawWeight, hden, div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num))]

private theorem sum_abs_orDualRawWeight_pos {M d : ℕ} (hM : 2 ≤ M) :
    0 < ∑ l : Fin (d + 2), |orDualRawWeight M d l| := by
  have h0 : 0 < orDualRawWeight M d 0 := by
    rw [orDualRawWeight_zero_eq]
    have hMpos : (0 : ℝ) < M := by cast_linarith [hM]
    positivity
  exact lt_of_lt_of_le (abs_pos.mpr h0.ne')
    (single_le_sum (f := fun l : Fin (d + 2) => |orDualRawWeight M d l|)
      (fun _ _ => abs_nonneg _) (mem_univ (0 : Fin (d + 2))))

/-- Univariate orthogonality of the raw barycentric weights `orDualRawWeight` to all polynomials of
degree at most `d`, via Mathlib's `Lagrange.coeff_eq_sum`. -/
private theorem orDualRawWeight_orth_poly {M d : ℕ} (hM : 2 ≤ M) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    ∑ i : Fin (d + 2), orDualRawWeight M d i * q.eval (orDualNode M i.val : ℝ) = 0 := by
  have hinj : Function.Injective (fun i : Fin (d + 2) => (orDualNode M i.val : ℝ)) :=
    fun a b h => Fin.ext ((orDualNode_strictMono hM).injective (Nat.cast_injective h))
  have hdeg : q.degree < ((univ : Finset (Fin (d + 2))).card : WithBot ℕ) := by
    simp only [card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (by omega : q.natDegree < d + 2))
  have hcoeff := Lagrange.coeff_eq_sum (s := (univ : Finset (Fin (d + 2))))
    (v := fun i : Fin (d + 2) => (orDualNode M i.val : ℝ)) hinj.injOn hdeg
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp; omega)] at hcoeff
  have hrew :
      ∑ i : Fin (d + 2), orDualRawWeight M d i * q.eval (orDualNode M i.val : ℝ) =
        (-1 : ℝ) ^ (d + 1) *
          ∑ i : Fin (d + 2), q.eval (orDualNode M i.val : ℝ) /
            ∏ j ∈ univ.erase i, ((orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [orDualRawWeight]; ring
  rw [hrew, ← hcoeff, mul_zero]

private theorem card_weight_layer_eq_choose (n k : ℕ) :
    (#(univ.filter fun z : BitString n => weight z = k) : ℝ) = (n.choose k : ℝ) := by
  exact_mod_cast (card_filter_weight_eq (ι := Fin n) k).trans (by simp [Fintype.card_fin])

/-- Inner product of `orDualPoly` with any function lifts to the weighted sum of its Hamming layer
averages at `orDualNode M i`. -/
private theorem sum_orDualPoly_mul_eq_layerAverage {M d n : ℕ} (f : BitString n → ℝ) :
    ∑ z : BitString n, orDualPoly M d n z * f z =
      ∑ i : Fin (d + 2), orDualWeight M d i * layerAverage f (orDualNode M i.val) := by
  simp only [orDualPoly, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [layerAverage, expect_eq_sum_div_card, card_weight_layer_eq_choose]
  have hlhs :
      ∑ z : BitString n,
          (if weight z = orDualNode M i.val then
            orDualWeight M d i / (n.choose (orDualNode M i.val) : ℝ) else 0) * f z =
        ∑ z ∈ univ.filter (fun z : BitString n => weight z = orDualNode M i.val),
          (orDualWeight M d i / (n.choose (orDualNode M i.val) : ℝ)) * f z := by
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by split_ifs <;> simp
  rw [hlhs, ← mul_sum]
  ring

/-- `orDualPoly M d n` has exact `ℓ¹` norm `1` whenever `2 ≤ M` and `max 1 (M * d ^ 2) ≤ n`. -/
private theorem sum_abs_orDualPoly_eq_one {M d n : ℕ} (hM : 2 ≤ M)
    (hn : max 1 (M * d ^ 2) ≤ n) : ∑ z : BitString n, |orDualPoly M d n z| = 1 := by
  have hch (i : Fin (d + 2)) : (0 : ℝ) < (n.choose (orDualNode M i.val) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (orDualNode_le_of_bound hn i))
  have hpt (z : BitString n) :
      |orDualPoly M d n z| = ∑ i : Fin (d + 2),
        if weight z = orDualNode M i.val then
          |orDualWeight M d i| / (n.choose (orDualNode M i.val) : ℝ) else 0 := by
    unfold orDualPoly
    by_cases hex : ∃ i : Fin (d + 2), weight z = orDualNode M i.val
    · obtain ⟨i₀, hi₀⟩ := hex
      have huniq {i} (hne : i ≠ i₀) : weight z ≠ orDualNode M i.val :=
        fun h => hne (Fin.ext ((orDualNode_strictMono hM).injective (hi₀.symm.trans h).symm))
      rw [sum_eq_single i₀ (fun _ _ h => by simp only [huniq h, ↓reduceIte]) (by simp),
        sum_eq_single i₀ (fun _ _ h => by simp only [huniq h, ↓reduceIte]) (by simp)]
      simp only [hi₀, ↓reduceIte, abs_div, abs_of_pos (hch i₀)]
    · push Not at hex
      simp [hex]
  simp_rw [hpt]
  rw [sum_comm]
  have hinner (i : Fin (d + 2)) :
      ∑ z : BitString n, (if weight z = orDualNode M i.val then
          |orDualWeight M d i| / (n.choose (orDualNode M i.val) : ℝ) else 0) =
        |orDualWeight M d i| := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_weight_layer_eq_choose]
    exact mul_div_cancel₀ _ (hch i).ne'
  simp_rw [hinner]
  have hl1 := sum_abs_orDualRawWeight_pos (d := d) hM
  simp only [orDualWeight, abs_div, abs_of_pos hl1, ← sum_div]
  exact div_self hl1.ne'

/-- Exact denominator formula at node `i` with `2 ≤ i.val` (`k = i.val - 1 ∈ [1, d]`):
`2 * ∏_{j ≠ i} |s_i - s_j| = (M * k ^ 2 - 1) * M ^ d * ((d - k)! * (d + k)!)`. -/
private theorem two_mul_orDualNode_denom_pos_idx_eq {M d : ℕ} (hM : 2 ≤ M) (i : Fin (d + 2))
    (hi : 2 ≤ i.val) :
    let k : ℕ := i.val - 1
    2 * ∏ j ∈ univ.erase i, |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)| =
      ((M : ℝ) * (k : ℝ) ^ 2 - 1) * (M : ℝ) ^ d *
        (((d - k).factorial : ℝ) * ((d + k).factorial : ℝ)) := by
  intro k
  have hk1 : 1 ≤ k := by omega
  have hkd : k ≤ d := by omega
  have h0val : (0 : Fin (d + 2)).val = 0 := rfl
  have h1val : (1 : Fin (d + 2)).val = 1 := by simp
  let S := univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val)
  rw [← Finset.mul_prod_erase _ _
      (mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega : (0 : Fin (d + 2)).val ≠ i.val), mem_univ _⟩),
    ← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp),
      mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega : (1 : Fin (d + 2)).val ≠ i.val), mem_univ _⟩⟩),
    show |(orDualNode M i.val : ℝ) - (orDualNode M (0 : Fin (d + 2)).val : ℝ)| =
      (M : ℝ) * (k : ℝ) ^ 2 by
      rw [h0val, orDualNode, orDualNode_of_ge_two hi, Nat.cast_zero, sub_zero, Nat.cast_mul,
        Nat.cast_pow, abs_of_nonneg (by positivity)],
    show |(orDualNode M i.val : ℝ) - (orDualNode M (1 : Fin (d + 2)).val : ℝ)| =
      (M : ℝ) * (k : ℝ) ^ 2 - 1 by
      have : (1 : ℝ) ≤ (M : ℝ) * (k : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ M * k ^ 2)
      rw [h1val, orDualNode, orDualNode_of_ge_two hi, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
        abs_of_nonneg (by linarith)],
    show ((univ.erase i).erase 0).erase 1 = S.erase i by
      rw [show S = (univ.erase (0 : Fin (d + 2))).erase 1 from
          fin_filter_ge_two_eq_erase_zero_one d,
        erase_right_comm (a := i) (b := 0), erase_right_comm (a := i) (b := 1)],
    prod_congr rfl fun j hj => show |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)| =
        (M : ℝ) * |(k : ℝ) ^ 2 - ((j.val - 1 : ℕ) : ℝ) ^ 2| by
      rw [orDualNode_of_ge_two hi, orDualNode_of_ge_two (mem_filter.mp (mem_erase.mp hj).2).2]
      push_cast [k]
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M)],
    ← Finset.prod_image (f := fun r : ℕ => (M : ℝ) * |(k : ℝ) ^ 2 - (r : ℝ) ^ 2|)
      ((injOn_val_sub_one_ge_two d).mono (erase_subset _ _)),
    ← sdiff_singleton_eq_erase, Finset.image_sdiff_of_injOn (injOn_val_sub_one_ge_two d)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hi⟩)),
    image_val_sub_one_ge_two, image_singleton, sdiff_singleton_eq_erase,
    prod_mul_distrib, prod_const, card_erase_of_mem (mem_Ico.mpr ⟨hk1, by omega⟩), Nat.card_Ico,
    Nat.add_sub_cancel,
    show 2 * ((M : ℝ) * (k : ℝ) ^ 2 * (((M : ℝ) * (k : ℝ) ^ 2 - 1) *
        ((M : ℝ) ^ (d - 1) * ∏ r ∈ (Finset.Ico 1 (d + 1)).erase k, |(k : ℝ) ^ 2 - (r : ℝ) ^ 2|))) =
      ((M : ℝ) * (k : ℝ) ^ 2 - 1) * ((M : ℝ) * (M : ℝ) ^ (d - 1)) *
        (2 * (k : ℝ) ^ 2 *
          ∏ r ∈ (Finset.Ico 1 (d + 1)).erase k, |(k : ℝ) ^ 2 - (r : ℝ) ^ 2|) by ring,
    ← pow_succ', show d - 1 + 1 = d by omega, Finset.prod_abs_sq_sub_Ico_eq_factorial hk1 hkd]

/-- Ratio bound on barycentric weights: for `2 ≤ M` and `2 ≤ i.val`,
`|orDualRawWeight M d i| ≤ (2 / (M - 1)) * (1 / (i.val - 1) ^ 2) * orDualRawWeight M d 0`. -/
private theorem abs_orDualRawWeight_le_ratio {M d : ℕ} (hM : 2 ≤ M) (i : Fin (d + 2))
    (hi : 2 ≤ i.val) :
    |orDualRawWeight M d i| ≤
      ((2 : ℝ) / ((M : ℝ) - 1)) * (1 / ((i.val - 1 : ℕ) : ℝ) ^ 2) * orDualRawWeight M d 0 := by
  let k : ℕ := i.val - 1
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by cast_linarith [hM]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfac_le : (d.factorial : ℝ) ^ 2 ≤ ((d - k).factorial : ℝ) * ((d + k).factorial : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.factorial_sq_le_sub_mul_add (by omega : k ≤ d)
  have hk1 : 1 ≤ k := by omega
  have hMk_le : ((M : ℝ) - 1) * (k : ℝ) ^ 2 ≤ (M : ℝ) * (k : ℝ) ^ 2 - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ k ^ 2)
    linarith
  have hden_le : (((M : ℝ) - 1) * (k : ℝ) ^ 2) * ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2) ≤
      2 * ∏ j ∈ univ.erase i, |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)| := by
    rw [two_mul_orDualNode_denom_pos_idx_eq (d := d) hM i hi, mul_assoc ((M : ℝ) * (k : ℝ) ^ 2 - 1)]
    exact mul_le_mul hMk_le (mul_le_mul_of_nonneg_left hfac_le (by positivity)) (by positivity)
      (by linarith [mul_pos hM1_pos (sq_pos_of_pos hk_pos)])
  rw [orDualRawWeight, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_prod,
    orDualRawWeight_zero_eq,
    show (1 : ℝ) / ∏ j ∈ univ.erase i, |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)| =
      2 / (2 * ∏ j ∈ univ.erase i, |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)|) by ring,
    show (2 / ((M : ℝ) - 1)) * (1 / ((i.val - 1 : ℕ) : ℝ) ^ 2) *
        (1 / ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2)) =
      2 / ((((M : ℝ) - 1) * (k : ℝ) ^ 2) * ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2)) by
      dsimp only [k]
      field_simp]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le

/-- `ℓ¹` mass concentration of `orDualRawWeight` at node `0`: for `2 ≤ M`,
`∑ l, |orDualRawWeight M d l| ≤ 2 * ((M + 3) / (M - 1)) * orDualRawWeight M d 0`. -/
private theorem sum_abs_orDualRawWeight_le {M d : ℕ} (hM : 2 ≤ M) :
    ∑ l : Fin (d + 2), |orDualRawWeight M d l| ≤
      2 * (((M : ℝ) + 3) / ((M : ℝ) - 1)) * orDualRawWeight M d 0 := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by cast_linarith [hM]
  have hraw0_pos : 0 < orDualRawWeight M d 0 := by
    rw [orDualRawWeight_zero_eq]
    have : (0 : ℝ) < M := by cast_linarith [hM]
    positivity
  let S := univ.filter (fun i : Fin (d + 2) => 2 ≤ i.val)
  have hw1 : |orDualRawWeight M d 1| ≤
      orDualRawWeight M d 0 + ∑ i ∈ S, |orDualRawWeight M d i| := by
    have h0 : ∑ i : Fin (d + 2), orDualRawWeight M d i = 0 := by
      simpa using orDualRawWeight_orth_poly (M := M) (d := d) hM (q := 1) (by simp)
    rw [show orDualRawWeight M d 1 = -(orDualRawWeight M d 0 + ∑ i ∈ S, orDualRawWeight M d i) by
      linarith [sum_fin_add_two (orDualRawWeight M d)], abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_of_pos hraw0_pos).le (abs_sum_le_sum_abs _ _))
  have hbasel : ∑ i ∈ S, (1 : ℝ) / ((i.val - 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
    rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2)
      (injOn_val_sub_one_ge_two d), image_val_sub_one_ge_two]
    exact Finset.sum_inv_sq_le_two fun k hk => (mem_Ico.mp hk).1
  have htail : ∑ i ∈ S, |orDualRawWeight M d i| ≤ (4 / ((M : ℝ) - 1)) * orDualRawWeight M d 0 := by
    refine (sum_le_sum fun i hi => abs_orDualRawWeight_le_ratio hM i (mem_filter.mp hi).2).trans ?_
    rw [show ∑ i ∈ S, ((2 : ℝ) / ((M : ℝ) - 1)) * (1 / ((i.val - 1 : ℕ) : ℝ) ^ 2) *
          orDualRawWeight M d 0 = (2 / ((M : ℝ) - 1)) * orDualRawWeight M d 0 *
          ∑ i ∈ S, (1 : ℝ) / ((i.val - 1 : ℕ) : ℝ) ^ 2 by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring]
    exact (mul_le_mul_of_nonneg_left hbasel (by positivity)).trans_eq (by ring)
  rw [sum_fin_add_two (fun l => |orDualRawWeight M d l|), abs_of_pos hraw0_pos]
  have hcoeff : 1 + 4 / ((M : ℝ) - 1) = ((M : ℝ) + 3) / ((M : ℝ) - 1) := by
    field_simp [hM1_pos.ne']
    ring
  nlinarith [hw1, htail, hcoeff]

/-- **Explicit closed-form dual witness theorem for `OR_n = threshold n 1`**
([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
[Špalek, Section 3][Spalek2008]):
for every `M ≥ 2` and every `d, n : ℕ` with `max 1 (M * d ^ 2) ≤ n`, `orDualPoly M d n` is an
explicit `IsDualPoly d (1 - 4 / (M + 3)) (threshold n 1) (orDualPoly M d n)` witness. -/
theorem isDualPoly_orDualPoly {M d n : ℕ} (hM : 2 ≤ M) (hn : max 1 (M * d ^ 2) ≤ n) :
    IsDualPoly d (1 - 4 / ((M : ℝ) + 3)) (threshold n 1) (orDualPoly M d n) := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by cast_linarith [hM]
  have hMp3_pos : (0 : ℝ) < (M : ℝ) + 3 := by positivity
  have hl1_raw_pos := sum_abs_orDualRawWeight_pos (d := d) hM
  have horth (S : Finset (Fin n)) (hS : #S ≤ d) : fourierCoeff (orDualPoly M d n) S = 0 := by
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card, sum_orDualPoly_mul_eq_layerAverage]
    obtain ⟨q, hq_deg, hq_avg⟩ :=
      exists_natDegree_le_eval_eq_layerAverage (lowDegree_mono hS (chi_mem_lowDegree (F := ℝ) S))
    rw [show ∑ i : Fin (d + 2), orDualWeight M d i * layerAverage (chi ℝ S) (orDualNode M i.val) =
        (∑ i : Fin (d + 2), orDualRawWeight M d i * q.eval (orDualNode M i.val : ℝ)) /
          ∑ l : Fin (d + 2), |orDualRawWeight M d l| by
        rw [sum_div]
        exact sum_congr rfl fun i _ => by
          rw [hq_avg (orDualNode M i.val) (by simpa using orDualNode_le_of_bound hn i),
            orDualWeight]
          ring,
      orDualRawWeight_orth_poly hM hq_deg, zero_div, zero_div]
  refine ⟨horth, sum_abs_orDualPoly_eq_one hM hn, ?_⟩
  have hval0 : orDualPoly M d n (fun _ => false) = orDualWeight M d 0 := by
    unfold orDualPoly
    rw [Finset.sum_eq_single (0 : Fin (d + 2)) (fun i _ hne => ite_eq_right_iff.mpr fun h => by
      have hpos : 0 < orDualNode M i.val := by
        simpa [orDualNode] using
          orDualNode_strictMono hM (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
      simp [weight] at h
      omega) (by simp)]
    simp [weight, orDualNode]
  rw [sum_mul_signVal_threshold_one_right
      (sum_eq_zero_of_fourierCoeff_empty (horth ∅ (Nat.zero_le d))),
    hval0, orDualWeight, ← mul_div_assoc, le_div_iff₀ hl1_raw_pos,
    show 1 - 4 / ((M : ℝ) + 3) = ((M : ℝ) - 1) / ((M : ℝ) + 3) by
      field_simp [hMp3_pos.ne']
      ring]
  exact (mul_le_mul_of_nonneg_left (sum_abs_orDualRawWeight_le hM) (by positivity)).trans_eq
    (by field_simp [hM1_pos.ne', hMp3_pos.ne'])

/-- De Morgan identity expressing `AND_n = threshold n n` in terms of `OR_n = threshold n 1`. -/
private theorem threshold_self_eq_not_threshold_one_right (n : ℕ) :
    threshold n n = fun x => !(threshold n 1 fun i => !x i) := by
  funext x
  rw [threshold_self, threshold_one_right, ← decide_not, decide_eq_decide]
  simp

/-- **Explicit closed-form dual witness theorem for `AND_n = threshold n n`**
([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
[Špalek, Section 3][Spalek2008]):
for every `M ≥ 2` and every `d, n : ℕ` with `max 1 (M * d ^ 2) ≤ n`, `andDualPoly M d n` is an
explicit `IsDualPoly d (1 - 4 / (M + 3)) (threshold n n) (andDualPoly M d n)` witness. -/
theorem isDualPoly_andDualPoly {M d n : ℕ} (hM : 2 ≤ M) (hn : max 1 (M * d ^ 2) ≤ n) :
    IsDualPoly d (1 - 4 / ((M : ℝ) + 3)) (threshold n n) (andDualPoly M d n) := by
  rw [threshold_self_eq_not_threshold_one_right]
  exact isDualPoly_neg_comp_not (isDualPoly_orDualPoly hM hn)

/-- **Explicit constructive dual witness for `AND_m ∘ OR_n`**
([Bun and Thaler, Section 3.2, Remark 6, and Section 4.6][BunThaler2015]): whenever
`max 1 (17 * D ^ 2) ≤ m` and `max 1 (37 * d ^ 2) ≤ n`,
`dualComp (andDualPoly 17 D m) (fun _ => orDualPoly 37 d n)` is an explicit
`IsDualPoly ((D + 1) * (d + 1) - 1) (17 / 25)` dual witness for `AND_m ∘ OR_n` (without using
Hahn–Banach). -/
theorem isDualPoly_dualComp_andOfOr_explicit {D d m n : ℕ}
    (hm : max 1 (17 * D ^ 2) ≤ m) (hn : max 1 (37 * d ^ 2) ≤ n) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (17 / 25 : ℝ)
      (fun x : BitString (m * n) =>
        threshold m m fun j : Fin m =>
          threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i)))
      (dualComp (andDualPoly 17 D m) (fun _ => orDualPoly 37 d n)) := by
  have hΨ : IsDualPoly D (4 / 5 : ℝ) (threshold m m) (andDualPoly 17 D m) := by
    convert isDualPoly_andDualPoly (M := 17) (by omega) hm using 1
    norm_num
  have hψ : IsDualPoly d (9 / 10 : ℝ) (threshold n 1) (orDualPoly 37 d n) := by
    convert isDualPoly_orDualPoly (M := 37) (by omega) hn using 1
    norm_num
  obtain ⟨hfn, hfp⟩ := falseNegMass_eq_zero_of_isDualPoly_threshold_one_right hψ (by norm_num)
  have hcomp := isDualPoly_dualComp_and (η := (1 / 10 : ℝ)) hΨ (fun _ => hψ) (fun _ => hfn)
    (fun _ => hfp.trans_eq (by norm_num))
  convert hcomp using 1
  norm_num

/-- **Explicit constructive dual witness for canonical `Cslib.BitString.tribes w s`**
([Bun and Thaler, Section 3.2, Remark 6, and Section 4.6][BunThaler2015]): whenever
`max 1 (17 * D ^ 2) ≤ s` and `max 1 (37 * d ^ 2) ≤ w`,
`dualComp (orDualPoly 17 D s) (fun _ => andDualPoly 37 d w)` is an explicit
`IsDualPoly ((D + 1) * (d + 1) - 1) (17 / 25)` dual witness for `tribes w s`. -/
theorem isDualPoly_dualComp_tribes_explicit {D d w s : ℕ}
    (hs : max 1 (17 * D ^ 2) ≤ s) (hw : max 1 (37 * d ^ 2) ≤ w) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (17 / 25 : ℝ) (tribes w s)
      (dualComp (orDualPoly 17 D s) (fun _ => andDualPoly 37 d w)) := by
  have hΨ : IsDualPoly D (4 / 5 : ℝ) (threshold s 1) (orDualPoly 17 D s) := by
    convert isDualPoly_orDualPoly (M := 17) (by omega) hs using 1
    norm_num
  have hψ : IsDualPoly d (9 / 10 : ℝ) (threshold w w) (andDualPoly 37 d w) := by
    convert isDualPoly_andDualPoly (M := 37) (by omega) hw using 1
    norm_num
  obtain ⟨hfp, hfn⟩ := falsePosMass_eq_zero_of_isDualPoly_threshold_self hψ (by norm_num)
  have hcomp := isDualPoly_dualComp_or (η := (1 / 10 : ℝ)) hΨ (fun _ => hψ) (fun _ => hfp)
    (fun _ => hfn.trans_eq (by norm_num))
  have htribes : tribes w s = fun x : BitString (s * w) =>
      threshold s 1 fun j : Fin s =>
        threshold w w fun i : Fin w => x (finProdFinEquiv (j, i)) := by
    funext x
    simp [tribes, threshold_one_right, threshold_self]
  rw [htribes]
  convert hcomp using 1
  norm_num

/-! ### Section 4: Tight `Ω(√(m · n))` Approximate-Degree Lower Bounds -/

/-- Existence of a sharp-threshold Nisan–Szegedy dual polynomial for `OR_n = threshold n 1` at any
correlation `γ ∈ [0, 1)` whenever `2 * d ^ 2 < (1 - γ) * n`
([Sherstov, Theorem 2.3][Sherstov2013AndOr], [Bun and Thaler, Section 3.2][BunThaler2015]). -/
theorem exists_isDualPoly_threshold_one_right {n d : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hnd : 2 * (d : ℝ) ^ 2 < (1 - γ) * (n : ℝ)) :
    ∃ ψ : BitString n → ℝ,
      IsDualPoly d γ (threshold n 1) ψ ∧ γ < ∑ z, ψ z * signVal (threshold n 1 z) := by
  let ε : ℝ≥0 := ⟨γ / 2, by linarith⟩
  have h2ε : 2 * (ε : ℝ) = γ := by change 2 * (γ / 2) = γ; ring
  have hlt : d < approxDegree ε (threshold n 1) := by
    by_contra hle
    push Not at hle
    have hns := one_sub_two_mul_mul_blockSensitivity_le (ε := ε) (threshold n 1)
    rw [blockSensitivity_threshold_one_right, h2ε] at hns
    have hpow := Nat.pow_le_pow_left hle 2
    cast_linarith [hpow]
  simpa [h2ε] using exists_isDualPoly_of_lt_approxDegree hlt

/-- Square-root dual polynomial witness for `OR_n = threshold n 1` at correlation `1 - 2 / k`:
for any `n > 0` and `k ≥ 2`, there exist `d` and `ψ` with `n ≤ k * (d + 1) ^ 2` and
`IsDualPoly d (1 - 2 / k) (threshold n 1) ψ`. -/
private theorem exists_isDualPoly_threshold_one_right_of_pos {n k : ℕ}
    (hn : 0 < n) (hk : 2 ≤ k) :
    ∃ d ψ, n ≤ k * (d + 1) ^ 2 ∧
      IsDualPoly d (1 - 2 / (k : ℝ)) (threshold n 1) ψ := by
  let d : ℕ := Nat.sqrt ((n - 1) / k)
  have hsq : d ^ 2 ≤ (n - 1) / k := by rw [sq]; exact Nat.sqrt_le _
  have hlt_sq : (n - 1) / k < (d + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have hmul_lt : k * d ^ 2 < n := by
    have h1 := Nat.mul_div_le (n - 1) k
    have h2 := Nat.mul_le_mul_left k hsq
    omega
  have hmul_le : n ≤ k * (d + 1) ^ 2 := by
    have h1 : n - 1 < k * ((n - 1) / k + 1) := Nat.lt_mul_div_succ (n - 1) (by omega : 0 < k)
    have h2 : k * ((n - 1) / k + 1) ≤ k * (d + 1) ^ 2 := Nat.mul_le_mul_left k hlt_sq
    omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hγ0 : 0 ≤ 1 - 2 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]
    exact_mod_cast hk
  have hnd : 2 * (d : ℝ) ^ 2 < (1 - (1 - 2 / (k : ℝ))) * (n : ℝ) := by
    rw [show 1 - (1 - 2 / (k : ℝ)) = 2 / (k : ℝ) by ring, div_mul_eq_mul_div, lt_div_iff₀ hk_pos,
      show 2 * (d : ℝ) ^ 2 * (k : ℝ) = 2 * ((k : ℝ) * (d : ℝ) ^ 2) by ring]
    cast_linarith [hmul_lt]
  obtain ⟨ψ, hψ, _⟩ := exists_isDualPoly_threshold_one_right hγ0 hnd
  exact ⟨d, ψ, hmul_le, hψ⟩

/-- **General `AND_m ∘ g` approximate-degree lower bound via one-sided dual composition**:
if every inner function `g i` admits a dual witness `ψ i` of pure high degree `> d` with
`falseNegMass = 0` and `falsePosMass ≤ 1 / 10`, then
`m * (d + 1) ^ 2 ≤ 10 * approxDegree (1 / 3) (AND_m ∘ g) ^ 2`. -/
theorem mul_le_ten_mul_approxDegree_and_comp_sq {m n d : ℕ}
    (g : Fin m → BooleanFunction n) {ψ : Fin m → BitString n → ℝ} {γ_g : Fin m → ℝ}
    (hψ : ∀ i, IsDualPoly d (γ_g i) (g i) (ψ i))
    (hfn : ∀ i, falseNegMass (ψ i) (g i) = 0)
    (hfp : ∀ i, falsePosMass (ψ i) (g i) ≤ 1 / 10) :
    m * (d + 1) ^ 2 ≤ 10 * approxDegree (1 / 3)
      (fun x : BitString (m * n) =>
        threshold m m fun j : Fin m => g j fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨D, ψ₀, hm_le, hψ₀⟩ :=
    exists_isDualPoly_threshold_one_right_of_pos hm (k := 10) (by decide)
  have hΨ : IsDualPoly D (4 / 5 : ℝ) (threshold m m) (fun y => -ψ₀ fun i => !y i) := by
    rw [threshold_self_eq_not_threshold_one_right]
    convert isDualPoly_neg_comp_not hψ₀ using 1
    norm_num
  have hcomp := isDualPoly_dualComp_and hΨ hψ hfn hfp
  have hlt := lt_approxDegree_of_isDualPoly (ε := 1 / 3) hcomp (by norm_num)
  have hpos : 1 ≤ (D + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos d)
  have hle : (D + 1) * (d + 1) ≤ approxDegree (1 / 3)
      (fun x : BitString (m * n) =>
        threshold m m fun j : Fin m => g j fun i : Fin n => x (finProdFinEquiv (j, i))) := by
    omega
  calc m * (d + 1) ^ 2
      ≤ 10 * (D + 1) ^ 2 * (d + 1) ^ 2 := Nat.mul_le_mul_right _ hm_le
    _ = 10 * ((D + 1) * (d + 1)) ^ 2 := by ring
    _ ≤ 10 * approxDegree (1 / 3)
          (fun x : BitString (m * n) =>
            threshold m m fun j : Fin m => g j fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2 :=
        Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hle 2)

/-- **Tight `Ω(√(m · n))` approximate-degree lower bound for `AND_m ∘ OR_n`**
([Sherstov, Theorems 1.1 and 3.1][Sherstov2013AndOr],
[Bun and Thaler, Section 3, Theorem 2 (lower bound)][BunThaler2015]):
for all `m n : ℕ`, `m * n ≤ 200 * approxDegree (1 / 3) (AND_m ∘ OR_n) ^ 2`. -/
theorem mul_le_two_hundred_mul_approxDegree_andOfOr_sq (m n : ℕ) :
    m * n ≤ 200 * approxDegree (1 / 3)
      (fun x : BitString (m * n) =>
        threshold m m fun j : Fin m =>
          threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨d, ψ, hn_le, hψ0⟩ := exists_isDualPoly_threshold_one_right_of_pos hn (k := 20) (by decide)
  have hψ : IsDualPoly d (9 / 10 : ℝ) (threshold n 1) ψ := by
    convert hψ0 using 1
    norm_num
  obtain ⟨hfn, hfp⟩ := falseNegMass_eq_zero_of_isDualPoly_threshold_one_right hψ (by norm_num)
  have hmain := mul_le_ten_mul_approxDegree_and_comp_sq (m := m) (fun _ => threshold n 1)
    (fun _ => hψ) (fun _ => hfn) (fun _ => hfp.trans_eq (by norm_num))
  calc m * n
      ≤ m * (20 * (d + 1) ^ 2) := Nat.mul_le_mul_left m hn_le
    _ = 20 * (m * (d + 1) ^ 2) := by ring
    _ ≤ 20 * (10 * approxDegree (1 / 3)
          (fun x : BitString (m * n) =>
            threshold m m fun j : Fin m =>
              threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2) :=
        Nat.mul_le_mul_left 20 hmain
    _ = 200 * approxDegree (1 / 3)
          (fun x : BitString (m * n) =>
            threshold m m fun j : Fin m =>
              threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2 := by ring

/-- De Morgan equivalence showing `tribes w s` is `¬ (AND_s ∘ OR_w)` on negated bits. -/
private theorem tribes_eq_not_andOfOr_not (w s : ℕ) :
    tribes w s = fun x : BitString (s * w) =>
      !(threshold s s fun j : Fin s =>
        threshold w 1 fun i : Fin w => !x (finProdFinEquiv (j, i))) := by
  funext x
  rw [tribes, threshold_self, ← decide_not, decide_eq_decide]
  simp [threshold_one_right]

/-- **Tight `Ω(√(s · w))` approximate-degree lower bound for canonical `BitString.tribes w s`**
([Sherstov, Theorems 1.1 and 3.1][Sherstov2013AndOr],
[Bun and Thaler, Section 3, Theorem 2 (lower bound)][BunThaler2015]):
for all `w s : ℕ`, `s * w ≤ 200 * approxDegree (1 / 3) (BitString.tribes w s) ^ 2`. -/
theorem mul_le_two_hundred_mul_approxDegree_tribes_sq (w s : ℕ) :
    s * w ≤ 200 * approxDegree (1 / 3) (tribes w s) ^ 2 := by
  have hcomp_not :
      approxDegree (1 / 3) (tribes w s) =
        approxDegree (1 / 3)
          (fun x : BitString (s * w) =>
            threshold s s fun j : Fin s =>
              threshold w 1 fun i : Fin w => x (finProdFinEquiv (j, i))) := by
    rw [tribes_eq_not_andOfOr_not, approxDegree_not]
    let g : BooleanFunction (s * w) := fun x =>
      threshold s s fun j : Fin s =>
        threshold w 1 fun i : Fin w => x (finProdFinEquiv (j, i))
    have hkey (h : BooleanFunction (s * w)) :
        approxDegree (1 / 3) (fun x => h fun k => !x k) ≤ approxDegree (1 / 3) h := by
      obtain ⟨p, hp, hph⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := h)
      exact approxDegree_le_of_mem_lowDegree (comp_not_mem_lowDegree hp)
        fun x => hph (fun k => !x k)
    refine le_antisymm (hkey g) ?_
    simpa only [Bool.not_not] using hkey (fun x => g fun k => !x k)
  rw [hcomp_not]
  exact mul_le_two_hundred_mul_approxDegree_andOfOr_sq s w

end Cslib.QueryComplexity
