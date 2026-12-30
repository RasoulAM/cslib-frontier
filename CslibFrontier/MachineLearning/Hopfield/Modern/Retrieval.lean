/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Hopfield.Modern.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modern continuous Hopfield networks: local storage and one-update retrieval

Formalizes pattern separation, local storage around well-separated patterns (Lemmas A5–A7 and the
ball-disjointness criteria of Appendix A.1.6), one-update retrieval (Theorem 4 / A8), and
exponentially small retrieval error (Theorem 5 / A9) from [Ramsauer2021].

To avoid an empty-minimum junk value, `patternSep` is indexed over `[Nontrivial ι]` (`|ι| ≥ 2`);
for a single stored pattern `|ι| = 1`, `update β X ξ` equals that pattern identically. As in
`Jacobian.lean`, `existsUnique_fixedPoint_in_patternBall` and the storage criteria require no
`[CompleteSpace E]`, because `patternBall β X i ∩ convexHull ℝ (Set.range X)` is compact and
`update`-invariant; `[CompleteSpace E]` is assumed only for the Bochner-integral mean-value
Jacobian `meanJacobian` in `update_sub_eq_meanJacobian` and `one_update_retrieval`.

Three source-statement notes:

* **Lemma A6 (contraction):** `exists_lipschitzOnWith_lt_one_patternBall` covers both
  `r = 1 / (2 |ι| β ‖X‖²) ≤ 1 / 2` (constant `1 - r`, via Lemma A2) and `r > 1 / 2` (where
  `β ‖X‖² < 1 / |ι| < 1`, constant `β ‖X‖²`, via `norm_jacobian_le_of_center`).
* **Theorem 5 / A9 (second inequality):** [Ramsauer2021, Section 2, Eq. (9) and Appendix A.1.6,
  Theorem A9] print `‖x_i - x_i*‖` on the left-hand side while introducing a bound on the
  retrieval error `‖f(ξ) - x_i‖`. Both bounds hold: `norm_update_sub_pattern_le_exp` bounds
  `‖update β X ξ - X i‖` for any `ξ` with `‖X i - ξ‖ ≤ 1 / (2 β ‖X‖)`, and
  `norm_sub_fixedPoint_le_exp` specializes it to a fixed point `x_star`.
* **Definition 1 / 5 (`IsPatternStored`):** requires `∀ j, X j ∈ S j` so the caller-supplied
  family `S` cannot degenerate to `S i = {x_star}` and `S j = ∅` for `j ≠ i`; in the positive
  storage theorems `S` is `patternBall β X`, a family of closed balls centered at `X j` of
  positive radius `1 / (β |ι| ‖X‖)`.

## Main definitions

* `Cslib.MachineLearning.Hopfield.Modern.patternSep`: separation
  `Δ_i = min_{j ≠ i} (⟪X i, X i⟫ - ⟪X i, X j⟫)` for `[Nontrivial ι]`.
* `Cslib.MachineLearning.Hopfield.Modern.patternBall`: closed ball `S_i` of radius
  `1 / (β * |ι| * ‖X‖)` centered at `X i`.
* `Cslib.MachineLearning.Hopfield.Modern.IsPatternStored`: pattern `i` is stored in a family of
  sets `S : ι → Set E` containing each `X j`.
* `Cslib.MachineLearning.Hopfield.Modern.meanJacobian`: integral mean-value Jacobian
  `∫ t in 0..1, jacobian β X (t • ξ + (1 - t) • y)`.

## Main results

* `Cslib.MachineLearning.Hopfield.Modern.update_mapsTo_patternBall`: invariance of `patternBall`
  ([Ramsauer2021, Appendix A.1.5, Lemma A5]).
* `Cslib.MachineLearning.Hopfield.Modern.exists_lipschitzOnWith_lt_one_patternBall`: strict
  contraction on `patternBall` ([Ramsauer2021, Appendix A.1.5, Lemma A6]).
* `Cslib.MachineLearning.Hopfield.Modern.existsUnique_fixedPoint_in_patternBall`: unique attracting
  fixed point in `patternBall` ([Ramsauer2021, Appendix A.1.5, Lemma A7]).
* `Cslib.MachineLearning.Hopfield.Modern.isPatternStored_of_sep`,
  `Cslib.MachineLearning.Hopfield.Modern.isPatternStored_of_master`: local storage criteria
  under the separation and master inequalities ([Ramsauer2021, Appendix A.1.6]).
* `Cslib.MachineLearning.Hopfield.Modern.update_sub_eq_meanJacobian`,
  `Cslib.MachineLearning.Hopfield.Modern.one_update_retrieval`,
  `Cslib.MachineLearning.Hopfield.Modern.norm_update_sub_fixedPoint_lt`: integral mean-value
  identity and one-update retrieval ([Ramsauer2021, Theorem 4 and Theorem A8]).
* `Cslib.MachineLearning.Hopfield.Modern.norm_update_sub_pattern_le`,
  `Cslib.MachineLearning.Hopfield.Modern.norm_update_sub_pattern_le_max`,
  `Cslib.MachineLearning.Hopfield.Modern.norm_update_sub_pattern_le_exp`,
  `Cslib.MachineLearning.Hopfield.Modern.norm_sub_fixedPoint_le_exp`: exponentially small retrieval
  error ([Ramsauer2021, Theorem 5 and Theorem A9]).

## References

* [H. Ramsauer et al., *Hopfield Networks is All You Need*][Ramsauer2021], Section 2 (Definition 1,
  Eqs. (5)–(9), Theorems 4–5), Appendix A.1.5 (Definitions 2–3, Lemmas A5–A7), Appendix A.1.6
  (Definition 5, Theorems A8–A9), and Appendix A.2 (Lemma A32).
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.Modern

open Cslib.ForMathlib (softmax softmax_nonneg sum_softmax_eq_one
  one_sub_softmax_le_of_forall_le_sub)
open Filter MeasureTheory
open scoped BigOperators NNReal RealInnerProductSpace Topology

section Separation

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical in
/-- Separation `Δ_i = min_{j ≠ i} (⟪X i, X i⟫ - ⟪X i, X j⟫)` of pattern `X i` from all other stored
patterns ([Ramsauer2021, Section 2, Eq. (5); Appendix A.1.5, Definition 2]). -/
def patternSep [Nontrivial ι] (X : ι → E) (i : ι) : ℝ :=
  (Finset.univ.erase i).inf' Finset.univ_nontrivial.erase_nonempty
    fun j => ⟪X i, X i⟫ - ⟪X i, X j⟫

open scoped Classical in
/-- `patternSep X i ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫` for every `j ≠ i`. -/
theorem patternSep_le [Nontrivial ι] (X : ι → E) {i j : ι} (hji : j ≠ i) :
    patternSep X i ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫ :=
  Finset.inf'_le (fun k => ⟪X i, X i⟫ - ⟪X i, X k⟫)
    (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

open scoped Classical in
/-- Characterization of lower bounds on `patternSep X i`. -/
theorem le_patternSep_iff [Nontrivial ι] (X : ι → E) (i : ι) (c : ℝ) :
    c ≤ patternSep X i ↔ ∀ j : ι, j ≠ i → c ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫ :=
  ⟨fun h _ hj => h.trans (patternSep_le X hj),
    fun h => Finset.le_inf' _ _ fun j hj => h j (Finset.ne_of_mem_erase hj)⟩

/-- Equivalent form `Δ_i = ⟪X i, X i⟫ - max_{j ≠ i} ⟪X i, X j⟫`. -/
theorem patternSep_eq_sub_sup' [Nontrivial ι] [DecidableEq ι] (X : ι → E) (i : ι) :
    patternSep X i =
      ⟪X i, X i⟫ - (Finset.univ.erase i).sup' Finset.univ_nontrivial.erase_nonempty
        (fun j => ⟪X i, X j⟫) := by
  apply le_antisymm
  · rw [le_sub_comm]
    exact Finset.sup'_le _ _ fun j hj => by
      linarith [patternSep_le X (Finset.ne_of_mem_erase hj)]
  · rw [le_patternSep_iff]
    intro j hji
    linarith [Finset.le_sup' (fun k => ⟪X i, X k⟫)
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]

/-- Closed ball `S_i = {ξ | ‖ξ - X i‖ ≤ 1 / (β * |ι| * ‖X‖)}` centered at pattern `X i`
([Ramsauer2021, Appendix A.1.5, Definition 3]). Intended for `0 < β` and `0 < ‖X‖`; when `β = 0`
or `X = 0`, `1 / 0 = 0` yields `{X i}`, and when `β < 0` and `0 < ‖X‖` it is empty. -/
def patternBall (β : ℝ) (X : ι → E) (i : ι) : Set E :=
  Metric.closedBall (X i) (1 / (β * (Fintype.card ι : ℝ) * ‖X‖))

omit [InnerProductSpace ℝ E] in
/-- Defining formula for `patternBall`. -/
theorem patternBall_def (β : ℝ) (X : ι → E) (i : ι) :
    patternBall β X i = Metric.closedBall (X i) (1 / (β * (Fintype.card ι : ℝ) * ‖X‖)) := by
  rw [patternBall]

omit [InnerProductSpace ℝ E] in
/-- Membership in `patternBall β X i`. -/
@[simp]
theorem mem_patternBall_iff {β : ℝ} {X : ι → E} {i : ι} {ξ : E} :
    ξ ∈ patternBall β X i ↔ ‖ξ - X i‖ ≤ 1 / (β * (Fintype.card ι : ℝ) * ‖X‖) := by
  rw [patternBall, Metric.mem_closedBall, dist_eq_norm]

omit [InnerProductSpace ℝ E] in
/-- `X i ∈ patternBall β X i` for `0 < β` and `0 < ‖X‖`. -/
theorem self_mem_patternBall {β : ℝ} (hβ : 0 < β) {X : ι → E} (hM : 0 < ‖X‖) (i : ι) :
    X i ∈ patternBall β X i := by
  rw [mem_patternBall_iff, sub_self, norm_zero]
  positivity

/-- Pattern `i` is *stored* with respect to a family of sets `S : ι → Set E`
([Ramsauer2021, Section 2, Definition 1; Appendix A.1.6, Definition 5]): every `S j` contains `X j`,
`S i` contains a unique fixed point `x_star` of `update β X`, every orbit starting in `S i`
converges to `x_star`, and `S i` is disjoint from `S j` for all `j ≠ i`. In the source each `S j`
is a closed ball around `X j` (such as `patternBall β X j`). -/
def IsPatternStored (β : ℝ) (X : ι → E) (S : ι → Set E) (i : ι) : Prop :=
  (∀ j : ι, X j ∈ S j) ∧
  ∃ x_star ∈ S i,
    update β X x_star = x_star ∧
    (∀ y ∈ S i, update β X y = y → y = x_star) ∧
    (∀ ξ ∈ S i, Tendsto (fun t => (update β X)^[t] ξ) atTop (𝓝 x_star)) ∧
    ∀ j : ι, j ≠ i → Disjoint (S i) (S j)

/-- Unfolding characterization of `IsPatternStored`. -/
theorem isPatternStored_iff {β : ℝ} {X : ι → E} {S : ι → Set E} {i : ι} :
    IsPatternStored β X S i ↔
      (∀ j : ι, X j ∈ S j) ∧
      ∃ x_star ∈ S i,
        update β X x_star = x_star ∧
        (∀ y ∈ S i, update β X y = y → y = x_star) ∧
        (∀ ξ ∈ S i, Tendsto (fun t => (update β X)^[t] ξ) atTop (𝓝 x_star)) ∧
        ∀ j : ι, j ≠ i → Disjoint (S i) (S j) := by
  rw [IsPatternStored]

/-! ### Residual softmax mass and distance to a stored pattern -/

/-- Exponential upper bound on the residual softmax weight `1 - p_i` in terms of `patternSep X i`
and `‖ξ - X i‖`. -/
theorem one_sub_softmax_le_of_sep [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (i : ι) (ξ : E) :
    1 - softmax (β • fun j => ⟪X j, ξ⟫) i ≤
      ((Fintype.card ι : ℝ) - 1) *
        Real.exp (-β * (patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖)) := by
  have h := one_sub_softmax_le_of_forall_le_sub (β • fun j => ⟪X j, ξ⟫) i
    (c := β * (patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖)) fun j hji => by
      have hinner : ⟪X i, ξ⟫ - ⟪X j, ξ⟫ =
          (⟪X i, X i⟫ - ⟪X i, X j⟫) - ⟪X j - X i, ξ - X i⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (X j) (X i)]; ring
      have hdiff : ‖X j - X i‖ ≤ 2 * ‖X‖ :=
        (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm X j, norm_le_pi_norm X i])
      have hcs : ⟪X j - X i, ξ - X i⟫ ≤ 2 * ‖ξ - X i‖ * ‖X‖ :=
        (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (ξ - X i)])
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith [patternSep_le X hji]
  simpa only [neg_mul] using h

/-- Distance from `update β X ξ` to `X i` bounded by `2 * (1 - p_i) * ‖X‖`. -/
theorem norm_update_sub_pattern_le_of_softmax (β : ℝ) (X : ι → E) (i : ι) (ξ : E) :
    ‖update β X ξ - X i‖ ≤ 2 * (1 - softmax (β • fun j => ⟪X j, ξ⟫) i) * ‖X‖ := by
  classical
  have : Nonempty ι := ⟨i⟩
  set p := softmax (β • fun j => ⟪X j, ξ⟫)
  have hsub : update β X ξ - X i = ∑ j ∈ Finset.univ.erase i, p j • (X j - X i) := by
    have h0 : update β X ξ - X i = ∑ j : ι, p j • (X j - X i) := by
      simp only [update_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, p,
        sum_softmax_eq_one, one_smul]
    rw [h0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, smul_zero, zero_add]
  have h1p : ∑ j ∈ Finset.univ.erase i, p j = 1 - p i := by
    linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ i),
      sum_softmax_eq_one (β • fun r => ⟪X r, ξ⟫)]
  rw [hsub]
  calc ‖∑ j ∈ Finset.univ.erase i, p j • (X j - X i)‖
      ≤ ∑ j ∈ Finset.univ.erase i, p j * (2 * ‖X‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_of_nonneg (softmax_nonneg _ j)]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (by linarith [norm_le_pi_norm X j, norm_le_pi_norm X i]))
            (softmax_nonneg _ j))
    _ = 2 * (1 - p i) * ‖X‖ := by rw [← Finset.sum_mul, h1p]; ring

/-- Exponential bound on the one-step distance from `update β X ξ` to `X i`:
`‖update β X ξ - X i‖ ≤ 2 * (|ι| - 1) * exp (-β * (Δ_i - 2 * ‖ξ - X i‖ * ‖X‖)) * ‖X‖`. -/
theorem norm_update_sub_pattern_le [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (i : ι) (ξ : E) :
    ‖update β X ξ - X i‖ ≤
      2 * ((Fintype.card ι : ℝ) - 1) *
        Real.exp (-β * (patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖)) * ‖X‖ := by
  have h1 := norm_update_sub_pattern_le_of_softmax β X i ξ
  have h2 := one_sub_softmax_le_of_sep hβ X i ξ
  nlinarith [norm_nonneg X]

/-! ### Local storage (Lemmas A5–A7 and Appendix A.1.6) -/

private theorem one_sub_softmax_le_on_patternBall [Nontrivial ι] {β : ℝ} (hβ : 0 < β)
    (X : ι → E) (hM : 0 < ‖X‖) (i : ι)
    (hsep : 2 / (β * (Fintype.card ι : ℝ)) +
        β⁻¹ * Real.log (2 * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2) ≤
      patternSep X i)
    {ξ : E} (hξ : ξ ∈ patternBall β X i) :
    1 - softmax (β • fun j => ⟪X j, ξ⟫) i ≤
      1 / (2 * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr (Fintype.one_lt_card (α := ι))
  have hN1 : 0 < N - 1 := by linarith
  have hN : 0 < N := by linarith
  have harg : 0 < 2 * (N - 1) * N * β * ‖X‖ ^ 2 := by positivity
  rw [mem_patternBall_iff] at hξ
  have hrad : 2 * ‖ξ - X i‖ * ‖X‖ ≤ 2 / (β * N) := by
    calc 2 * ‖ξ - X i‖ * ‖X‖
        ≤ 2 * (1 / (β * N * ‖X‖)) * ‖X‖ := by gcongr
      _ = 2 / (β * N) := by field_simp [hβ.ne', hN.ne', hM.ne']
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : β⁻¹ * Real.log (2 * (N - 1) * N * β * ‖X‖ ^ 2) ≤
      patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖) hβ.le
  rw [mul_inv_cancel_left₀ hβ.ne'] at hmul
  have hexp : Real.exp (-β * (patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖)) ≤
      (2 * (N - 1) * N * β * ‖X‖ ^ 2)⁻¹ := by
    rw [← Real.exp_log harg, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  calc 1 - softmax (β • fun j => ⟪X j, ξ⟫) i
      ≤ (N - 1) * Real.exp (-β * (patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖)) :=
        one_sub_softmax_le_of_sep hβ.le X i ξ
    _ ≤ (N - 1) * (2 * (N - 1) * N * β * ‖X‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp hN1.le
    _ = 1 / (2 * N * β * ‖X‖ ^ 2) := by field_simp [hN1.ne', hN.ne', hβ.ne', hM.ne']

/-- **Invariance of `patternBall`** ([Ramsauer2021, Appendix A.1.5, Lemma A5]): under the
separation threshold, `update β X` maps `patternBall β X i` into itself. -/
theorem update_mapsTo_patternBall [Nontrivial ι] {β : ℝ} (hβ : 0 < β)
    (X : ι → E) (hM : 0 < ‖X‖) (i : ι)
    (hsep : 2 / (β * (Fintype.card ι : ℝ)) +
        β⁻¹ * Real.log (2 * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2) ≤
      patternSep X i) :
    Set.MapsTo (update β X) (patternBall β X i) (patternBall β X i) := by
  intro ξ hξ
  rw [mem_patternBall_iff]
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp := one_sub_softmax_le_on_patternBall hβ X hM i hsep hξ
  calc ‖update β X ξ - X i‖
      ≤ 2 * (1 - softmax (β • fun j => ⟪X j, ξ⟫) i) * ‖X‖ :=
        norm_update_sub_pattern_le_of_softmax β X i ξ
    _ ≤ 2 * (1 / (2 * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2)) * ‖X‖ := by gcongr
    _ = 1 / (β * (Fintype.card ι : ℝ) * ‖X‖) := by field_simp [hN.ne', hβ.ne', hM.ne']

/-- **Strict contraction on `patternBall`** ([Ramsauer2021, Appendix A.1.5, Lemma A6]): under the
separation threshold, `update β X` is `q`-Lipschitz on `patternBall β X i` for some `q < 1`
(specifically `1 - r` when `r = 1 / (2 |ι| β ‖X‖²) ≤ 1 / 2`, and `β ‖X‖²` when `r > 1 / 2`). -/
theorem exists_lipschitzOnWith_lt_one_patternBall [Nontrivial ι] {β : ℝ} (hβ : 0 < β)
    (X : ι → E) (hM : 0 < ‖X‖) (i : ι)
    (hsep : 2 / (β * (Fintype.card ι : ℝ)) +
        β⁻¹ * Real.log (2 * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2) ≤
      patternSep X i) :
    ∃ q : ℝ≥0, q < 1 ∧ LipschitzOnWith q (update β X) (patternBall β X i) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr (Fintype.one_lt_card (α := ι))
  have hN : 0 < N := by linarith
  set r : ℝ := 1 / (2 * N * β * ‖X‖ ^ 2)
  have hr_pos : 0 < r := by positivity
  by_cases hr : r ≤ 1 / 2
  · refine ⟨⟨1 - r, by linarith⟩, by change 1 - r < 1; linarith,
      Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun ξ _ => (hasFDerivAt_update β X ξ).hasFDerivWithinAt) (fun ξ hξ => ?_)
        (convex_closedBall _ _)⟩
    have hp : 1 - r ≤ softmax (β • fun j => ⟪X j, ξ⟫) i := by
      linarith [one_sub_softmax_le_on_patternBall hβ X hM i hsep hξ]
    refine (norm_jacobian_le_of_softmax_ge_of_le_half hβ.le X ξ i hp hr).trans_eq ?_
    have hmul : 2 * β * N * ‖X‖ ^ 2 * r = 1 := by
      dsimp only [r]; field_simp [hβ.ne', hN.ne', hM.ne']
    nlinarith
  · have hden_lt : 2 * N * β * ‖X‖ ^ 2 < 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * N * β * ‖X‖ ^ 2)).mp (lt_of_not_ge hr)
      linarith
    have hβM : β * ‖X‖ ^ 2 < 1 := by nlinarith [mul_nonneg hβ.le (sq_nonneg ‖X‖)]
    exact ⟨⟨β * ‖X‖ ^ 2, by positivity⟩, hβM,
      (contractingWith_update_of_center hβ.le hβM X 0
        fun j => by simpa using norm_le_pi_norm X j).toLipschitzWith.lipschitzOnWith⟩

/-- **Local Banach fixed point in `patternBall`** ([Ramsauer2021, Appendix A.1.5, Lemma A7],
without assuming `CompleteSpace E`): under the separation threshold, `patternBall β X i` contains
a unique fixed point `x_star` of `update β X`, and every orbit starting in `patternBall β X i`
converges to `x_star`. -/
theorem existsUnique_fixedPoint_in_patternBall [Nontrivial ι] {β : ℝ} (hβ : 0 < β)
    (X : ι → E) (hM : 0 < ‖X‖) (i : ι)
    (hsep : 2 / (β * (Fintype.card ι : ℝ)) +
        β⁻¹ * Real.log (2 * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2) ≤
      patternSep X i) :
    ∃ x_star ∈ patternBall β X i,
      update β X x_star = x_star ∧
      (∀ y ∈ patternBall β X i, update β X y = y → y = x_star) ∧
      ∀ ξ ∈ patternBall β X i, Tendsto (fun t => (update β X)^[t] ξ) atTop (𝓝 x_star) := by
  have hmapsS := update_mapsTo_patternBall hβ X hM i hsep
  obtain ⟨q, hq, hlip⟩ := exists_lipschitzOnWith_lt_one_patternBall hβ X hM i hsep
  set K : Set E := patternBall β X i ∩ convexHull ℝ (Set.range X)
  have hKc : IsComplete K :=
    (((Set.finite_range X).isCompact_convexHull ℝ).inter_left
      Metric.isClosed_closedBall).isComplete
  have hmapsK : Set.MapsTo (update β X) K K := fun ξ hξ =>
    ⟨hmapsS hξ.1, update_mem_convexHull β X ξ⟩
  have hconK : ContractingWith q (hmapsK.restrict _ K K) :=
    ⟨hq, fun x y => hlip x.property.1 y.property.1⟩
  have hXiK : X i ∈ K := ⟨self_mem_patternBall hβ hM i, subset_convexHull ℝ _ ⟨i, rfl⟩⟩
  obtain ⟨x_star, hxK, hfix, _, _⟩ := hconK.exists_fixedPoint' hKc hmapsK hXiK (edist_ne_top _ _)
  have huniq : ∀ y ∈ patternBall β X i, update β X y = y → y = x_star := fun y hy hfy => by
    have hyK : y ∈ K := ⟨hy, hfy ▸ update_mem_convexHull β X y⟩
    exact congrArg Subtype.val
      (hconK.fixedPoint_unique' (x := ⟨y, hyK⟩) (y := ⟨x_star, hxK⟩)
        (Subtype.ext hfy) (Subtype.ext hfix))
  refine ⟨x_star, hxK.1, hfix, huniq, fun ξ hξ => ?_⟩
  obtain ⟨y, hyK, hy_fix, hy_lim, _⟩ :=
    hconK.exists_fixedPoint' hKc hmapsK ⟨hmapsS hξ, update_mem_convexHull β X ξ⟩ (edist_ne_top _ _)
  rw [huniq y hyK.1 hy_fix] at hy_lim
  exact (tendsto_add_atTop_iff_nat 1).mp <|
    hy_lim.congr fun t => (Function.iterate_succ_apply (update β X) t ξ).symm

/-- If `0 < β` and `2 / (β * |ι|) < patternSep X i`, then `patternBall β X i` is disjoint from
`patternBall β X j` for every `j ≠ i` ([Ramsauer2021, Appendix A.1.6]). Note that `0 < ‖X‖` follows
from `0 < patternSep X i`. -/
theorem disjoint_patternBall_of_sep [Nontrivial ι] {β : ℝ} (hβ : 0 < β) (X : ι → E)
    {i j : ι} (hji : j ≠ i) (hsep : 2 / (β * (Fintype.card ι : ℝ)) < patternSep X i) :
    Disjoint (patternBall β X i) (patternBall β X j) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < ‖X‖ := by
    by_contra h0
    have hX0 : X i = 0 := norm_le_zero_iff.mp ((norm_le_pi_norm X i).trans (le_of_not_gt h0))
    have hle := patternSep_le X hji
    simp only [hX0, inner_zero_left, sub_self] at hle
    linarith [show (0 : ℝ) < 2 / (β * Fintype.card ι) by positivity]
  rw [Set.disjoint_left]
  intro z hzi hzj
  rw [mem_patternBall_iff] at hzi hzj
  have hdist : ‖X i - X j‖ ≤ 2 / (β * (Fintype.card ι : ℝ) * ‖X‖) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (X i) z (X j)
    rw [norm_sub_rev (X i) z] at h1
    linarith [show 1 / (β * (Fintype.card ι : ℝ) * ‖X‖) +
        1 / (β * (Fintype.card ι : ℝ) * ‖X‖) = 2 / (β * (Fintype.card ι : ℝ) * ‖X‖) by ring]
  have hle : patternSep X i ≤ 2 / (β * (Fintype.card ι : ℝ)) :=
    calc patternSep X i
        ≤ ⟪X i, X i - X j⟫ := by rw [inner_sub_right]; exact patternSep_le X hji
      _ ≤ ‖X i‖ * ‖X i - X j‖ := real_inner_le_norm _ _
      _ ≤ ‖X‖ * (2 / (β * (Fintype.card ι : ℝ) * ‖X‖)) :=
          mul_le_mul (norm_le_pi_norm X i) hdist (norm_nonneg _) hM.le
      _ = 2 / (β * (Fintype.card ι : ℝ)) := by field_simp [hβ.ne', hN.ne', hM.ne']
  linarith

/-- **Local storage criterion** ([Ramsauer2021, Appendix A.1.6]): if
`1 < 2 * (|ι| - 1) * |ι| * β * ‖X‖ ^ 2` (which forces both `0 < β` and `0 < ‖X‖`) and
`2 / (β * |ι|) + β⁻¹ * log (2 * (|ι| - 1) * |ι| * β * ‖X‖ ^ 2) ≤ patternSep X i`, then pattern `i`
is stored in `patternBall β X`. -/
theorem isPatternStored_of_sep [Nontrivial ι] {β : ℝ} (X : ι → E) (i : ι)
    (hassume : 1 < 2 * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2)
    (hsep : 2 / (β * (Fintype.card ι : ℝ)) +
        β⁻¹ * Real.log (2 * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2) ≤
      patternSep X i) :
    IsPatternStored β X (patternBall β X) i := by
  have hN2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  have hβ : 0 < β := by
    by_contra hle
    have : 2 * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) * β * ‖X‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (le_of_not_gt hle)) (sq_nonneg _)
    linarith
  have hM : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) fun h0 => by
    rw [← h0] at hassume
    norm_num at hassume
  obtain ⟨x_star, hx, hfix, huniq, hconv⟩ :=
    existsUnique_fixedPoint_in_patternBall hβ X hM i hsep
  have hgt : 2 / (β * (Fintype.card ι : ℝ)) < patternSep X i := by
    linarith [mul_pos (inv_pos.mpr hβ) (Real.log_pos hassume)]
  exact ⟨self_mem_patternBall hβ hM, x_star, hx, hfix, huniq, hconv,
    fun j hji => disjoint_patternBall_of_sep hβ X hji hgt⟩

/-- **Local storage criterion under the master inequality** ([Ramsauer2021, Appendix A.1.6]): if
`1 < 2 * |ι| ^ 2 * β * ‖X‖ ^ 2` (which forces both `0 < β` and `0 < ‖X‖`) and
`2 / (β * |ι|) + β⁻¹ * log (2 * |ι| ^ 2 * β * ‖X‖ ^ 2) ≤ patternSep X i`, then pattern `i` is
stored in `patternBall β X`. -/
theorem isPatternStored_of_master [Nontrivial ι] {β : ℝ} (X : ι → E) (i : ι)
    (hassume : 1 < 2 * (Fintype.card ι : ℝ) ^ 2 * β * ‖X‖ ^ 2)
    (hsep : 2 / (β * (Fintype.card ι : ℝ)) +
        β⁻¹ * Real.log (2 * (Fintype.card ι : ℝ) ^ 2 * β * ‖X‖ ^ 2) ≤
      patternSep X i) :
    IsPatternStored β X (patternBall β X) i := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr (Fintype.one_lt_card (α := ι))
  have hβ : 0 < β := by
    by_contra hle
    have : 2 * N ^ 2 * β * ‖X‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hle)) (sq_nonneg _)
    linarith
  have hM : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) fun h0 => by
    rw [← h0] at hassume
    norm_num at hassume
  have harg_pos : 0 < 2 * (N - 1) * N * β * ‖X‖ ^ 2 := by
    have : 0 < N - 1 := by linarith
    positivity
  have harg_le : 2 * (N - 1) * N * β * ‖X‖ ^ 2 ≤ 2 * N ^ 2 * β * ‖X‖ ^ 2 := by
    nlinarith [mul_nonneg hβ.le (sq_nonneg ‖X‖)]
  have hsep' : 2 / (β * N) + β⁻¹ * Real.log (2 * (N - 1) * N * β * ‖X‖ ^ 2) ≤ patternSep X i := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log harg_pos harg_le) (inv_nonneg.mpr hβ.le)]
  obtain ⟨j, hji⟩ := exists_ne i
  have hΔ_le : patternSep X i ≤ 2 * ‖X‖ ^ 2 := by
    have h1 := (patternSep_le X hji).trans_eq (inner_sub_right _ _ _).symm
    have h2 : ‖X i - X j‖ ≤ 2 * ‖X‖ :=
      (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm X i, norm_le_pi_norm X j])
    nlinarith [real_inner_le_norm (X i) (X i - X j), norm_le_pi_norm X i, norm_nonneg (X i - X j)]
  have hgt : 2 / (β * N) < 2 * ‖X‖ ^ 2 := by
    linarith [mul_pos (inv_pos.mpr hβ) (Real.log_pos hassume)]
  have hβNM : 1 < β * N * ‖X‖ ^ 2 := by
    have := (div_lt_iff₀ (by positivity : 0 < β * N)).mp hgt
    nlinarith
  exact isPatternStored_of_sep X i (by nlinarith) hsep'

/-! ### One-update retrieval (Theorem 4 / A8) and retrieval error (Theorem 5 / A9) -/

/-- Integral mean-value Jacobian `J^m(ξ, y) = ∫ t in 0..1, jacobian β X (t • ξ + (1 - t) • y)`
along the segment from `y` to `ξ` ([Ramsauer2021, Section 2, Theorem 4; Appendix A.1.5;
Appendix A.2, Lemma A32]).
Intended for `[CompleteSpace E]`; otherwise the Bochner integral defaults to `0`. -/
def meanJacobian (β : ℝ) (X : ι → E) (ξ y : E) : E →L[ℝ] E :=
  ∫ t in (0 : ℝ)..1, jacobian β X (t • ξ + (1 - t) • y)

/-- Defining formula for `meanJacobian`. -/
theorem meanJacobian_def (β : ℝ) (X : ι → E) (ξ y : E) :
    meanJacobian β X ξ y = ∫ t in (0 : ℝ)..1, jacobian β X (t • ξ + (1 - t) • y) := by
  rw [meanJacobian]

/-- Fundamental-theorem-of-calculus identity for `update β X` on a complete real inner product
space: `update β X ξ - update β X y = meanJacobian β X ξ y (ξ - y)`. -/
theorem update_sub_eq_meanJacobian [CompleteSpace E] (β : ℝ) (X : ι → E) (ξ y : E) :
    update β X ξ - update β X y = meanJacobian β X ξ y (ξ - y) := by
  let γ : ℝ → E := fun t => t • ξ + (1 - t) • y
  have hγ_cont : Continuous γ := by fun_prop
  have hJ_cont : Continuous (fun t => jacobian β X (γ t)) :=
    (continuous_jacobian β X).comp hγ_cont
  have hγ_deriv (t : ℝ) : HasDerivAt γ (ξ - y) t :=
    (((hasDerivAt_id t).smul_const ξ).fun_add
      (((hasDerivAt_id t).const_sub 1).smul_const y)).congr_deriv (by simp [sub_eq_add_neg])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc (0 : ℝ) 1) =>
      (hasFDerivAt_update β X (γ t)).comp_hasDerivAt t (hγ_deriv t))
    ((hJ_cont.clm_apply continuous_const).intervalIntegrable 0 1)
  rw [meanJacobian_def, ContinuousLinearMap.intervalIntegral_apply (hJ_cont.intervalIntegrable 0 1)]
  simpa [γ] using hftc.symm

private theorem norm_jacobian_le_on_closedBall [Nontrivial ι] {β R : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (i : ι) {z : E} (hz : z ∈ Metric.closedBall (X i) R) :
    ‖jacobian β X z‖ ≤
      2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * ((Fintype.card ι : ℝ) - 1) *
        Real.exp (-β * (patternSep X i - 2 * R * ‖X‖)) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hN1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hexp : Real.exp (-β * (patternSep X i - 2 * ‖z - X i‖ * ‖X‖)) ≤
      Real.exp (-β * (patternSep X i - 2 * R * ‖X‖)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ (norm_nonneg X)])
  have hp : 1 - ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * (patternSep X i - 2 * R * ‖X‖)) ≤
      softmax (β • fun j => ⟪X j, z⟫) i := by
    linarith [one_sub_softmax_le_of_sep hβ X i z, mul_le_mul_of_nonneg_left hexp hN1]
  exact (norm_jacobian_le_of_softmax_ge hβ X z i hp).trans_eq (by ring)

/-- **One-update retrieval** ([Ramsauer2021, Section 2, Theorem 4, Eqs. (6)–(7); Appendix A.1.6,
Theorem A8]): on a complete real inner product space `E`, for `0 ≤ β`, any fixed point `x_star` of
`update β X`, and any query `ξ`,
`‖update β X ξ - x_star‖ ≤ ‖meanJacobian β X ξ x_star‖ * ‖ξ - x_star‖` and
`‖meanJacobian β X ξ x_star‖ ≤ 2 β |ι| ‖X‖² (|ι| - 1) exp (-β (Δ_i - 2 R ‖X‖))`, where
`R = max ‖ξ - X i‖ ‖x_star - X i‖`. -/
theorem one_update_retrieval [Nontrivial ι] [CompleteSpace E] {β : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (i : ι) (ξ x_star : E) (hfix : update β X x_star = x_star) :
    ‖update β X ξ - x_star‖ ≤ ‖meanJacobian β X ξ x_star‖ * ‖ξ - x_star‖ ∧
      ‖meanJacobian β X ξ x_star‖ ≤
        2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * ((Fintype.card ι : ℝ) - 1) *
          Real.exp (-β * (patternSep X i - 2 * max ‖ξ - X i‖ ‖x_star - X i‖ * ‖X‖)) := by
  set R : ℝ := max ‖ξ - X i‖ ‖x_star - X i‖
  refine ⟨?_, ?_⟩
  · calc ‖update β X ξ - x_star‖
        = ‖meanJacobian β X ξ x_star (ξ - x_star)‖ := by
          rw [← update_sub_eq_meanJacobian, hfix]
      _ ≤ ‖meanJacobian β X ξ x_star‖ * ‖ξ - x_star‖ := (meanJacobian β X ξ x_star).le_opNorm _
  · have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖jacobian β X (t • ξ + (1 - t) • x_star)‖ ≤
          2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * ((Fintype.card ι : ℝ) - 1) *
            Real.exp (-β * (patternSep X i - 2 * R * ‖X‖)) := fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact norm_jacobian_le_on_closedBall hβ X i <|
        (convex_closedBall (X i) R)
          (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
          (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _)
          ht.1.le (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simpa [meanJacobian_def] using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Explicit separation threshold for `ε`-close one-update retrieval
([Ramsauer2021, Section 2, Theorem 4; Appendix A.1.6, Theorem A8], without assuming
`CompleteSpace E`), obtained by inverting Eqs. (6)–(7) to formalize the source's
"sufficient large `Δ_i`" clause. The hypotheses `0 < ‖X‖` and `ξ ≠ x_star` keep the `Real.log`
argument strictly positive (when `X = 0`, `update β X` is identically `0`, so
`‖update β X ξ - x_star‖ = 0 < ε` trivially). -/
theorem norm_update_sub_fixedPoint_lt [Nontrivial ι] {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (X : ι → E) (hM : 0 < ‖X‖) (i : ι) (ξ x_star : E) (hfix : update β X x_star = x_star)
    (hsep : ξ ≠ x_star →
      2 * max ‖ξ - X i‖ ‖x_star - X i‖ * ‖X‖ +
        β⁻¹ * Real.log (2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 *
          ((Fintype.card ι : ℝ) - 1) * ‖ξ - x_star‖ / ε) < patternSep X i) :
    ‖update β X ξ - x_star‖ < ε := by
  by_cases hne : ξ = x_star
  · subst hne; simpa [hfix] using hε
  · set N : ℝ := (Fintype.card ι : ℝ)
    set R : ℝ := max ‖ξ - X i‖ ‖x_star - X i‖
    have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr (Fintype.one_lt_card (α := ι))
    have hN1 : 0 < N - 1 := by linarith
    have hdist : 0 < ‖ξ - x_star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set C : ℝ := 2 * β * N * ‖X‖ ^ 2 * (N - 1) * Real.exp (-β * (patternSep X i - 2 * R * ‖X‖))
    have hmvt : ‖update β X ξ - update β X x_star‖ ≤ C * ‖ξ - x_star‖ :=
      (convex_closedBall (X i) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => (hasFDerivAt_update β X z).hasFDerivWithinAt)
        (fun _ hz => norm_jacobian_le_on_closedBall hβ.le X i hz)
        (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _)
        (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
    set A : ℝ := 2 * β * N * ‖X‖ ^ 2 * (N - 1) * ‖ξ - x_star‖
    have hA : 0 < A := by positivity
    have hmul := mul_lt_mul_of_pos_left
      (by linarith [hsep hne] : β⁻¹ * Real.log (A / ε) < patternSep X i - 2 * R * ‖X‖) hβ
    rw [mul_inv_cancel_left₀ hβ.ne'] at hmul
    have hexp_lt : Real.exp (-β * (patternSep X i - 2 * R * ‖X‖)) < (A / ε)⁻¹ := by
      rw [← Real.exp_log (div_pos hA hε), ← Real.exp_neg]
      exact Real.exp_lt_exp.mpr (by linarith)
    rw [hfix] at hmvt
    calc ‖update β X ξ - x_star‖
        ≤ A * Real.exp (-β * (patternSep X i - 2 * R * ‖X‖)) :=
          hmvt.trans_eq (by dsimp only [C, A]; ring)
      _ < A * (A / ε)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hA
      _ = ε := by field_simp [hA.ne', hε.ne']

/-- **Exponentially small retrieval error, first bound** ([Ramsauer2021, Section 2, Theorem 5,
Eq. (8); Appendix A.1.6, Theorem A9]): immediate weakening of `norm_update_sub_pattern_le` to
`max ‖ξ - X i‖ ‖x_star - X i‖`, matching the printed formula. -/
theorem norm_update_sub_pattern_le_max [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (i : ι) (ξ x_star : E) :
    ‖update β X ξ - X i‖ ≤
      2 * ((Fintype.card ι : ℝ) - 1) *
        Real.exp (-β * (patternSep X i - 2 * max ‖ξ - X i‖ ‖x_star - X i‖ * ‖X‖)) * ‖X‖ := by
  have hN1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hexp : Real.exp (-β * (patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖)) ≤
      Real.exp (-β * (patternSep X i - 2 * max ‖ξ - X i‖ ‖x_star - X i‖ * ‖X‖)) :=
    Real.exp_le_exp.mpr (by
      nlinarith [le_max_left ‖ξ - X i‖ ‖x_star - X i‖, mul_nonneg hβ (norm_nonneg X)])
  exact (norm_update_sub_pattern_le hβ X i ξ).trans (by gcongr)

/-- **Exponentially small retrieval error, second bound** ([Ramsauer2021, Section 2, Theorem 5,
Eq. (9); Appendix A.1.6, Theorem A9]): if `0 < β`, `0 < ‖X‖`, and `‖X i - ξ‖ ≤ 1 / (2 * β * ‖X‖)`,
then `‖update β X ξ - X i‖ ≤ 2 * e * (|ι| - 1) * ‖X‖ * exp (-β * Δ_i)`. -/
theorem norm_update_sub_pattern_le_exp [Nontrivial ι] {β : ℝ} (hβ : 0 < β)
    (X : ι → E) (hM : 0 < ‖X‖) (i : ι) {ξ : E}
    (hξ : ‖X i - ξ‖ ≤ 1 / (2 * β * ‖X‖)) :
    ‖update β X ξ - X i‖ ≤
      2 * Real.exp 1 * ((Fintype.card ι : ℝ) - 1) * ‖X‖ * Real.exp (-β * patternSep X i) := by
  rw [norm_sub_rev] at hξ
  have hN1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have h1 : 2 * β * ‖ξ - X i‖ * ‖X‖ ≤ 1 :=
    calc 2 * β * ‖ξ - X i‖ * ‖X‖
        ≤ 2 * β * (1 / (2 * β * ‖X‖)) * ‖X‖ := by gcongr
      _ = 1 := by field_simp [hβ.ne', hM.ne']
  have hexp : Real.exp (-β * (patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖)) ≤
      Real.exp 1 * Real.exp (-β * patternSep X i) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ‖update β X ξ - X i‖
      ≤ 2 * ((Fintype.card ι : ℝ) - 1) *
          Real.exp (-β * (patternSep X i - 2 * ‖ξ - X i‖ * ‖X‖)) * ‖X‖ :=
        norm_update_sub_pattern_le hβ.le X i ξ
    _ ≤ 2 * ((Fintype.card ι : ℝ) - 1) *
          (Real.exp 1 * Real.exp (-β * patternSep X i)) * ‖X‖ := by gcongr
    _ = 2 * Real.exp 1 * ((Fintype.card ι : ℝ) - 1) * ‖X‖ * Real.exp (-β * patternSep X i) := by
        ring

/-- Fixed-point offset form of [Ramsauer2021, Section 2, Theorem 5, Eq. (9); Appendix A.1.6,
Theorem A9] (matching the printed left-hand side `‖x_i - x_i*‖`). -/
theorem norm_sub_fixedPoint_le_exp [Nontrivial ι] {β : ℝ} (hβ : 0 < β)
    (X : ι → E) (hM : 0 < ‖X‖) (i : ι) {x_star : E}
    (hfix : update β X x_star = x_star) (hx : ‖X i - x_star‖ ≤ 1 / (2 * β * ‖X‖)) :
    ‖X i - x_star‖ ≤
      2 * Real.exp 1 * ((Fintype.card ι : ℝ) - 1) * ‖X‖ * Real.exp (-β * patternSep X i) := by
  simpa only [hfix, norm_sub_rev] using norm_update_sub_pattern_le_exp hβ X hM i hx

end Separation

/-! ### Storage, one-update retrieval, and falsification witnesses -/

/-- Non-vacuity witness for `isPatternStored_of_master` and `norm_update_sub_fixedPoint_lt`: for
`X = ![1, -1]` in `ℝ`, both patterns are stored in `patternBall 8 X` at `β = 8`, and one update
maps `ξ = 3 / 4` (at distance `> 1 / 16` from `x_star`) to within `< 1 / 16` of `x_star`. -/
private example :
    let X : Fin 2 → ℝ := ![1, -1]
    (∀ i : Fin 2, IsPatternStored 8 X (patternBall 8 X) i) ∧
      (∃ x_star ∈ patternBall 8 X 0, update 8 X x_star = x_star ∧
        (1 / 16 : ℝ) < ‖(3 / 4 : ℝ) - x_star‖ ∧
        ‖update 8 X (3 / 4 : ℝ) - x_star‖ < 1 / 16) := by
  intro X
  have hX : ‖X‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) ?_
    · fin_cases i <;> simp [X]
    · simpa [X] using norm_le_pi_norm X 0
  have hsep (i : Fin 2) : (2 : ℝ) ≤ patternSep X i := (le_patternSep_iff X i 2).mpr fun j hji => by
    fin_cases i <;> fin_cases j <;> simp_all [X] <;> norm_num
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hstored (i : Fin 2) : IsPatternStored 8 X (patternBall 8 X) i := by
    refine isPatternStored_of_master X i (by rw [hX, Fintype.card_fin]; norm_num) ?_
    have hlog64 : Real.log (64 : ℝ) ≤ 6 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith
    rw [hX, Fintype.card_fin]
    norm_num
    linarith [hsep i]
  refine ⟨hstored, ?_⟩
  obtain ⟨_, x_star, hx_mem, hfix, _, _, _⟩ := isPatternStored_iff.mp (hstored 0)
  have hx_dist : |x_star - 1| ≤ 1 / 16 := by
    have h := mem_patternBall_iff.mp hx_mem
    rw [hX, Fintype.card_fin, Real.norm_eq_abs] at h
    simpa [X] using h.trans_eq (by norm_num)
  have hξ_lo : (3 / 16 : ℝ) ≤ ‖(3 / 4 : ℝ) - x_star‖ := by
    rw [Real.norm_eq_abs]
    linarith [(abs_le.mp hx_dist).1, neg_le_abs ((3 / 4 : ℝ) - x_star)]
  have hξ_hi : ‖(3 / 4 : ℝ) - x_star‖ ≤ 5 / 16 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(abs_le.mp hx_dist).2], by linarith [(abs_le.mp hx_dist).1]⟩
  refine ⟨x_star, hx_mem, hfix, by linarith,
    norm_update_sub_fixedPoint_lt (by norm_num) (by norm_num) X (by linarith) 0
      (3 / 4) x_star hfix fun _ => ?_⟩
  have hR : max ‖(3 / 4 : ℝ) - X 0‖ ‖x_star - X 0‖ ≤ 1 / 4 := by
    refine max_le (by norm_num [X]) ?_
    simpa [X, Real.norm_eq_abs] using hx_dist.trans (by norm_num)
  have hlog_arg : Real.log (2 * 8 * (Fintype.card (Fin 2) : ℝ) * ‖X‖ ^ 2 *
      ((Fintype.card (Fin 2) : ℝ) - 1) * ‖(3 / 4 : ℝ) - x_star‖ / (1 / 16)) ≤ 8 := by
    rw [hX, Fintype.card_fin]
    calc Real.log (2 * 8 * (2 : ℝ) * 1 ^ 2 * ((2 : ℝ) - 1) *
            ‖(3 / 4 : ℝ) - x_star‖ / (1 / 16))
        ≤ Real.log ((2 : ℝ) ^ 8) := Real.log_le_log (by linarith) (by linarith)
      _ = 8 * Real.log 2 := by rw [Real.log_pow, Nat.cast_ofNat]
      _ ≤ 8 := by linarith
  rw [hX] at hlog_arg ⊢
  linarith [hsep 0]

/-- Falsification witness for `IsPatternStored`: at `β = 1 / 2`, `X = ![1, -1]` has a unique
global fixed point, so no family of sets stores both pattern indices. -/
private example :
    let X : Fin 2 → ℝ := ![1, -1]
    ∀ S : Fin 2 → Set ℝ,
      ¬ (IsPatternStored (1 / 2) X S 0 ∧ IsPatternStored (1 / 2) X S 1) := by
  intro X S ⟨h0, h1⟩
  obtain ⟨_, x₀, hx₀, hf₀, _, _, hdisj⟩ := isPatternStored_iff.mp h0
  obtain ⟨_, x₁, hx₁, hf₁, _, _, _⟩ := isPatternStored_iff.mp h1
  have hcon := contractingWith_update_of_center (β := 1 / 2) (R := 1) (by norm_num)
    (by norm_num) X 0 fun k => by fin_cases k <;> simp [X]
  exact Set.disjoint_left.mp (hdisj 1 (by decide)) hx₀ (hcon.fixedPoint_unique' hf₀ hf₁ ▸ hx₁)

end Cslib.MachineLearning.Hopfield.Modern
