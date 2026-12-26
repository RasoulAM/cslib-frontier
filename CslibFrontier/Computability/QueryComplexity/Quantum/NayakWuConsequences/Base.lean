/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
import CslibFrontier.Foundations.Quantum.Measurement.ReadoutOverlap

/-!
# Problem definitions and two-value simulation bridge for Nayak–Wu lower bounds

This module defines the `δ`-approximate median and `Δ`-approximate `k`-th smallest predicates
(`Cslib.Quantum.IsApproxMedian`, `Cslib.Quantum.IsKthSmallest`,
`Cslib.Quantum.IsApproxKthSmallest`, `Cslib.Quantum.IsApproxKthSmallestRelaxed`) together with the
shared value-to-bit-query separation bridge (`Cslib.Quantum.measureProb_sim_sep`,
`Cslib.Quantum.index_to_value_bound_of_twoValues`,
`Cslib.Quantum.perm_index_to_value_bound_of_twoValues`) used by the `k`-th smallest and median
lower bounds in `CslibFrontier/Computability/QueryComplexity/Quantum/NayakWuConsequences.lean`,
without depending on `AmbainisAdversary.WeightLayers`.

## Main definitions

* `Cslib.Quantum.IsApproxMedian`: `δ`-approximate median predicate on `ι → α`.
* `Cslib.Quantum.IsKthSmallest`: `j`-th smallest element predicate on `ι → α`.
* `Cslib.Quantum.IsApproxKthSmallest`, `Cslib.Quantum.IsApproxKthSmallestRelaxed`: strict and
  relaxed `Δ`-approximate `k`-th smallest predicates on `ι → α`.
* `Cslib.Quantum.embedSeq`: embeds `BitString n` into `{a₀, a₁}`-valued sequences `ι → α`.

## Main results

* `Cslib.Quantum.IsApproxMedian.mono`: monotonicity of `IsApproxMedian` in the tolerance `δ`.
* `Cslib.Quantum.IsApproxKthSmallest.relaxed`: `IsApproxKthSmallest` implies
  `IsApproxKthSmallestRelaxed`.
* `Cslib.Quantum.le_measureProb_of_le_measureOut`: transfers `measureOut` lower bounds to
  `measureProb`.
* `Cslib.Quantum.le_eighteen_mul_of_one_sub_mul_le`, `Cslib.Quantum.approx_scale_le`: bounded-error
  and approximation-gap scaling inequalities.
* `Cslib.Quantum.measureProb_sim_sep`, `Cslib.Quantum.le_of_card_embedSeq_lt`,
  `Cslib.Quantum.lt_of_card_lt_embedSeq`: separates `{a₀, a₁}`-valued instances via Boolean
  phase-oracle simulations.
* `Cslib.Quantum.index_to_value_bound_of_twoValues`,
  `Cslib.Quantum.perm_index_to_value_bound_of_twoValues`,
  `Cslib.Quantum.index_to_bool_value_bound_of_sim`: lifts value-returning lower bounds to
  index-returning algorithms with one extra query.

## References

* [A. Nayak, F. Wu, *The quantum query complexity of approximating the median and related
  statistics*][NayakWu1999], Theorem 1.5, Corollary 1.6, Theorem 1.11 (arXiv:quant-ph/9804066v2).
-/

public section

namespace Cslib.Quantum

open Finset BitString

/-! ### Problem definitions -/

section ProblemDefs

variable {ι α : Type*} [Fintype ι] [LinearOrder α]

/-- `y` is a **`δ`-approximate median** of `X : ι → α` ([NayakWu1999], Problem 1) when fewer
than `(1 + δ) |ι| / 2` entries are strictly smaller than `y` and fewer than `(1 + δ) |ι| / 2`
entries are strictly larger than `y`. -/
@[expose] def IsApproxMedian (X : ι → α) (δ : ℝ) (y : α) : Prop :=
  (#{i | X i < y} : ℝ) < (1 + δ) * Fintype.card ι / 2 ∧
    (#{i | y < X i} : ℝ) < (1 + δ) * Fintype.card ι / 2

/-- Monotonicity of `IsApproxMedian` in the tolerance `δ`. -/
theorem IsApproxMedian.mono {X : ι → α} {δ₁ δ₂ : ℝ} {y : α} (h : δ₁ ≤ δ₂)
    (hm : IsApproxMedian X δ₁ y) : IsApproxMedian X δ₂ y :=
  ⟨hm.1.trans_le (by gcongr), hm.2.trans_le (by gcongr)⟩

/-- `y` is a **`j`-th smallest element** (`1`-indexed) of `X : ι → α`: at most `j - 1` entries are
strictly less than `y`, and at least `j` entries are at most `y`. -/
@[expose] def IsKthSmallest (X : ι → α) (j : ℕ) (y : α) : Prop :=
  #{i | X i < y} < j ∧ j ≤ #{i | X i ≤ y}

/-- `y` is a **`Δ`-approximate `k`-th smallest element** of `X : ι → α` ([NayakWu1999],
Problem 2): `y` is a `j`-th smallest element of `X` for some `1 ≤ j ≤ |ι|` with
`k - Δ < j < k + Δ`. -/
@[expose] def IsApproxKthSmallest (X : ι → α) (k : ℕ) (Δ : ℝ) (y : α) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ Fintype.card ι ∧ (k : ℝ) - Δ < j ∧ (j : ℝ) < k + Δ ∧
    IsKthSmallest X j y

/-- Relaxed `Δ`-approximate `k`-th smallest condition not requiring `y` to appear in `X`: `y`
still lies between the minimum and maximum of `X` and satisfies the rank bounds implied by
`IsApproxKthSmallest`. -/
@[expose] def IsApproxKthSmallestRelaxed (X : ι → α) (k : ℕ) (Δ : ℝ) (y : α) : Prop :=
  #{i | X i < y} < Fintype.card ι ∧ #{i | y < X i} < Fintype.card ι ∧
    (#{i | X i < y} : ℝ) + 1 < k + Δ ∧ (#{i | y < X i} : ℝ) < Fintype.card ι - k + Δ

/-- Every `Δ`-approximate `k`-th smallest element satisfies the relaxed rank condition. -/
theorem IsApproxKthSmallest.relaxed {X : ι → α} {k : ℕ} {Δ : ℝ} {y : α}
    (h : IsApproxKthSmallest X k Δ y) : IsApproxKthSmallestRelaxed X k Δ y := by
  obtain ⟨j, hj1, hjn, hkd, hjk, hlt, hle⟩ := h
  have hpart : #{i | y < X i} + #{i | X i ≤ y} = Fintype.card ι := by
    simpa only [not_lt, card_univ] using
      card_filter_add_card_filter_not (s := univ) (fun i => y < X i)
  have hj_lo : (#{i | X i < y} : ℝ) + 1 ≤ j := mod_cast Nat.succ_le_of_lt hlt
  have hj_hi : (#{i | y < X i} : ℝ) + j ≤ Fintype.card ι := mod_cast (by omega)
  exact ⟨lt_of_lt_of_le hlt hjn, by omega, by linarith, by linarith⟩

/-- Converts an `ENNReal` lower bound on `(measureOut ψ hψ out).toOuterMeasure {b | P b}` into a
`measureProb` lower bound on `univ.filter fun y => P (out y)`. -/
theorem le_measureProb_of_le_measureOut {γ β : Type*} [Fintype γ] (ψ : EuclideanSpace ℂ γ)
    (hψ : ‖ψ‖ = 1) (out : γ → β) (P : β → Prop) {p : ℝ}
    (hp : ENNReal.ofReal p ≤ (measureOut ψ hψ out).toOuterMeasure {b | P b}) :
    p ≤ (open Classical in measureProb ψ (univ.filter fun y => P (out y))) := by
  classical
  rw [measureOut_toOuterMeasure_apply] at hp
  exact (ENNReal.ofReal_le_ofReal_iff (measureProb_nonneg _ _)).mp hp

end ProblemDefs

/-! ### Algebraic and error-1/3 helpers -/

section Helpers

/-- Converts a `(1 - 2√((1/3)(2/3))) * X ≤ B` lower bound at bounded error `ε = 1/3` into
`X ≤ 18 * B`. -/
theorem le_eighteen_mul_of_one_sub_mul_le {X B : ℝ} (hX : 0 ≤ X)
    (h : (1 - 2 * √((1 / 3 : ℝ) * (1 - 1 / 3))) * X ≤ B) : X ≤ 18 * B := by
  linarith [mul_le_mul_of_nonneg_right one_eighteenth_le_one_sub_two_mul_sqrt hX]

/-- Division-free scaling from an integer gap `d ≤ 4 * Δ` to a real gap `Δ > 0`. -/
theorem approx_scale_le {F n m Δ d B : ℝ}
    (hF : 0 ≤ F) (hn : 0 ≤ n) (hΔ : 0 < Δ) (hd : 0 < d) (hd_le : d ≤ 4 * Δ)
    (hcore : F * (√(n * d) + √m) ≤ B * d) :
    F * (√(n / Δ) + √m / Δ) ≤ 4 * B := by
  have hdiv : d / Δ ≤ 4 := (div_le_iff₀ hΔ).2 (by linarith)
  have h1 : d * √(n / Δ) ≤ 2 * √(n * d) :=
    calc d * √(n / Δ) = √(d ^ 2 * (n / Δ)) := by
          rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
      _ ≤ √(2 ^ 2 * (n * d)) := Real.sqrt_le_sqrt (by
          have heq : d ^ 2 * (n / Δ) = n * d * (d / Δ) := by ring
          linarith [heq, mul_le_mul_of_nonneg_left hdiv (mul_nonneg hn hd.le)])
      _ = 2 * √(n * d) := by rw [Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq two_pos.le]
  have h2 : d * (√m / Δ) ≤ √m * 4 :=
    mul_div_left_comm d (√m) Δ ▸ mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg m)
  refine le_of_mul_le_mul_left ?_ hd
  nlinarith [Real.sqrt_nonneg (n * d)]

end Helpers

/-! ### Shared Boolean-simulation adversary bridge -/

section TwoValueSimBridge

/-- Embeds a Boolean string `b : BitString n` into `{a₀, a₁}`-valued inputs `ι → α` along an
equivalence `e : ι ≃ Fin n`. -/
@[expose] def embedSeq {ι α : Type*} {n : ℕ} (e : ι ≃ Fin n) (a₀ a₁ : α)
    (b : BitString n) : ι → α :=
  fun i => if b (e i) then a₁ else a₀

private theorem card_filter_embedSeq_lt {ι α : Type*} [Fintype ι] [LinearOrder α]
    {n : ℕ} (e : ι ≃ Fin n) {a₀ a₁ : α} (b : BitString n) (y : α) (hy : a₀ < y) :
    n - weight b ≤ #{i : ι | embedSeq e a₀ a₁ b i < y} := by
  have hnot := weight_not b
  simp only [Fintype.card_fin] at hnot
  have hcard : #{i : ι | b (e i) = false} = n - weight b := by
    rw [← hnot, weight]
    exact card_equiv e fun i => by cases hb : b (e i) <;> simp [hb]
  exact hcard ▸ card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ i, by simp [embedSeq, (mem_filter.mp hi).2, hy]⟩

private theorem card_filter_embedSeq_gt {ι α : Type*} [Fintype ι] [LinearOrder α]
    {n : ℕ} (e : ι ≃ Fin n) {a₀ a₁ : α} (ha : a₀ < a₁) (b : BitString n) (y : α)
    (hy : y ≤ a₀) :
    weight b ≤ #{i : ι | y < embedSeq e a₀ a₁ b i} := by
  rw [weight]
  exact (card_equiv (s := univ.filter fun i => b (e i) = true)
    (t := univ.filter fun i => b i = true) e fun _ => by simp).symm.trans_le
    (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i,
      by simp [embedSeq, (mem_filter.mp hi).2, lt_of_le_of_lt hy ha]⟩)

private theorem measureProb_le_of_sep {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) (P : (ι → α) → α → Prop) [∀ X, DecidablePred (P X)]
    {a₀ : α} {ε : ℝ} {X : ι → α}
    (hgood : 1 - ε ≤ measureProb (runValue step U ψ₀ X T) (univ.filter fun p => P X (out p))) :
    ((∀ y, P X y → y ≤ a₀) →
      1 - ε ≤ measureProb (runValue step U ψ₀ X T) (univ.filter fun p => out p ≤ a₀)) ∧
    ((∀ y, P X y → a₀ < y) →
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => out p ≤ a₀) ≤ ε) := by
  classical
  refine ⟨fun hle => hgood.trans (measureProb_mono _ fun p hp =>
      mem_filter.mpr ⟨mem_univ p, hle _ (mem_filter.mp hp).2⟩), fun hgt => ?_⟩
  have hsub : univ.filter (fun p => out p ≤ a₀) ⊆ (univ.filter fun p => P X (out p))ᶜ :=
    fun p hp => mem_compl.mpr fun hp' =>
      (mem_filter.mp hp).2.not_gt (hgt _ (mem_filter.mp hp').2)
  have hmono := measureProb_mono (runValue step U ψ₀ X T) hsub
  rw [measureProb_compl, norm_runValue, hψ₀, one_pow] at hmono
  linarith

/-- Transfers two-valued acceptance and rejection guarantees on weights `t₁` and `t₂` across a
Boolean phase-oracle simulation `Vsim` of a value-query algorithm `U`. -/
theorem measureProb_sim_sep {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [LinearOrder α] {n : ℕ} (e : ι ≃ Fin n)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) (P : (ι → α) → α → Prop) [∀ X, DecidablePred (P X)]
    {a₀ a₁ : α} {ε : ℝ}
    (Vsim : ℕ → State n (V × W) →ₗᵢ[ℂ] State n (V × W)) (φ₀ : State n (V × W)) (T_bool : ℕ)
    (hsim : ∀ (b : BitString n) (S : Finset (ι × V × W)),
      measureProb (run Vsim φ₀ b T_bool) (S.map (embedOutcome e)) =
        measureProb (runValue step U ψ₀ (embedSeq e a₀ a₁ b) T) S)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => P X (out p)))
    {t₁ t₂ : ℕ}
    (h1 : ∀ b : BitString n, weight b = t₁ → ∀ y, P (embedSeq e a₀ a₁ b) y → y ≤ a₀)
    (h2 : ∀ b : BitString n, weight b = t₂ → ∀ y, P (embedSeq e a₀ a₁ b) y → a₀ < y) :
    (∀ b : BitString n, weight b = t₁ → 1 - ε ≤
      measureProb (run Vsim φ₀ b T_bool) ((univ.filter fun p => out p ≤ a₀).map (embedOutcome e))) ∧
    (∀ b : BitString n, weight b = t₂ →
      measureProb (run Vsim φ₀ b T_bool) ((univ.filter fun p => out p ≤ a₀).map (embedOutcome e)) ≤
        ε) := by
  have hX (b : BitString n) (i : ι) : embedSeq e a₀ a₁ b i = a₀ ∨ embedSeq e a₀ a₁ b i = a₁ := by
    by_cases hbi : b (e i) <;> simp [embedSeq, hbi]
  exact ⟨fun b hb => ((measureProb_le_of_sep step U hψ₀ T out P (hgood _ (hX b))).1
      (h1 b hb)).trans_eq (hsim b _).symm,
    fun b hb => (hsim b _).trans_le
      ((measureProb_le_of_sep step U hψ₀ T out P (hgood _ (hX b))).2 (h2 b hb))⟩

/-- Deduces `y ≤ a₀` when fewer than `n - weight b` coordinates of `embedSeq e a₀ a₁ b` lie
strictly below `y`. -/
theorem le_of_card_embedSeq_lt {ι α : Type*} [Fintype ι] [LinearOrder α]
    {n : ℕ} (e : ι ≃ Fin n) (a₀ a₁ : α) (b : BitString n) {y : α}
    (hlt : (#{i : ι | embedSeq e a₀ a₁ b i < y} : ℝ) < (n : ℝ) - weight b) :
    y ≤ a₀ :=
  le_of_not_gt fun hnot => by
    have hcard : ((n - weight b : ℕ) : ℝ) ≤ #{i : ι | embedSeq e a₀ a₁ b i < y} :=
      mod_cast card_filter_embedSeq_lt e b y hnot
    linarith [Nat.cast_sub (R := ℝ) (weight_le_length b)]

/-- Deduces `a₀ < y` when fewer than `weight b` coordinates of `embedSeq e a₀ a₁ b` lie strictly
above `y`. -/
theorem lt_of_card_lt_embedSeq {ι α : Type*} [Fintype ι] [LinearOrder α]
    {n : ℕ} (e : ι ≃ Fin n) {a₀ a₁ : α} (ha : a₀ < a₁) (b : BitString n) {y : α}
    (hlt : (#{i : ι | y < embedSeq e a₀ a₁ b i} : ℝ) < weight b) :
    a₀ < y :=
  lt_of_not_ge fun hnot =>
    (hlt.trans_le (mod_cast card_filter_embedSeq_gt e ha b y hnot)).false

/-- Lifts a two-valued `(T + 1)`-query value-returning lower bound to a `T`-query index-returning
algorithm via `Cslib.Quantum.exists_sim_index_to_value`. -/
theorem index_to_value_bound_of_twoValues {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (v₀ : V) (read : V → α) (a₀ a₁ : α)
    (hread₀ : measureProb (step a₀ (ket v₀)) (univ.filter fun v => read v = a₀) = 1)
    (hread₁ : measureProb (step a₁ (ket v₀)) (univ.filter fun v => read v = a₁) = 1)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (idx : ι × V × W → ι) (P : (ι → α) → α → Prop)
    [∀ X, DecidablePred (P X)] {ε L C : ℝ}
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => P X (X (idx p))))
    (htwo : ∀ (U' : ℕ → ValueState ι V (Bool × V × W × ι) →ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι))
      {ψ₀' : ValueState ι V (Bool × V × W × ι)}, ‖ψ₀'‖ = 1 →
      ∀ out' : ι × V × Bool × V × W × ι → α,
        (∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤
          measureProb (runValue step U' ψ₀' X (T + 1))
            (univ.filter fun q => P X (out' q))) →
        L ≤ C * ((T + 1 : ℕ) : ℝ)) :
    L ≤ C * ((T : ℝ) + 1) := by
  obtain ⟨U', ψ₀', out', hnorm, hsim⟩ := exists_sim_index_to_value step v₀ read U ψ₀ T idx
  simpa only [Nat.cast_add, Nat.cast_one] using htwo U' (hnorm.trans hψ₀) out' fun X hX =>
    (hgood X hX).trans_eq
      (hsim X (fun i => by
        rcases hX i with hi | hi
        · rw [hi]
          convert hread₀
        · rw [hi]
          convert hread₁) (P X)).symm

/-- Lifts a two-valued `(T + 1)`-query permutation-oracle value-returning lower bound to a `T`-query
index-returning algorithm via `Cslib.Quantum.exists_sim_index_to_value_perm`. -/
theorem perm_index_to_value_bound_of_twoValues {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (π : α → Equiv.Perm V) (v₀ : V) (a₀ a₁ : α) (hne : π a₀ v₀ ≠ π a₁ v₀)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (idx : ι × V × W → ι) (P : (ι → α) → α → Prop)
    [∀ X, DecidablePred (P X)] {ε L C : ℝ}
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤
      measureProb (runValue (permStep π) U ψ₀ X T) (univ.filter fun p => P X (X (idx p))))
    (htwo : ∀ (U' : ℕ → ValueState ι V (Bool × V × W × ι) →ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι))
      {ψ₀' : ValueState ι V (Bool × V × W × ι)}, ‖ψ₀'‖ = 1 →
      ∀ out' : ι × V × Bool × V × W × ι → α,
        (∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤
          measureProb (runValue (permStep π) U' ψ₀' X (T + 1))
            (univ.filter fun q => P X (out' q))) →
        L ≤ C * ((T + 1 : ℕ) : ℝ)) :
    L ≤ C * ((T : ℝ) + 1) := by
  obtain ⟨U', ψ₀', out', hnorm, hsim⟩ := exists_sim_index_to_value_perm π v₀ a₀ a₁ hne U ψ₀ T idx
  simpa only [Nat.cast_add, Nat.cast_one] using htwo U' (hnorm.trans hψ₀) out' fun X hX =>
    (hgood X hX).trans_eq (hsim X hX (P X)).symm

/-- Lifts a `(T_bool + 1)`-query Boolean XOR permutation-oracle value-returning lower bound to a
`T`-query index-returning value-query algorithm via a `T_bool`-query Boolean phase-oracle
simulation `(Vsim, φ₀)`, conjugating phase queries by `Cslib.Quantum.hadCtrl` and appending one
query via `Cslib.Quantum.exists_sim_index_to_value_perm`. Unlike
`index_to_value_bound_of_twoValues`, this imposes no computational-basis readout hypothesis on
`step`. -/
theorem index_to_bool_value_bound_of_sim {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] {n : ℕ} (e : ι ≃ Fin n)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (a₀ a₁ : α)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (T : ℕ) (idx : ι × V × W → ι)
    (Vsim : ℕ → State n (V × W) →ₗᵢ[ℂ] State n (V × W))
    (φ₀ : State n (V × W)) (T_bool : ℕ) (hφ₀ : ‖φ₀‖ = 1)
    (hsim : ∀ (b : BitString n) (S : Finset (ι × V × W)),
      measureProb (run Vsim φ₀ b T_bool) (S.map (embedOutcome e)) =
        measureProb (runValue step U ψ₀ (embedSeq e a₀ a₁ b) T) S)
    (P : (ι → α) → α → Prop) [∀ X, DecidablePred (P X)]
    (Q : BitString n → Bool → Prop) [∀ b, DecidablePred (Q b)]
    (hPQ : ∀ (b : BitString n) (y : Bool),
      P (embedSeq e a₀ a₁ b) (if y then a₁ else a₀) → Q b y)
    {ε : ℝ} {L : Prop}
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => P X (X (idx p))))
    (hbool : ∀ (π : Bool → Equiv.Perm Bool),
      (∀ φ, ((permStep π false).symm.trans (permStep π true))
        (((permStep π false).symm.trans (permStep π true)) φ) = φ) →
      ∀ (U' : ℕ → ValueState (Fin n) Bool (Bool × Bool × (V × W) × Fin n) →ₗᵢ[ℂ]
          ValueState (Fin n) Bool (Bool × Bool × (V × W) × Fin n))
        {ψ₀' : ValueState (Fin n) Bool (Bool × Bool × (V × W) × Fin n)},
        ‖ψ₀'‖ = 1 →
        ∀ out' : Fin n × Bool × Bool × Bool × (V × W) × Fin n → Bool,
          (∀ b : BitString n, 1 - ε ≤
            measureProb (runValue (permStep π) U' ψ₀' b (T_bool + 1))
              (univ.filter fun q => Q b (out' q))) → L) :
    L := by
  let xorPerm : Bool → Equiv.Perm Bool := fun b =>
    if b then Equiv.swap false true else Equiv.refl Bool
  have hhad (ψ : State n (V × W)) : hadCtrl (hadCtrl ψ) = ψ := by
    have hp : phaseOracle (fun _ : Fin n => false) (hadCtrl ψ) = hadCtrl ψ :=
      PiLp.ext fun ⟨_, _, _⟩ => by simp
    have h0 := hp ▸ hadCtrl_phaseOracle_hadCtrl_eq_permute (fun _ : Fin n => false) ψ
    exact PiLp.ext fun ⟨i, c, vw⟩ => by
      simpa [permute_apply, bitFlip_apply] using congrArg (fun u => u.ofLp (i, c, vw)) h0
  have horacle (b : BitString n) (ψ : State n (V × W)) :
      valueOracle (permStep xorPerm) b ψ = permute (bitFlip b) ψ := by
    ext ⟨i, c, vw⟩
    cases hb : b i <;> cases c <;> simp [valueOracle_apply, permStep_apply, xorPerm, hb]
  let Uxor (t : ℕ) : ValueState (Fin n) Bool (V × W) →ₗᵢ[ℂ] ValueState (Fin n) Bool (V × W) :=
    (if t = T_bool then LinearIsometry.id else hadCtrl).comp
      ((Vsim t).comp (if t = 0 then LinearIsometry.id else hadCtrl))
  have hrun (b : BitString n) (t : ℕ) (ht : t ≤ T_bool) :
      runValue (permStep xorPerm) Uxor φ₀ b t =
        (if t = T_bool then LinearIsometry.id else hadCtrl) (run Vsim φ₀ b t) := by
    induction t with
    | zero => simp [runValue, run, Uxor]
    | succ t ih =>
      have htne : t ≠ T_bool := by omega
      rw [runValue, ih (by omega)]
      simp only [htne, ite_false, horacle, ← hadCtrl_phaseOracle_hadCtrl_eq_permute, hhad]
      simp [Uxor, hhad, run]
  let idx' : Fin n × Bool × (V × W) → Fin n := fun (j, _, vw) => e (idx (e.symm j, vw))
  obtain ⟨U', ψ₀', out', hnorm', hsim'⟩ :=
    exists_sim_index_to_value_perm xorPerm false false true (by decide) Uxor φ₀ T_bool idx'
  have hinv (φ : EuclideanSpace ℂ Bool) :
      ((permStep xorPerm false).symm.trans (permStep xorPerm true))
        (((permStep xorPerm false).symm.trans (permStep xorPerm true)) φ) = φ := by
    ext c
    cases c <;> simp [permStep, xorPerm]
  refine hbool xorPerm hinv U' (hnorm'.trans hφ₀) out' fun b => ?_
  rw [hsim' b (fun i => by cases b i <;> simp) (Q b), hrun b T_bool le_rfl]
  simp only [ite_true, LinearIsometry.id_apply]
  refine (hgood (embedSeq e a₀ a₁ b) fun i => by
    cases hbi : b (e i) <;> simp [embedSeq, hbi]).trans ?_
  rw [← hsim b _]
  refine measureProb_mono _ fun q hq => ?_
  rcases mem_map.mp hq with ⟨⟨i, v, w⟩, hp, rfl⟩
  refine mem_filter.mpr ⟨mem_univ _, hPQ b (b (idx' (embedOutcome e (i, v, w)))) ?_⟩
  simpa only [embedOutcome_apply, idx', Equiv.symm_apply_apply, embedSeq] using
    (mem_filter.mp hp).2

end TwoValueSimBridge

end Cslib.Quantum
