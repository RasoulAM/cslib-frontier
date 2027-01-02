/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith

/-!
# Scalar-Parameterized Finite Discrete Probability Distributions

Defines `Cslib.Probability.FinDist R α`, a finite discrete probability distribution on a finite
type `α` with point masses valued in an ordered scalar type `R` (such as `ℚ` or `ℝ`). Storing
weights directly in `R` avoids `ENNReal`/measure coercions when finite sums, exact rational
identities, Markov bounds, or total-variation calculations operate algebraically over `ℚ` or `ℝ`,
while `FinDist.toPMF`, `FinDist.ofPMF`, and `FinDist.toReal` provide a faithful bridge to
`Cslib.Probability.PMF` and its statistical-distance metric.

## Main definitions

* `Cslib.Probability.FinDist`: finite probability distribution on `α` with masses in `R`.
* `Cslib.Probability.FinDist.expect`, `Cslib.Probability.FinDist.variance`,
  `Cslib.Probability.FinDist.prob`,
  `Cslib.Probability.FinDist.probBool`, `Cslib.Probability.FinDist.agreeProb`,
  `Cslib.Probability.FinDist.cov`: expectation, variance, event probability, Boolean
  acceptance/agreement probabilities, and Boolean covariance.
* `Cslib.Probability.FinDist.point`, `Cslib.Probability.FinDist.uniform`,
  `Cslib.Probability.FinDist.map`, `Cslib.Probability.FinDist.prod`,
  `Cslib.Probability.FinDist.pi`, `Cslib.Probability.FinDist.bind`,
  `Cslib.Probability.FinDist.mix`: standard finite distribution constructors.
* `Cslib.Probability.FinDist.tvDist`: total variation distance `(∑ x, |D₁.pmf x - D₂.pmf x|) / 2`.
* `Cslib.Probability.FinDist.toReal`, `Cslib.Probability.FinDist.toPMF`,
  `Cslib.Probability.FinDist.ofPMF`: scalar inclusion `ℚ → ℝ` and bijection with `PMF α`.

## Main results

* `Cslib.Probability.FinDist.variance_eq_expect_sq_sub_sq`,
  `Cslib.Probability.FinDist.sq_expect_le_expect_sq`: variance expansion and quadratic Jensen
  inequality `E_D[g]² ≤ E_D[g²]`.
* `Cslib.Probability.FinDist.prob_exists_finset_le`, `Cslib.Probability.FinDist.prob_exists_le`:
  finite union bounds.
* `Cslib.Probability.FinDist.markov`, `Cslib.Probability.FinDist.markov_le`,
  `Cslib.Probability.FinDist.markov_strict`: Markov's inequality in division-free, ratio, and
  strict forms.
* `Cslib.Probability.FinDist.prob_prod_le_of_good`,
  `Cslib.Probability.FinDist.prob_pi_le_of_update`: conditioning bounds for binary and indexed
  independent products.
* `Cslib.Probability.FinDist.tvDist_triangle`, `Cslib.Probability.FinDist.tvDist_bind_le`,
  `Cslib.Probability.FinDist.tvDist_map_le`: metric properties and data-processing inequality for
  total variation distance.
* `Cslib.Probability.FinDist.abs_expect_sub_le`, `Cslib.Probability.FinDist.abs_prob_sub_le`:
  sharp range-oscillation bound `|E_{D₁}[g] - E_{D₂}[g]| ≤ (b - a) * tvDist D₁ D₂` and event
  probability gap bound.
* `Cslib.Probability.FinDist.dist_toPMF`: `FinDist.toPMF` is an isometry onto
  `Cslib.Probability.PMF`'s statistical-distance metric.
-/

public section

open scoped BigOperators

namespace Cslib.Probability

/-- A finite discrete probability distribution on a finite type `α` taking scalar weights in `R`. -/
@[ext]
structure FinDist (R : Type*) (α : Type*) [AddCommMonoid R] [One R] [LE R] [Fintype α] where
  /-- Probability mass assigned to each outcome. -/
  pmf : α → R
  /-- Every outcome has nonnegative mass. -/
  nonneg : ∀ x, 0 ≤ pmf x
  /-- Total probability mass equals `1`. -/
  sum_eq_one : ∑ x, pmf x = 1

namespace FinDist

/-! ### Basic bounds -/

/-- Every outcome has probability mass at most `1`. -/
theorem pmf_le_one {R α : Type*} [AddCommMonoid R] [One R] [PartialOrder R] [IsOrderedAddMonoid R]
    [Fintype α] (D : FinDist R α) (x : α) : D.pmf x ≤ 1 :=
  (Finset.single_le_sum (fun y _ => D.nonneg y) (Finset.mem_univ x)).trans_eq D.sum_eq_one

/-- Any distribution over a scalar type with `1 ≠ 0` has a nonempty sample space. -/
theorem nonempty {R α : Type*} [AddCommMonoid R] [One R] [LE R] [NeZero (1 : R)] [Fintype α]
    (D : FinDist R α) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := D.sum_eq_one
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact NeZero.ne (1 : R) h1.symm

/-! ### Expectation -/

/-- Expectation `∑ x, D.pmf x * g x` of an `R`-valued observable under `D`. -/
@[expose] def expect {R α : Type*} [AddCommMonoid R] [One R] [LE R] [Mul R] [Fintype α]
    (D : FinDist R α) (g : α → R) : R :=
  ∑ x, D.pmf x * g x

theorem expect_congr {R α : Type*} [AddCommMonoid R] [One R] [LE R] [Mul R] [Fintype α]
    (D : FinDist R α) {g₁ g₂ : α → R} (h : ∀ x, g₁ x = g₂ x) :
    D.expect g₁ = D.expect g₂ :=
  Finset.sum_congr rfl fun x _ => by rw [h x]

section ExpectSemiring

variable {R α : Type*} [Semiring R] [LE R] [Fintype α]

theorem expect_const (D : FinDist R α) (c : R) : D.expect (fun _ => c) = c := by
  simp only [expect, ← Finset.sum_mul, D.sum_eq_one, one_mul]

theorem expect_add (D : FinDist R α) (g₁ g₂ : α → R) :
    D.expect (fun x => g₁ x + g₂ x) = D.expect g₁ + D.expect g₂ := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_mul_const (D : FinDist R α) (g : α → R) (c : R) :
    D.expect (fun x => g x * c) = D.expect g * c := by
  simp only [expect, Finset.sum_mul, mul_assoc]

theorem expect_sum {ι : Type*} (D : FinDist R α) (s : Finset ι) (g : ι → α → R) :
    D.expect (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, D.expect (g i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

end ExpectSemiring

section ExpectRing

variable {R α : Type*} [Ring R] [LE R] [Fintype α]

theorem expect_sub (D : FinDist R α) (g₁ g₂ : α → R) :
    D.expect (fun x => g₁ x - g₂ x) = D.expect g₁ - D.expect g₂ := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_neg (D : FinDist R α) (g : α → R) :
    D.expect (fun x => -g x) = -D.expect g := by
  simp only [expect, mul_neg, Finset.sum_neg_distrib]

end ExpectRing

theorem expect_const_mul {R α : Type*} [CommSemiring R] [LE R] [Fintype α]
    (D : FinDist R α) (c : R) (g : α → R) :
    D.expect (fun x => c * g x) = c * D.expect g := by
  simp only [expect, Finset.mul_sum, mul_left_comm]

section ExpectOrdered

variable {R α : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype α]

theorem expect_nonneg (D : FinDist R α) {g : α → R} (hg : ∀ x, 0 ≤ g x) : 0 ≤ D.expect g :=
  Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x) (hg x)

theorem expect_mono (D : FinDist R α) {g₁ g₂ : α → R} (h : ∀ x, g₁ x ≤ g₂ x) :
    D.expect g₁ ≤ D.expect g₂ :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (D.nonneg x)

end ExpectOrdered

/-! ### Variance -/

/-- Variance `E_D[(g - E_D[g])²]` of an `R`-valued observable under `D`. -/
@[expose] def variance {R α : Type*} [Ring R] [LE R] [Fintype α]
    (D : FinDist R α) (g : α → R) : R :=
  D.expect fun x => (g x - D.expect g) ^ 2

/-- Variance is nonnegative. -/
theorem variance_nonneg {R α : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype α] (D : FinDist R α) (g : α → R) :
    0 ≤ D.variance g :=
  D.expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern variance_nonneg => D.variance g

@[simp]
theorem variance_const {R α : Type*} [Ring R] [LE R] [Fintype α]
    (D : FinDist R α) (c : R) :
    D.variance (fun _ => c) = 0 := by
  simp [variance, D.expect_const]

/-- Variance equals `E_D[g²] - E_D[g]²`. -/
@[scoped grind =]
theorem variance_eq_expect_sq_sub_sq {R α : Type*} [CommRing R] [LE R] [Fintype α]
    (D : FinDist R α) (g : α → R) :
    D.variance g = D.expect (fun x => g x ^ 2) - D.expect g ^ 2 := by
  have h : (fun x => (g x - D.expect g) ^ 2) =
      fun x => g x ^ 2 - 2 * D.expect g * g x + D.expect g ^ 2 :=
    funext fun _ => by ring
  rw [variance, h, D.expect_add, D.expect_sub, D.expect_const_mul, D.expect_const]
  ring

/-- Cauchy-Schwarz / Jensen inequality for a finite distribution: `E_D[g]² ≤ E_D[g²]`. -/
theorem sq_expect_le_expect_sq {R α : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype α] (D : FinDist R α) (g : α → R) :
    D.expect g ^ 2 ≤ D.expect (fun x => g x ^ 2) :=
  sub_nonneg.mp (D.variance_eq_expect_sq_sub_sq g ▸ D.variance_nonneg g)

/-! ### Event and Boolean probabilities -/

section ProbBase

variable {R α : Type*} [AddCommMonoid R] [One R] [LE R] [Fintype α]

open scoped Classical in
/-- Probability of an event `P : α → Prop` under `D`. -/
@[expose] noncomputable def prob (D : FinDist R α) (P : α → Prop) : R :=
  ∑ x, if P x then D.pmf x else 0

theorem prob_congr (D : FinDist R α) {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    D.prob P = D.prob Q := by
  classical
  exact Finset.sum_congr rfl fun x _ => by simp only [h x]

@[simp]
theorem prob_false (D : FinDist R α) : D.prob (fun _ => False) = 0 := by
  classical
  simp only [prob, ↓reduceIte, Finset.sum_const_zero]

@[simp]
theorem prob_true (D : FinDist R α) : D.prob (fun _ => True) = 1 := by
  classical
  simp only [prob, ↓reduceIte, D.sum_eq_one]

theorem prob_add_prob_not (D : FinDist R α) (P : α → Prop) :
    D.prob P + D.prob (fun x => ¬ P x) = 1 := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib, ← D.sum_eq_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

/-- Inclusion-exclusion for two events. -/
theorem prob_and_add_prob_or (D : FinDist R α) (P Q : α → Prop) :
    D.prob (fun x => P x ∧ Q x) + D.prob (fun x => P x ∨ Q x) = D.prob P + D.prob Q := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

/-- Computable acceptance probability `Pr_D[f = true]` of a Boolean predicate under `D`. -/
@[expose] def probBool (D : FinDist R α) (f : α → Bool) : R :=
  ∑ x, if f x then D.pmf x else 0

theorem probBool_eq_prob (D : FinDist R α) (f : α → Bool) :
    D.probBool f = D.prob (fun x => f x = true) := by
  classical
  unfold probBool prob
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : f x <;> simp [h]

/-- Agreement probability `Pr_D[f = g]` of two Boolean predicates under `D`. -/
@[expose] def agreeProb (D : FinDist R α) (f g : α → Bool) : R :=
  D.probBool (fun x => f x == g x)

end ProbBase

theorem prob_eq_expect_ite {R α : Type*} [Semiring R] [LE R] [Fintype α]
    (D : FinDist R α) (P : α → Prop) [DecidablePred P] :
    D.prob P = D.expect (fun x => if P x then (1 : R) else 0) := by
  unfold prob expect
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp only [h, ↓reduceIte, mul_one, mul_zero]

theorem probBool_eq_expect_ite {R α : Type*} [Semiring R] [LE R] [Fintype α]
    (D : FinDist R α) (f : α → Bool) :
    D.probBool f = D.expect (fun x => if f x then (1 : R) else 0) := by
  unfold probBool expect
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : f x <;> simp [h]

theorem prob_compl {R α : Type*} [AddCommGroup R] [One R] [LE R] [Fintype α]
    (D : FinDist R α) (P : α → Prop) :
    D.prob (fun x => ¬ P x) = 1 - D.prob P :=
  eq_sub_of_add_eq' (D.prob_add_prob_not P)

section ProbOrdered

variable {R α : Type*} [AddCommMonoid R] [One R] [PartialOrder R] [IsOrderedAddMonoid R]
  [Fintype α]

theorem prob_nonneg (D : FinDist R α) (P : α → Prop) : 0 ≤ D.prob P := by
  classical
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact D.nonneg x
  · exact le_rfl

theorem prob_le_one (D : FinDist R α) (P : α → Prop) : D.prob P ≤ 1 := by
  classical
  calc D.prob P
      ≤ ∑ x, D.pmf x := Finset.sum_le_sum fun x _ => by
        split_ifs
        · exact le_rfl
        · exact D.nonneg x
    _ = 1 := D.sum_eq_one

theorem prob_mono (D : FinDist R α) {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    D.prob P ≤ D.prob Q := by
  classical
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hp : P x
  · simp only [hp, h x hp, ↓reduceIte, le_rfl]
  · simp only [hp, ↓reduceIte]
    split_ifs
    · exact D.nonneg x
    · exact le_rfl

/-- Binary union bound. -/
theorem prob_or_le (D : FinDist R α) (P Q : α → Prop) :
    D.prob (fun x => P x ∨ Q x) ≤ D.prob P + D.prob Q := by
  calc D.prob (fun x => P x ∨ Q x)
      ≤ D.prob (fun x => P x ∧ Q x) + D.prob (fun x => P x ∨ Q x) :=
        le_add_of_nonneg_left (D.prob_nonneg _)
    _ = D.prob P + D.prob Q := D.prob_and_add_prob_or P Q

/-- Finite union bound over a `Finset`. -/
theorem prob_exists_finset_le {ι : Type*} (D : FinDist R α) (s : Finset ι) (P : ι → α → Prop) :
    D.prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, D.prob (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    calc D.prob (fun x => ∃ i ∈ insert a s, P i x)
        ≤ D.prob (fun x => P a x ∨ ∃ i ∈ s, P i x) :=
          D.prob_mono fun x ⟨i, hi, hpi⟩ => by
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact Or.inl hpi
            · exact Or.inr ⟨i, his, hpi⟩
      _ ≤ D.prob (P a) + D.prob (fun x => ∃ i ∈ s, P i x) := D.prob_or_le _ _
      _ ≤ D.prob (P a) + ∑ i ∈ s, D.prob (P i) := by gcongr
      _ = ∑ i ∈ insert a s, D.prob (P i) := by rw [Finset.sum_insert ha]

/-- Finite union bound over a `Fintype`. -/
theorem prob_exists_le {ι : Type*} [Fintype ι] (D : FinDist R α) (P : ι → α → Prop) :
    D.prob (fun x => ∃ i, P i x) ≤ ∑ i, D.prob (P i) :=
  (D.prob_mono fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩).trans
    (D.prob_exists_finset_le Finset.univ P)

theorem probBool_nonneg (D : FinDist R α) (f : α → Bool) : 0 ≤ D.probBool f := by
  rw [probBool_eq_prob]
  exact D.prob_nonneg _

theorem probBool_le_one (D : FinDist R α) (f : α → Bool) : D.probBool f ≤ 1 := by
  rw [probBool_eq_prob]
  exact D.prob_le_one _

end ProbOrdered

/-- Probabilistic method: an event of probability strictly less than `1` fails at some outcome. -/
theorem exists_not_of_prob_lt_one {R α : Type*} [AddCommMonoid R] [One R] [Preorder R] [Fintype α]
    (D : FinDist R α) {P : α → Prop} (h : D.prob P < 1) : ∃ x, ¬ P x := by
  by_contra hall
  push Not at hall
  have h1 : D.prob P = 1 := (D.prob_congr fun x => iff_true_intro (hall x)).trans D.prob_true
  exact lt_irrefl _ (h1 ▸ h)

/-- Covariance `Cov_D(f, g) = Pr_D[f ∧ g] - Pr_D[f] * Pr_D[g]` of Boolean predicates under `D`. -/
@[expose] def cov {R α : Type*} [Ring R] [LE R] [Fintype α]
    (D : FinDist R α) (f g : α → Bool) : R :=
  D.probBool (fun x => f x && g x) - D.probBool f * D.probBool g

/-- Agreement probability expressed via marginal and joint acceptance probabilities. -/
theorem agreeProb_eq {R α : Type*} [CommRing R] [LE R] [Fintype α]
    (D : FinDist R α) (f g : α → Bool) :
    D.agreeProb f g = 1 - D.probBool f - D.probBool g + 2 * D.probBool (fun x => f x && g x) := by
  have hpt : ∀ x, (if (f x == g x) then (1 : R) else 0) =
      1 - (if f x then 1 else 0) - (if g x then 1 else 0) +
        2 * (if (f x && g x) then 1 else 0) := by
    intro x
    cases f x <;> cases g x <;> simp
    ring
  rw [agreeProb, probBool_eq_expect_ite, D.expect_congr hpt, D.expect_add, D.expect_sub,
    D.expect_sub, D.expect_const, D.expect_const_mul, ← probBool_eq_expect_ite,
    ← probBool_eq_expect_ite, ← probBool_eq_expect_ite]

/-- For a balanced Boolean target (`D.probBool f = 1 / 2`), agreement equals
`1 / 2 + 2 * D.cov f g`. -/
theorem agreeProb_eq_half_add_two_cov {R α : Type*} [Field R] [LE R] [NeZero (2 : R)] [Fintype α]
    (D : FinDist R α) {f : α → Bool} (hf : D.probBool f = 1 / 2) (g : α → Bool) :
    D.agreeProb f g = 1 / 2 + 2 * D.cov f g := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  rw [agreeProb_eq, cov, hf]
  field_simp [h2]
  ring

/-! ### Markov's inequality -/

/-- Division-free Markov's inequality: `t * Pr_D[g ≥ t] ≤ E_D[g]` for any `g ≥ 0` and any `t`. -/
theorem markov {R α : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R] [Fintype α]
    (D : FinDist R α) {g : α → R} (hg : ∀ x, 0 ≤ g x) (t : R) :
    t * D.prob (fun x => t ≤ g x) ≤ D.expect g := by
  classical
  unfold prob expect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h (D.nonneg x)
  · rw [mul_zero]
    exact mul_nonneg (D.nonneg x) (hg x)

/-- Ratio form of Markov's inequality: `Pr_D[g ≥ t] ≤ E_D[g] / t` for `g ≥ 0` and `t > 0`. -/
theorem markov_le {R α : Type*} [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype α]
    (D : FinDist R α) {g : α → R} (hg : ∀ x, 0 ≤ g x) {t : R} (ht : 0 < t) :
    D.prob (fun x => t ≤ g x) ≤ D.expect g / t :=
  (le_div_iff₀ ht).mpr ((mul_comm _ _).trans_le (D.markov hg t))

/-- Strict Markov's inequality: `t * Pr_D[g > t] < E_D[g]` whenever `g ≥ 0` and `E_D[g] > 0`. -/
theorem markov_strict {R α : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype α] (D : FinDist R α) {g : α → R} (hg : ∀ x, 0 ≤ g x) (hpos : 0 < D.expect g)
    (t : R) : t * D.prob (fun x => t < g x) < D.expect g := by
  classical
  by_cases hzero : D.prob (fun x => t < g x) = 0
  · simpa [hzero] using hpos
  · have hex : ∃ x, t < g x ∧ 0 < D.pmf x := by
      by_contra hno
      push Not at hno
      apply hzero
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h
      · exact le_antisymm (hno x h) (D.nonneg x)
      · rfl
    obtain ⟨x₀, hx₀, hpmf₀⟩ := hex
    unfold prob expect
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · split_ifs with h
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h.le (D.nonneg x)
      · rw [mul_zero]
        exact mul_nonneg (D.nonneg x) (hg x)
    · simp only [hx₀, ↓reduceIte, mul_comm t]
      exact mul_lt_mul_of_pos_left hx₀ hpmf₀

/-! ### Constructors -/

section Point

variable {R α : Type*} [AddCommMonoid R] [One R] [Preorder R] [ZeroLEOneClass R]
  [Fintype α] [DecidableEq α]

/-- Dirac point mass distribution concentrated at `a`. -/
def point (a : α) : FinDist R α where
  pmf x := if x = a then 1 else 0
  nonneg x := by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sum_eq_one := by simp

@[simp]
theorem point_pmf (a x : α) : (point (R := R) a).pmf x = if x = a then 1 else 0 := by
  rfl

@[simp]
theorem prob_point (a : α) (P : α → Prop) [Decidable (P a)] :
    (point (R := R) a).prob P = if P a then 1 else 0 := by
  classical
  unfold prob
  rw [Finset.sum_eq_single a]
  · by_cases h : P a <;> simp [h]
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ a) h

end Point

@[simp]
theorem expect_point {R α : Type*} [Semiring R] [Preorder R] [ZeroLEOneClass R] [Fintype α]
    [DecidableEq α] (a : α) (g : α → R) :
    (point (R := R) a).expect g = g a := by
  simp [expect]

section Uniform

variable (R : Type*) {α : Type*} [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fintype α] [Nonempty α]

/-- Uniform distribution on a nonempty finite type `α`. -/
def uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist R α where
  pmf _ := (Fintype.card α : R)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_eq_one := by
    have hcard : (Fintype.card α : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

@[simp]
theorem uniform_pmf (x : α) : (uniform R α).pmf x = (Fintype.card α : R)⁻¹ := by
  rfl

theorem expect_uniform (g : α → R) :
    (uniform R α).expect g = (∑ x, g x) / (Fintype.card α : R) := by
  simp only [expect, uniform_pmf, ← Finset.mul_sum, div_eq_inv_mul]

theorem prob_uniform (P : α → Prop) [DecidablePred P] :
    (uniform R α).prob P = ((Finset.univ.filter P).card : R) / (Fintype.card α : R) := by
  rw [prob_eq_expect_ite, expect_uniform]
  simp

end Uniform

section Map

variable {R α β : Type*} [AddCommMonoid R] [One R] [PartialOrder R] [IsOrderedAddMonoid R]
  [Fintype α] [Fintype β] [DecidableEq β]

/-- Pushforward of `D` along a deterministic map `f : α → β`. -/
def map (D : FinDist R α) (f : α → β) : FinDist R β where
  pmf y := ∑ x ∈ Finset.univ.filter (fun x => f x = y), D.pmf x
  nonneg _ := Finset.sum_nonneg fun x _ => D.nonneg x
  sum_eq_one := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), D.sum_eq_one]

@[simp]
theorem map_pmf (D : FinDist R α) (f : α → β) (y : β) :
    (D.map f).pmf y = ∑ x ∈ Finset.univ.filter (fun x => f x = y), D.pmf x := by
  rfl

theorem prob_map (D : FinDist R α) (f : α → β) (P : β → Prop) :
    (D.map f).prob P = D.prob (fun x => P (f x)) := by
  classical
  unfold prob
  have hcongr : ∀ y : β,
      (if P y then (D.map f).pmf y else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => f x = y), if P (f x) then D.pmf x else 0 := by
    intro y
    by_cases hy : P y
    · simp only [hy, ↓reduceIte, map_pmf]
      exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2, hy]
    · simp only [hy, ↓reduceIte]
      exact (Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2, hy]).symm
  simp_rw [hcongr]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

end Map

theorem expect_map {R α β : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [Fintype α] [Fintype β] [DecidableEq β] (D : FinDist R α) (f : α → β) (g : β → R) :
    (D.map f).expect g = D.expect (fun x => g (f x)) := by
  unfold expect
  simp_rw [map_pmf, Finset.sum_mul]
  have hcongr : ∀ y : β,
      ∑ x ∈ Finset.univ.filter (fun x => f x = y), D.pmf x * g y =
      ∑ x ∈ Finset.univ.filter (fun x => f x = y), D.pmf x * g (f x) := fun y =>
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  simp_rw [hcongr]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

section Prod

variable {R α β : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype α] [Fintype β]

/-- Independent binary product of two finite distributions. -/
def prod (D₁ : FinDist R α) (D₂ : FinDist R β) : FinDist R (α × β) where
  pmf p := D₁.pmf p.1 * D₂.pmf p.2
  nonneg p := mul_nonneg (D₁.nonneg p.1) (D₂.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, D₂.sum_eq_one, mul_one, D₁.sum_eq_one]

@[simp]
theorem prod_pmf (D₁ : FinDist R α) (D₂ : FinDist R β) (p : α × β) :
    (D₁.prod D₂).pmf p = D₁.pmf p.1 * D₂.pmf p.2 := by
  rfl

theorem expect_prod (D₁ : FinDist R α) (D₂ : FinDist R β) (g : α × β → R) :
    (D₁.prod D₂).expect g = D₁.expect (fun a => D₂.expect (fun b => g (a, b))) := by
  simp only [expect, prod_pmf, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem expect_prod_fst (D₁ : FinDist R α) (D₂ : FinDist R β) (g : α → R) :
    (D₁.prod D₂).expect (fun p => g p.1) = D₁.expect g := by
  rw [expect_prod]
  simp only [expect_const]

theorem expect_prod_snd (D₁ : FinDist R α) (D₂ : FinDist R β) (g : β → R) :
    (D₁.prod D₂).expect (fun p => g p.2) = D₂.expect g := by
  rw [expect_prod]
  exact D₁.expect_const (D₂.expect g)

theorem prob_prod (D₁ : FinDist R α) (D₂ : FinDist R β) (P : α × β → Prop) :
    (D₁.prod D₂).prob P = D₁.expect (fun a => D₂.prob (fun b => P (a, b))) := by
  classical
  simp only [prob_eq_expect_ite]
  exact D₁.expect_prod D₂ _

theorem prob_prod_fst (D₁ : FinDist R α) (D₂ : FinDist R β) (P : α → Prop) :
    (D₁.prod D₂).prob (fun p => P p.1) = D₁.prob P := by
  classical
  simp only [prob_eq_expect_ite]
  exact D₁.expect_prod_fst D₂ (fun x => if P x then (1 : R) else 0)

theorem prob_prod_snd (D₁ : FinDist R α) (D₂ : FinDist R β) (Q : β → Prop) :
    (D₁.prod D₂).prob (fun p => Q p.2) = D₂.prob Q := by
  rw [prob_prod]
  exact D₁.expect_const (D₂.prob Q)

/-- Conditioning bound splitting off the complement of a good first-coordinate event `E`. -/
theorem prob_prod_le_of_good (D₁ : FinDist R α) (D₂ : FinDist R β)
    (E : α → Prop) (P : α × β → Prop) {δ : R} (hδ : 0 ≤ δ)
    (h : ∀ a, E a → D₂.prob (fun b => P (a, b)) ≤ δ) :
    (D₁.prod D₂).prob P ≤ D₁.prob (fun a => ¬ E a) + δ := by
  have hcond : (D₁.prod D₂).prob (fun p => E p.1 ∧ P p) ≤ δ := by
    rw [D₁.prob_prod]
    calc D₁.expect (fun a => D₂.prob (fun b => E a ∧ P (a, b)))
        ≤ D₁.expect (fun _ => δ) := D₁.expect_mono fun a => by
          by_cases ha : E a
          · exact (D₂.prob_mono fun _ hb => hb.2).trans (h a ha)
          · have h0 : D₂.prob (fun b => E a ∧ P (a, b)) = 0 :=
              (D₂.prob_congr fun _ => by simp [ha]).trans D₂.prob_false
            exact h0.symm ▸ hδ
      _ = δ := D₁.expect_const δ
  calc (D₁.prod D₂).prob P
      ≤ (D₁.prod D₂).prob (fun p => ¬ E p.1 ∨ (E p.1 ∧ P p)) :=
        prob_mono _ fun p hp => by
          by_cases he : E p.1
          · exact Or.inr ⟨he, hp⟩
          · exact Or.inl he
    _ ≤ (D₁.prod D₂).prob (fun p => ¬ E p.1) + (D₁.prod D₂).prob (fun p => E p.1 ∧ P p) :=
        prob_or_le _ _ _
    _ ≤ D₁.prob (fun a => ¬ E a) + δ := by
        rw [D₁.prob_prod_fst D₂ (fun a => ¬ E a)]
        gcongr

end Prod

section ProdComm

variable {R α β : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  [Fintype α] [Fintype β]

private theorem expect_prod_comm (D₁ : FinDist R α) (D₂ : FinDist R β) (g : α × β → R) :
    (D₁.prod D₂).expect g = (D₂.prod D₁).expect (fun p => g (p.2, p.1)) := by
  unfold expect
  refine Fintype.sum_equiv (Equiv.prodComm α β) _ _ fun ⟨a, b⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, prod_pmf, mul_comm (D₁.pmf a)]

theorem prob_prod_right (D₁ : FinDist R α) (D₂ : FinDist R β) (P : α × β → Prop) :
    (D₁.prod D₂).prob P = D₂.expect (fun b => D₁.prob (fun a => P (a, b))) := by
  classical
  simp only [prob_eq_expect_ite]
  rw [D₁.expect_prod_comm D₂, D₂.expect_prod D₁]

/-- Symmetry of an i.i.d. pair `D.prod D` under swapping coordinates. -/
theorem prob_prod_swap (D : FinDist R α) (P : α × α → Prop) :
    (D.prod D).prob (fun p => P (p.2, p.1)) = (D.prod D).prob P := by
  classical
  simp only [prob_eq_expect_ite]
  exact (D.expect_prod_comm D (fun p => if P p then (1 : R) else 0)).symm

end ProdComm

section Pi

variable {R ι : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Independent product over a finite index type `ι`. -/
def pi (D : ∀ i, FinDist R (α i)) : FinDist R (∀ i, α i) where
  pmf f := ∏ i, (D i).pmf (f i)
  nonneg f := Finset.prod_nonneg fun i _ => (D i).nonneg (f i)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i x => (D i).pmf x)]
    exact Finset.prod_eq_one fun i _ => (D i).sum_eq_one

@[simp]
theorem pi_pmf (D : ∀ i, FinDist R (α i)) (f : ∀ i, α i) :
    (pi D).pmf f = ∏ i, (D i).pmf (f i) := by
  rfl

theorem expect_pi_prod (D : ∀ i, FinDist R (α i)) (g : ∀ i, α i → R) :
    (pi D).expect (fun f => ∏ i, g i (f i)) = ∏ i, (D i).expect (g i) := by
  simp only [expect, pi_pmf, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (D i).pmf x * g i x)).symm

theorem expect_pi_eval (D : ∀ i, FinDist R (α i)) (i₀ : ι) (h : α i₀ → R) :
    (pi D).expect (fun f => h (f i₀)) = (D i₀).expect h := by
  let g : ∀ i, α i → R := fun i x => if eq : i = i₀ then h (eq ▸ x) else 1
  have hEq : (fun f : ∀ i, α i => h (f i₀)) = fun f => ∏ i, g i (f i) := by
    funext f
    rw [Finset.prod_eq_single i₀]
    · simp only [g, ↓reduceDIte]
    · intro b _ hb
      simp only [g, hb, ↓reduceDIte]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [hEq, expect_pi_prod, Finset.prod_eq_single i₀]
  · simp only [g, ↓reduceDIte]
  · intro b _ hb
    have hgb : g b = fun _ => (1 : R) := by
      funext x
      simp only [g, hb, ↓reduceDIte]
    rw [hgb, (D b).expect_const]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

theorem prob_pi_eval (D : ∀ i, FinDist R (α i)) (i₀ : ι) (P : α i₀ → Prop) :
    (pi D).prob (fun f => P (f i₀)) = (D i₀).prob P := by
  classical
  rw [prob_eq_expect_ite, prob_eq_expect_ite]
  exact expect_pi_eval D i₀ (fun x => if P x then (1 : R) else 0)

/-- Single-coordinate conditioning bound for an independent indexed product distribution. -/
theorem prob_pi_le_of_update (D : ∀ i, FinDist R (α i)) (i₀ : ι)
    (P : (∀ i, α i) → Prop) {δ : R}
    (h : ∀ f : ∀ i, α i, (D i₀).prob (fun x => P (Function.update f i₀ x)) ≤ δ) :
    (pi D).prob P ≤ δ := by
  by_cases h10 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
    exact (Subsingleton.elim _ _).le
  · have : NeZero (1 : R) := ⟨h10⟩
    classical
    let νrest : FinDist R (∀ j : {i // i ≠ i₀}, α j.val) := pi (fun j => D j.val)
    have hsplit : ∀ (x : α i₀) (g : ∀ j : {i // i ≠ i₀}, α j.val),
        (pi D).pmf ((Equiv.piSplitAt i₀ α).symm (x, g)) = (D i₀).pmf x * νrest.pmf g := by
      intro x g
      simp only [pi_pmf, νrest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · simp [Equiv.piSplitAt]
      · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩) ?_
        intro i hi
        simp [Equiv.piSplitAt, (Finset.mem_erase.mp hi).1]
    have hsum : (pi D).prob P =
        νrest.expect (fun g => (D i₀).prob (fun x => P ((Equiv.piSplitAt i₀ α).symm (x, g)))) := by
      unfold prob expect
      rw [← Fintype.sum_equiv (Equiv.piSplitAt i₀ α).symm _ _ (fun _ => rfl),
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsplit]
      split_ifs
      · rw [mul_comm]
      · rw [mul_zero]
    rw [hsum]
    calc νrest.expect (fun g => (D i₀).prob (fun x => P ((Equiv.piSplitAt i₀ α).symm (x, g))))
        ≤ νrest.expect (fun _ => δ) := νrest.expect_mono fun g => by
          obtain ⟨x₀⟩ := (D i₀).nonempty
          let f₀ : ∀ i, α i := (Equiv.piSplitAt i₀ α).symm (x₀, g)
          have hupd : ∀ x, (Equiv.piSplitAt i₀ α).symm (x, g) = Function.update f₀ i₀ x := by
            intro x
            funext i
            by_cases hi : i = i₀
            · subst hi
              simp [Equiv.piSplitAt]
            · simp [Equiv.piSplitAt, hi, f₀]
          simp_rw [hupd]
          exact h f₀
      _ = δ := νrest.expect_const δ

end Pi

section Bind

variable {R α β : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype α] [Fintype β]

/-- Monadic composition (pushforward through a Markov kernel `K : α → FinDist R β`). -/
def bind (D : FinDist R α) (K : α → FinDist R β) : FinDist R β where
  pmf y := ∑ x, D.pmf x * (K x).pmf y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x) ((K x).nonneg y)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (K _).sum_eq_one, mul_one, D.sum_eq_one]

@[simp]
theorem bind_pmf (D : FinDist R α) (K : α → FinDist R β) (y : β) :
    (D.bind K).pmf y = ∑ x, D.pmf x * (K x).pmf y := by
  rfl

theorem expect_bind (D : FinDist R α) (K : α → FinDist R β) (g : β → R) :
    (D.bind K).expect g = D.expect (fun x => (K x).expect g) := by
  simp only [expect, bind_pmf, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem prob_bind (D : FinDist R α) (K : α → FinDist R β) (P : β → Prop) :
    (D.bind K).prob P = D.expect (fun x => (K x).prob P) := by
  classical
  simp only [prob_eq_expect_ite]
  exact D.expect_bind K _

theorem bind_point_comp [DecidableEq β] (D : FinDist R α) (f : α → β) :
    D.bind (fun x => point (f x)) = D.map f := by
  ext y
  simp [bind_pmf, map_pmf, Finset.sum_filter, eq_comm]

end Bind

section Mix

variable {R α : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] [Fintype α]

/-- Convex mixture `p • D₁ + (1 - p) • D₂` of two distributions for `0 ≤ p ≤ 1`. -/
def mix (D₁ D₂ : FinDist R α) (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist R α where
  pmf x := p * D₁.pmf x + (1 - p) * D₂.pmf x
  nonneg x := add_nonneg (mul_nonneg hp0 (D₁.nonneg x))
    (mul_nonneg (sub_nonneg.mpr hp1) (D₂.nonneg x))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      D₁.sum_eq_one, D₂.sum_eq_one, mul_one, mul_one, add_sub_cancel]

@[simp]
theorem mix_pmf (D₁ D₂ : FinDist R α) (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : α) :
    (mix D₁ D₂ p hp0 hp1).pmf x = p * D₁.pmf x + (1 - p) * D₂.pmf x := by
  rfl

theorem expect_mix (D₁ D₂ : FinDist R α) (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : α → R) :
    (mix D₁ D₂ p hp0 hp1).expect g = p * D₁.expect g + (1 - p) * D₂.expect g := by
  simp only [expect, mix_pmf, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem prob_mix (D₁ D₂ : FinDist R α) (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : α → Prop) :
    (mix D₁ D₂ p hp0 hp1).prob P = p * D₁.prob P + (1 - p) * D₂.prob P := by
  classical
  simp only [prob_eq_expect_ite]
  exact expect_mix D₁ D₂ p hp0 hp1 _

end Mix

/-! ### Total variation distance -/

/-- Total variation distance `(∑ x, |D₁.pmf x - D₂.pmf x|) / 2` between two distributions. -/
-- `[IsStrictOrderedRing R]` restricts the scalar field to ordered fields (char `0`, so `2 ≠ 0`
-- and `0 ≤ |·|`), preventing degenerate evaluation over finite fields such as `ZMod 2` or `ZMod 3`.
@[expose, nolint unusedArguments] def tvDist {R α : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype α] (D₁ D₂ : FinDist R α) : R :=
  (∑ x, |D₁.pmf x - D₂.pmf x|) / 2

section TVDist

variable {R α : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype α]

@[simp]
theorem tvDist_self (D : FinDist R α) : tvDist D D = 0 := by
  simp [tvDist]

theorem tvDist_symm (D₁ D₂ : FinDist R α) : tvDist D₁ D₂ = tvDist D₂ D₁ := by
  simp [tvDist, abs_sub_comm]

theorem tvDist_nonneg (D₁ D₂ : FinDist R α) : 0 ≤ tvDist D₁ D₂ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem tvDist_eq_zero_iff (D₁ D₂ : FinDist R α) : tvDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  constructor
  · intro h
    have hsum : ∑ x, |D₁.pmf x - D₂.pmf x| = 0 := by
      simpa [tvDist, div_eq_zero_iff] using h
    ext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg (D₁.pmf y - D₂.pmf y)).mp
      hsum x (Finset.mem_univ x)
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  · rintro rfl
    exact tvDist_self D₁

theorem tvDist_triangle (D₁ D₂ D₃ : FinDist R α) :
    tvDist D₁ D₃ ≤ tvDist D₁ D₂ + tvDist D₂ D₃ := by
  simp only [tvDist, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => abs_sub_le (D₁.pmf x) (D₂.pmf x) (D₃.pmf x)) (by positivity)

theorem tvDist_le_one (D₁ D₂ : FinDist R α) : tvDist D₁ D₂ ≤ 1 := by
  unfold tvDist
  have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => abs_sub_le (D₁.pmf x) 0 (D₂.pmf x)
  simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (D₁.nonneg _), abs_of_nonneg (D₂.nonneg _),
    Finset.sum_add_distrib, D₁.sum_eq_one, D₂.sum_eq_one] at h
  linarith

/-- Data-processing inequality for randomized Markov kernels: `tvDist` cannot increase under
`bind`. -/
theorem tvDist_bind_le {β : Type*} [Fintype β] (D₁ D₂ : FinDist R α) (K : α → FinDist R β) :
    tvDist (D₁.bind K) (D₂.bind K) ≤ tvDist D₁ D₂ := by
  unfold tvDist
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∑ y, |(D₁.bind K).pmf y - (D₂.bind K).pmf y|
      ≤ ∑ y, ∑ x, |D₁.pmf x * (K x).pmf y - D₂.pmf x * (K x).pmf y| :=
        Finset.sum_le_sum fun y _ => by
          rw [bind_pmf, bind_pmf, ← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, ∑ x, (K x).pmf y * |D₁.pmf x - D₂.pmf x| := by
        simp_rw [← sub_mul, abs_mul, abs_of_nonneg ((K _).nonneg _), mul_comm]
    _ = ∑ x, |D₁.pmf x - D₂.pmf x| := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, (K _).sum_eq_one, one_mul]

/-- Data-processing inequality for deterministic postprocessing: `tvDist` cannot increase under
`map`. -/
theorem tvDist_map_le {β : Type*} [Fintype β] [DecidableEq β] (D₁ D₂ : FinDist R α) (f : α → β) :
    tvDist (D₁.map f) (D₂.map f) ≤ tvDist D₁ D₂ := by
  rw [← bind_point_comp, ← bind_point_comp]
  exact tvDist_bind_le D₁ D₂ (fun x => point (f x))

/-- Sharp range-oscillation bound: for any observable `g` taking values in `[a, b]`,
`|E_{D₁}[g] - E_{D₂}[g]| ≤ (b - a) * tvDist D₁ D₂`. This subsumes both `[0, M]` (`M * tvDist`)
and `[-M, M]` (`2 * M * tvDist`) bounds without losing a factor of `2`. -/
theorem abs_expect_sub_le (D₁ D₂ : FinDist R α) (g : α → R) {a b : R}
    (hg : ∀ x, a ≤ g x ∧ g x ≤ b) :
    |D₁.expect g - D₂.expect g| ≤ (b - a) * tvDist D₁ D₂ := by
  set m := (a + b) / 2
  have hshift : D₁.expect g - D₂.expect g = ∑ x, (D₁.pmf x - D₂.pmf x) * (g x - m) := by
    have hm (D : FinDist R α) : ∑ x, D.pmf x * m = m := by
      rw [← Finset.sum_mul, D.sum_eq_one, one_mul]
    have hsplit : ∑ x, (D₁.pmf x - D₂.pmf x) * (g x - m) =
        D₁.expect g - D₂.expect g - ∑ x, D₁.pmf x * m + ∑ x, D₂.pmf x * m := by
      sum_ring [expect, sub_mul, mul_sub]
    rw [hsplit, hm, hm]
    ring
  rw [hshift]
  calc |∑ x, (D₁.pmf x - D₂.pmf x) * (g x - m)|
      ≤ ∑ x, |(D₁.pmf x - D₂.pmf x) * (g x - m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |D₁.pmf x - D₂.pmf x| * ((b - a) / 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        dsimp only [m]
        constructor <;> linarith [(hg x).1, (hg x).2]
    _ = (b - a) * tvDist D₁ D₂ := by sum_ring [tvDist]

/-- Any event's probabilities under `D₁` and `D₂` differ by at most `tvDist D₁ D₂`. -/
theorem abs_prob_sub_le (D₁ D₂ : FinDist R α) (P : α → Prop) :
    |D₁.prob P - D₂.prob P| ≤ tvDist D₁ D₂ := by
  classical
  rw [prob_eq_expect_ite, prob_eq_expect_ite]
  simpa only [sub_zero, one_mul] using
    abs_expect_sub_le D₁ D₂ (fun x => if P x then (1 : R) else 0) (a := 0) (b := 1) fun x => by
      split_ifs <;> simp [zero_le_one]

end TVDist

/-! ### Scalar inclusion (`ℚ → ℝ`) and bridge to `Cslib.Probability.PMF` -/

section Bridge

variable {α : Type*} [Fintype α]

/-- Lift a rational-valued `FinDist ℚ α` to a real-valued `FinDist ℝ α`. -/
def toReal (D : FinDist ℚ α) : FinDist ℝ α where
  pmf x := (D.pmf x : ℝ)
  nonneg x := Rat.cast_nonneg.mpr (D.nonneg x)
  sum_eq_one := by exact_mod_cast D.sum_eq_one

@[simp]
theorem toReal_pmf (D : FinDist ℚ α) (x : α) : D.toReal.pmf x = (D.pmf x : ℝ) := by
  rfl

theorem toReal_expect (D : FinDist ℚ α) (g : α → ℚ) :
    D.toReal.expect (fun x => (g x : ℝ)) = (D.expect g : ℝ) := by
  simp [expect]

theorem toReal_tvDist (D₁ D₂ : FinDist ℚ α) :
    tvDist D₁.toReal D₂.toReal = (tvDist (R := ℚ) D₁ D₂ : ℝ) := by
  simp [tvDist]

/-- Convert a real-valued `FinDist ℝ α` into Mathlib's `PMF α`. -/
noncomputable def toPMF (D : FinDist ℝ α) : _root_.PMF α :=
  _root_.PMF.ofFintype (fun x => ENNReal.ofReal (D.pmf x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => D.nonneg x), D.sum_eq_one, ENNReal.ofReal_one]

@[simp]
theorem toPMF_apply (D : FinDist ℝ α) (x : α) : D.toPMF x = ENNReal.ofReal (D.pmf x) := by
  rfl

theorem toPMF_apply_toReal (D : FinDist ℝ α) (x : α) : (D.toPMF x).toReal = D.pmf x := by
  rw [toPMF_apply, ENNReal.toReal_ofReal (D.nonneg x)]

/-- Convert a Mathlib `PMF α` on a finite type into a real-valued `FinDist ℝ α`. -/
noncomputable def ofPMF (p : _root_.PMF α) : FinDist ℝ α where
  pmf x := (p x).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_eq_one := by
    rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun x _ => p.apply_ne_top x]

@[simp]
theorem ofPMF_pmf (p : _root_.PMF α) (x : α) : (ofPMF p).pmf x = (p x).toReal := by
  rfl

@[simp]
theorem ofPMF_toPMF (D : FinDist ℝ α) : ofPMF D.toPMF = D := by
  ext x
  exact D.toPMF_apply_toReal x

@[simp]
theorem toPMF_ofPMF (p : _root_.PMF α) : (ofPMF p).toPMF = p := by
  ext x
  exact ENNReal.ofReal_toReal (p.apply_ne_top x)

theorem toPMF_point [DecidableEq α] (a : α) :
    (point (R := ℝ) a).toPMF = _root_.PMF.pure a := by
  ext x
  by_cases h : x = a <;> simp [_root_.PMF.pure_apply, h]

theorem toPMF_uniform [Nonempty α] :
    (uniform ℝ α).toPMF = Cslib.Probability.PMF.uniformOfFintype α := by
  ext x
  simp [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]

theorem toPMF_map {β : Type*} [Fintype β] [DecidableEq β] (D : FinDist ℝ α) (f : α → β) :
    (D.map f).toPMF = D.toPMF.map f := by
  ext y
  rw [toPMF_apply, map_pmf, _root_.PMF.map_apply, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun x _ => D.nonneg x, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : y = f x <;> simp [h, eq_comm]

theorem toPMF_bind {β : Type*} [Fintype β] (D : FinDist ℝ α) (K : α → FinDist ℝ β) :
    (D.bind K).toPMF = D.toPMF.bind (fun x => (K x).toPMF) := by
  ext y
  rw [toPMF_apply, bind_pmf, _root_.PMF.bind_apply, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (D.nonneg x) ((K x).nonneg y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [toPMF_apply, toPMF_apply, ENNReal.ofReal_mul (D.nonneg x)]

open scoped Cslib.Probability.PMF in
/-- `FinDist.toPMF` is an isometry onto `Cslib.Probability.PMF`'s statistical-distance metric. -/
theorem dist_toPMF (D₁ D₂ : FinDist ℝ α) : dist D₁.toPMF D₂.toPMF = tvDist D₁ D₂ := by
  simp only [Cslib.Probability.PMF.dist_eq, toPMF_apply_toReal, tvDist]

end Bridge

end FinDist

end Cslib.Probability
