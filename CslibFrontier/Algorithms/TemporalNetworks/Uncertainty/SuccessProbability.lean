/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.StrategyExtension
public import CslibFrontier.Foundations.Probability.LowerProbability
import Mathlib.Tactic.FinCases

/-!
# Bounds on the probability of success

A dynamically controllable network has a strategy that succeeds whenever all durations are within
their bounds. This bounds the probability of failure from above if the distributions of the
durations are not known exactly. One strategy serves for all distributions.

## Main results

* `STNU.IsDynamicallyControllable.exists_prod_le_lowerProbability`: if the links are independent
  and the distribution of each is in a given set, the lower probability of success is at least the
  product of the lower probabilities of the bounds.
* `STNU.IsDynamicallyControllable.exists_measure_compl_le_sum`: for links that may depend on each
  other, the probability of failure is at most the sum of the probabilities that a link is outside
  its bounds.
* `STNU.IsDynamicallyControllable.exists_pow_le_of_possibility` and
  `STNU.IsDynamicallyControllable.exists_measure_compl_le_mul_of_possibility`: let possibility
  profiles bound the probabilities of the single durations, and let the bounds contain their cut
  above `α`. Then `n` independent links succeed with probability at least `(1 - α) ^ n`, and in
  general `n` links fail with probability at most `n * α`.
* `STNU.exists_possibility_le_and_measure_le`: possibility is not probability. A network with two
  independent links has a strategy that fails with possibility at most `1 / 2`, but every strategy
  succeeds with probability at most `1 / 4`.

No set needs to be measurable, and a set that is not has its outer measure as its probability.

In the example, where `α = 1 / 2` and `n = 2`, no strategy does better than the bound
`(1 - α) ^ n`. The example also shows that the joint profile of variables that do not interact, the
least of the profiles ([Klir2006][Klir2006], Equation (5.19)), need not bound the probabilities of
the product distribution. So the bound of `STNU.exists_possibility_failure_le_iff` must not be read
as a probability.

## References

* [Klir, *Uncertainty and Information: Foundations of Generalized Information Theory*][Klir2006],
  Sections 4.3 and 5.2. The theorems about networks are not in the source.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open MeasureTheory Set Cslib.Order Cslib.Probability
open scoped ENNReal

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable [MeasurableSpace G] {N : STNU V K G} {r : Reaction}

/-- **Independent links with imprecise distributions**: a dynamically controllable network has a
strategy whose lower probability of success, over all products of distributions from the sets `D k`,
is at least the product of the lower probabilities of the bounds. -/
theorem IsDynamicallyControllable.exists_prod_le_lowerProbability [Finite V] [Fintype K]
    (hN : N.WellFormed) (h : N.IsDynamicallyControllable r) :
    ∃ σ, N.IsTotalStrategy σ r ∧ ∀ D : K → Set (Measure G),
      (∀ k, ∀ μ ∈ D k, IsProbabilityMeasure μ) →
      ∏ k, lowerProbability (D k) (Icc (N.lower k) (N.upper k)) ≤
        lowerProbability (Measure.pi '' univ.pi D) (N.successes σ) := by
  obtain ⟨σ, hσ, hs⟩ := (isDynamicallyControllable_iff_exists_isTotalStrategy hN).mp h
  exact ⟨σ, hσ, fun D hD => (prod_lowerProbability_le hD _).trans
    (lowerProbability_mono fun ω hω => hs fun k => hω k (mem_univ k))⟩

/-- **Links that may depend on each other**: a dynamically controllable network has a strategy that
fails, under every joint distribution, at most with the sum of the probabilities that a link is
outside its bounds. -/
theorem IsDynamicallyControllable.exists_measure_compl_le_sum [Finite V] [Fintype K]
    (hN : N.WellFormed) (h : N.IsDynamicallyControllable r) :
    ∃ σ, N.IsTotalStrategy σ r ∧ ∀ μ : Measure (K → G),
      μ (N.successes σ)ᶜ ≤ ∑ k, μ {ω | ω k ∈ (Icc (N.lower k) (N.upper k))ᶜ} := by
  obtain ⟨σ, hσ, hs⟩ := (isDynamicallyControllable_iff_exists_isTotalStrategy hN).mp h
  refine ⟨σ, hσ, fun μ => le_trans (measure_mono fun ω hω => ?_) (measure_iUnion_fintype_le μ _)⟩
  obtain ⟨k, hk⟩ := not_forall.mp fun h' => hω (hs h')
  exact mem_iUnion.mpr ⟨k, hk⟩

section Possibility

variable {π : K → G → ℝ≥0∞} {α : ℝ≥0∞}

omit [AddCommGroup G] [IsOrderedAddMonoid G] [MeasurableSpace G] in
private theorem iSup_compl_Icc_le {k : K} {a b : G} (hπ : ∀ d, α < π k d → a ≤ d ∧ d ≤ b) :
    ⨆ d ∈ (Icc a b)ᶜ, π k d ≤ α :=
  iSup₂_le fun d hd => le_of_not_gt fun h => hd (hπ d h)

/-- **From possibility to probability, for independent links**: if the profiles bound the
probabilities of the single durations and every duration with possibility above `α` is within the
bounds, some strategy succeeds with probability at least `(1 - α) ^ n` for `n` links. -/
theorem IsDynamicallyControllable.exists_pow_le_of_possibility [Finite V] [Fintype K]
    (hN : N.WellFormed) (h : N.IsDynamicallyControllable r)
    (hπ : ∀ k d, α < π k d → N.lower k ≤ d ∧ d ≤ N.upper k) :
    ∃ σ, N.IsTotalStrategy σ r ∧ ∀ (μ : K → Measure G) [∀ k, IsProbabilityMeasure (μ k)],
      (∀ k S, μ k S ≤ ⨆ d ∈ S, π k d) →
      (1 - α) ^ Fintype.card K ≤ Measure.pi μ (N.successes σ) := by
  obtain ⟨σ, hσ, hs⟩ := (isDynamicallyControllable_iff_exists_isTotalStrategy hN).mp h
  refine ⟨σ, hσ, fun μ _ hμ => ?_⟩
  calc (1 - α) ^ Fintype.card K = ∏ _k : K, (1 - α) := by simp
    _ ≤ ∏ k, μ k (Icc (N.lower k) (N.upper k)) := by
      refine Finset.prod_le_prod fun k _ => tsub_le_iff_right.mpr ?_
      rw [← measure_univ (μ := μ k)]
      exact (measure_univ_le_add_compl _).trans
        (by gcongr; exact (hμ k _).trans (iSup_compl_Icc_le (hπ k)))
    _ = Measure.pi μ (univ.pi fun k => Icc (N.lower k) (N.upper k)) := (Measure.pi_pi μ _).symm
    _ ≤ _ := measure_mono fun ω hω => hs fun k => hω k (mem_univ k)

/-- **From possibility to probability in general**: if the profiles bound the probabilities of the
single durations and every duration with possibility above `α` is within the bounds, some strategy
fails with probability at most `n * α` for `n` links, however they depend on each other. -/
theorem IsDynamicallyControllable.exists_measure_compl_le_mul_of_possibility [Finite V] [Fintype K]
    (hN : N.WellFormed) (h : N.IsDynamicallyControllable r)
    (hπ : ∀ k d, α < π k d → N.lower k ≤ d ∧ d ≤ N.upper k) :
    ∃ σ, N.IsTotalStrategy σ r ∧ ∀ μ : Measure (K → G),
      (∀ k (S : Set G), μ {ω | ω k ∈ S} ≤ ⨆ d ∈ S, π k d) →
      μ (N.successes σ)ᶜ ≤ Fintype.card K * α := by
  obtain ⟨σ, hσ, hs⟩ := h.exists_measure_compl_le_sum hN
  refine ⟨σ, hσ, fun μ hμ => (hs μ).trans ?_⟩
  calc _ ≤ ∑ _k : K, α :=
        Finset.sum_le_sum fun k _ => (hμ k _).trans (iSup_compl_Icc_le (hπ k))
    _ = _ := by simp

end Possibility

/-! ### Possibility does not bound probability -/

/-- Two links from `0`, to `1` and to `2`, that must both end within one unit. -/
private def twoLinks : STNU (Fin 3) (Fin 2) ℤ where
  req i j := if i = 0 ∧ j ≠ 0 then (1 : ℤ) else ⊤
  act _ := 0
  tgt k := k.succ
  lower _ := 1
  upper _ := 1

private theorem wellFormed_twoLinks : twoLinks.WellFormed :=
  ⟨by simp [twoLinks], by simp [twoLinks], Fin.succ_injective 2⟩

/-- Duration `1` is fully possible, and duration `2` has possibility `1 / 2`. -/
private noncomputable def oneOrTwo (_ : Fin 2) (d : ℤ) : ℝ≥0∞ :=
  if d = 1 then 1 else if d = 2 then 2⁻¹ else 0

/-- Durations `1` and `2` have probability `1 / 2` each. -/
private noncomputable def coin (_ : Fin 2) : Measure ℤ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2

private instance (k : Fin 2) : IsProbabilityMeasure (coin k) :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

private theorem coin_le (k : Fin 2) (S : Set ℤ) : coin k S ≤ ⨆ d ∈ S, oneOrTwo k d := by
  by_cases h₁ : (1 : ℤ) ∈ S
  · exact prob_le_one.trans (le_iSup₂_of_le 1 h₁ (by simp [oneOrTwo]))
  · by_cases h₂ : (2 : ℤ) ∈ S
    · exact le_iSup₂_of_le 2 h₂ (by simp [coin, oneOrTwo, h₁, h₂])
    · simp [coin, h₁, h₂]

private theorem isDynamicallyControllable_twoLinks : twoLinks.IsDynamicallyControllable := by
  refine ⟨fun _ i => if i = 0 then 0 else 1, ⟨fun ω hω k => ?_, fun ω _ i j => ?_⟩, ?_⟩
  · have : ω k = 1 := le_antisymm (hω k).2 (hω k).1
    simp [twoLinks, this]
  · fin_cases i <;> fin_cases j <;> simp [twoLinks]
  · intro _ _ _ _ _ _ _; rfl

/-- **Possibility of failure does not bound its probability**, even for independent links. Here the
profiles bound the probabilities of the single durations, and some strategy fails with possibility
at most `1 / 2`, so its success has necessity at least `1 / 2`. But every strategy succeeds with
probability at most `1 / 4`. -/
theorem exists_possibility_le_and_measure_le :
    ∃ (N : STNU (Fin 3) (Fin 2) ℤ) (π : Fin 2 → ℤ → ℝ≥0∞) (μ : Fin 2 → Measure ℤ),
      (∀ k, IsProbabilityMeasure (μ k)) ∧ (∀ k S, μ k S ≤ ⨆ d ∈ S, π k d) ∧
      (∃ σ, N.IsTotalStrategy σ ∧ possibility π (N.successes σ)ᶜ ≤ 2⁻¹) ∧
      ∀ σ, N.IsTotalStrategy σ → Measure.pi μ (N.successes σ) ≤ 4⁻¹ := by
  refine ⟨twoLinks, oneOrTwo, coin, inferInstance, coin_le, ?_, fun σ hσ => ?_⟩
  · refine (exists_possibility_failure_le_iff (by simp) wellFormed_twoLinks fun k d => ?_).mpr
      isDynamicallyControllable_twoLinks
    have : d = 1 ↔ 1 ≤ d ∧ d ≤ 1 := by omega
    simp only [oneOrTwo, twoLinks, ← this]
    split_ifs <;> simp_all
  · have hsub : twoLinks.successes σ ⊆
        (univ.pi fun _ => Iic 1) ∪ (univ.pi fun _ => Ioi 0)ᶜ := by
      intro ω hω
      by_cases hp : ω ∈ univ.pi fun _ : Fin 2 => Ioi (0 : ℤ)
      · refine .inl fun k _ => ?_
        have h₁ := hσ.follows ω (fun k => hp k (mem_univ k)) k
        have h₂ : (σ ω k.succ : WithTop ℤ) ≤ σ ω 0 + (1 : ℤ) := by
          simpa [twoLinks] using hω 0 k.succ
        have h₃ : σ ω k.succ ≤ σ ω 0 + 1 := by exact_mod_cast h₂
        change σ ω k.succ = σ ω 0 + ω k at h₁
        change ω k ≤ 1
        omega
      · exact .inr hp
    have hpos : Measure.pi coin (univ.pi fun _ => Ioi 0)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Ioi),
        Measure.pi_pi]
      simp [coin, ENNReal.inv_two_add_inv_two]
    calc Measure.pi coin (twoLinks.successes σ)
        ≤ Measure.pi coin (univ.pi fun _ => Iic 1) +
          Measure.pi coin (univ.pi fun _ => Ioi 0)ᶜ :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = 2⁻¹ * 2⁻¹ := by
        rw [hpos, add_zero, Measure.pi_pi]
        simp [coin, sq]
      _ = 4⁻¹ := by
        rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num

end Cslib.Algorithms.TemporalNetworks.STNU
