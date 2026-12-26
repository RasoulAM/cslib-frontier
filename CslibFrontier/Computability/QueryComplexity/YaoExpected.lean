/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Randomized.DistributionalCost
import CslibFrontier.Probability.Minimax.ExpectedCost

/-!
# Expected-cost Yao minimax principle

For a total function on finitely many Boolean coordinates, there is a zero-error randomized
decision tree and an input distribution achieving matching upper and lower expected-query-cost
bounds. This is the saddle-witness form of [AroraBarak07], public draft Theorem 11.17, printed
page 216 / PDF 232. Its randomized cost is expected executed queries, not bounded-error depth.

`zeroErrorComplexity_eq_iSup_distributionalExpectedComplexity` proves the numerical equality;
`exists_optimal_expectedCost` supplies an optimal algorithm and a hard distribution, and
`exists_computes_distributionalCost_eq` supplies an optimal deterministic tree for each input law.

Apply `Probability.exists_expectedCost_minimax` to the subtype of everywhere-correct trees.
The minimal realized cost profiles form a finite antichain by Dickson's lemma. This allows
arbitrary output types and trees of unbounded depth, including repeated queries.

## Main definitions

* `Cslib.QueryComplexity.distributionalExpectedComplexity`: minimum distributional cost of an
  everywhere-correct deterministic tree.

## Main results

* `Cslib.QueryComplexity.zeroErrorComplexity_eq_iSup_distributionalExpectedComplexity`:
  expected-cost Yao equality.
* `Cslib.QueryComplexity.exists_optimal_expectedCost`: matching primal and dual witnesses.
* `Cslib.QueryComplexity.exists_computes_distributionalCost_eq`: deterministic minimum attainment.

## References

* [AroraBarak07], Definitions 11.13, 11.15–11.16 and Theorem 11.17, printed pages 215–216
  (public draft PDF pages 231–232).
-/

public section

namespace Cslib

open Convexity

namespace QueryComplexity

variable {ι β : Type*}

/-- The minimum expected executed-query cost of an everywhere-correct deterministic tree
under `ν`. This keeps zero error on all inputs, including inputs outside the support of `ν`.
Finiteness of the coordinates ensures that correct trees exist. -/
@[nolint unusedArguments]
noncomputable def distributionalExpectedComplexity [Finite ι]
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) : ℝ :=
  sInf {c | ∃ t : DecisionTree ι β, t.Computes f ∧ t.distributionalCost ν ≤ c}

private theorem correctTrees_nonempty [Finite ι] (f : (ι → Bool) → β) :
    Nonempty {t : DecisionTree ι β // t.Computes f} := by
  let := Fintype.ofFinite ι
  obtain ⟨t, ht, _⟩ := DecisionTree.exists_computes f
  exact ⟨t, ht⟩

private theorem distributionalExpectedComplexity_nonempty [Finite ι]
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    {c | ∃ t : DecisionTree ι β, t.Computes f ∧ t.distributionalCost ν ≤ c}.Nonempty := by
  obtain ⟨t, ht⟩ := correctTrees_nonempty f
  exact ⟨t.distributionalCost ν, t, ht, le_rfl⟩

/-- Any everywhere-correct deterministic tree bounds the distributional optimum. -/
theorem distributionalExpectedComplexity_le [Finite ι]
    {ν : StdSimplex ℝ (ι → Bool)} {f : (ι → Bool) → β}
    {t : DecisionTree ι β} {c : ℝ} (ht : t.Computes f) (hc : t.distributionalCost ν ≤ c) :
    distributionalExpectedComplexity ν f ≤ c :=
  csInf_le ⟨0, fun _ ⟨s, _, hs⟩ => (s.distributionalCost_nonneg ν).trans hs⟩ ⟨t, ht, hc⟩

/-- A common lower bound on all correct trees bounds the distributional optimum below. -/
theorem le_distributionalExpectedComplexity [Finite ι]
    {ν : StdSimplex ℝ (ι → Bool)} {f : (ι → Bool) → β} {c : ℝ}
    (hc : ∀ t : DecisionTree ι β, t.Computes f → c ≤ t.distributionalCost ν) :
    c ≤ distributionalExpectedComplexity ν f :=
  le_csInf (distributionalExpectedComplexity_nonempty ν f)
    fun _ ⟨t, ht, h⟩ => (hc t ht).trans h

/-- Each input distribution has a correct deterministic tree attaining its optimum. -/
theorem exists_computes_distributionalCost_eq [Finite ι]
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι β, t.Computes f ∧
      t.distributionalCost ν = distributionalExpectedComplexity ν f := by
  have := correctTrees_nonempty f
  obtain ⟨t, ht⟩ := Probability.exists_min_expectedCost
    (fun (t : {t : DecisionTree ι β // t.Computes f}) x => t.val.cost x) ν
  refine ⟨t, t.property, le_antisymm (le_distributionalExpectedComplexity ?_)
    (distributionalExpectedComplexity_le t.property le_rfl)⟩
  intro s hs
  rw [DecisionTree.distributionalCost_eq_sum, DecisionTree.distributionalCost_eq_sum]
  exact ht ⟨s, hs⟩

/-- **Expected-cost Yao witnesses** at the numerical zero-error complexity: an optimal
finite-support randomized algorithm and a hardest finite-support input distribution. -/
theorem exists_optimal_expectedCost [Finite ι] (f : (ι → Bool) → β) :
    ∃ (μ : RandomizedDecisionTree ι β) (ν : StdSimplex ℝ (ι → Bool)),
      μ.Computes 0 f ∧ (∀ x, μ.expectedCost x ≤ zeroErrorComplexity f) ∧
        ∀ t : DecisionTree ι β, t.Computes f →
          zeroErrorComplexity f ≤ t.distributionalCost ν := by
  have := correctTrees_nonempty f
  obtain ⟨v, ⟨⟨p, hp⟩, _⟩, ⟨⟨ν, hν⟩, _⟩⟩ := Probability.exists_expectedCost_minimax ℝ
    (fun (t : {t : DecisionTree ι β // t.Computes f}) x => t.val.cost x)
  let μ : RandomizedDecisionTree ι β := p.map Subtype.val
  have hμ : μ.Computes 0 f := by
    refine RandomizedDecisionTree.computes_zero_iff.mpr fun t ht => ?_
    obtain ⟨s, _, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact s.property
  have hupper (x) : μ.expectedCost x ≤ v := by
    unfold μ
    rw [RandomizedDecisionTree.expectedCost_map]
    exact hp x
  have hlower (t : DecisionTree ι β) (ht : t.Computes f) : v ≤ t.distributionalCost ν := by
    rw [DecisionTree.distributionalCost_eq_sum]
    exact hν ⟨t, ht⟩
  have hv : zeroErrorComplexity f = v := le_antisymm (zeroErrorComplexity_le hμ hupper) <|
    le_zeroErrorComplexity fun η c hη hc =>
      let ⟨t, ht, hcost⟩ := hη.exists_distributionalCost_le ν hc
      (hlower t ht).trans hcost
  exact ⟨μ, ν, hμ, fun x => (hupper x).trans_eq hv.symm, fun t ht => hv.trans_le (hlower t ht)⟩

/-- The averaging direction of expected-cost Yao: any input distribution lower-bounds the
worst-input expected cost of the optimal zero-error randomized algorithm. -/
theorem distributionalExpectedComplexity_le_zeroErrorComplexity [Finite ι]
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    distributionalExpectedComplexity ν f ≤ zeroErrorComplexity f := by
  obtain ⟨μ, _, hμ, hc, _⟩ := exists_optimal_expectedCost f
  obtain ⟨t, ht, hcost⟩ := hμ.exists_distributionalCost_le ν hc
  exact distributionalExpectedComplexity_le ht hcost

/-- Some input distribution attains the zero-error expected complexity. -/
theorem exists_distributionalExpectedComplexity_eq_zeroErrorComplexity [Finite ι]
    (f : (ι → Bool) → β) : ∃ ν : StdSimplex ℝ (ι → Bool),
    distributionalExpectedComplexity ν f = zeroErrorComplexity f := by
  obtain ⟨_, ν, _, _, hlower⟩ := exists_optimal_expectedCost f
  exact ⟨ν, le_antisymm (distributionalExpectedComplexity_le_zeroErrorComplexity ν f)
    (le_distributionalExpectedComplexity hlower)⟩

/-- **Expected-cost Yao's minimax principle**, Arora–Barak Theorem 11.17: zero-error
randomized expected complexity is the maximum optimized distributional expected complexity. -/
theorem zeroErrorComplexity_eq_iSup_distributionalExpectedComplexity [Finite ι]
    (f : (ι → Bool) → β) :
    zeroErrorComplexity f = ⨆ ν : StdSimplex ℝ (ι → Bool),
      distributionalExpectedComplexity ν f := by
  obtain ⟨ν, hν⟩ := exists_distributionalExpectedComplexity_eq_zeroErrorComplexity f
  exact le_antisymm (hν.symm.trans_le (le_ciSup
    ⟨zeroErrorComplexity f, Set.forall_mem_range.mpr fun ν =>
      distributionalExpectedComplexity_le_zeroErrorComplexity ν f⟩ ν))
    (ciSup_le fun ν => distributionalExpectedComplexity_le_zeroErrorComplexity ν f)

end QueryComplexity
end Cslib
