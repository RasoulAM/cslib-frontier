/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Randomized.Promise.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Computability.QueryComplexity.Randomized.Nisan
import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError

/-!
# Gap Majority in ordinary randomized decision trees

## Main definitions

* `Cslib.QueryComplexity.gapMajority`: distinguish at most a third of the bits being true from
  at least two thirds being true, with no constraint in between.

## Main results

* `Cslib.QueryComplexity.promiseRandomizedComplexity_gapMajority_eq_one`: the promise requires
  exactly one query at error `1/3`. Sampling a uniform coordinate suffices, and without a query
  the two constant inputs cannot be distinguished.
* `Cslib.QueryComplexity.div_three_add_one_le_three_mul_randomizedComplexity_of_gapMajority`:
  every total Boolean completion needs at least `(⌊n / 3⌋ + 1) / 3` queries at error `1/3`.

The lower bound uses the sensitive coordinates at a heaviest input labelled false by the
completion, rather than restricting to an OR subcube. Only ordinary bit queries are considered.

## References

* [Göös et al.][GoosHarmsRiazanovSofronovaSokolovYuan2026],
  *Pseudodeterministic Communication Complexity*, arXiv:2511.04794v2, §1 p. 1 and §2 p. 5
  (paragraph before Theorem 5).
-/

public section

open scoped NNReal

namespace Cslib.QueryComplexity

open BitString Complexity RandomizedDecisionTree

/-- Gap Majority on `n > 0` bits accepts weights at least `2n/3` and rejects weights at most
`n/3`. The comparisons are written without rounding by multiplying by three. -/
@[expose] def gapMajority (n : ℕ) (hn : 0 < n) : PromiseProblem (BitString n) where
  yes := {x | 2 * n ≤ 3 * weight x}
  no := {x | 3 * weight x ≤ n}
  disjoint := Set.disjoint_left.mpr fun x hy hl => by
    change 2 * n ≤ 3 * weight x at hy
    change 3 * weight x ≤ n at hl
    omega

private theorem threshold_solves_gapMajority {n : ℕ} (hn : 0 < n) {k : ℕ}
    (hlo : n / 3 < k) (hhi : 3 * k ≤ 2 * n + 2) :
    (gapMajority n hn).SolvedBy (threshold n k) := by
  constructor
  · intro x hx
    change 2 * n ≤ 3 * weight x at hx
    exact threshold_eq_true_iff.mpr (by omega)
  · intro x hx
    change 3 * weight x ≤ n at hx
    rw [threshold_apply, decide_eq_false_iff_not]
    omega

private theorem randomizedComplexityOn_gapMajority_le_one {n : ℕ} (hn : 0 < n)
    {f : BooleanFunction n} (hf : (gapMajority n hn).SolvedBy f) :
    randomizedComplexityOn (1 / 3) (gapMajority n hn).promise f ≤ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g (i : Fin n) : DecisionTree (Fin n) Bool := .node i (.leaf false) (.leaf true)
  have he (x : BitString n) (i : Fin n) : (g i).eval x = x i := by simp [g]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine (randomizedComplexityOn_le_depth (μ := uniformMixture g) ?_).trans ?_
  · intro x hx
    rw [errorProb_uniformMixture, Fintype.card_fin, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    rcases hx with hy | hl
    · have hyR : (2 : ℝ) * n ≤ 3 * (weight x : ℝ) := by
        exact_mod_cast (show 2 * n ≤ 3 * weight x from hy)
      simp only [he, hf.1 x hy, ne_eq, Bool.not_eq_true,
        card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
      rw [Nat.cast_sub (weight_le_length x), div_le_iff₀ hnR]
      linarith
    · have hlR : (3 : ℝ) * weight x ≤ n := by
        exact_mod_cast (show 3 * weight x ≤ n from hl)
      simp only [he, hf.2 x hl, ne_eq, Bool.not_eq_false]
      rw [← weight, div_le_iff₀ hnR]
      linarith
  · refine depth_le_iff.mpr fun t ht => ?_
    obtain ⟨i, rfl⟩ := exists_eq_of_mem_support_uniformMixture ht
    simp [g]

/-- Gap Majority has randomized promise query complexity exactly one at error `1/3`.
A depth-zero mixture has the same output distribution on the all-zero and all-one inputs,
which have opposite required answers. Use `promiseRandomizedComplexity_eq_of_solvedBy` to transfer
the equality to any total Boolean completion restricted to the promise. -/
theorem promiseRandomizedComplexity_gapMajority_eq_one {n : ℕ} (hn : 0 < n) :
    promiseRandomizedComplexity (1 / 3) (gapMajority n hn) = 1 := by
  classical
  let f := threshold n (n / 3 + 1)
  have hf : (gapMajority n hn).SolvedBy f := threshold_solves_gapMajority hn (by omega) (by omega)
  rw [promiseRandomizedComplexity_eq_of_solvedBy _ _ hf]
  refine le_antisymm (randomizedComplexityOn_gapMajority_le_one hn hf)
    (Nat.one_le_iff_ne_zero.mpr fun h₀ => ?_)
  let z : BitString n := fun _ => false
  let o : BitString n := fun _ => true
  have hz : z ∈ (gapMajority n hn).no := by
    change 3 * weight z ≤ n
    simp [z, weight]
  have ho : o ∈ (gapMajority n hn).yes := by
    change 2 * n ≤ 3 * weight o
    simp only [o, weight, eq_self, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨μ, hμ, hd⟩ :=
    exists_computesOn_depth_eq_randomizedComplexityOn (1 / 3) (gapMajority n hn).promise f
  have hsum : μ.errorProb f z + μ.errorProb f o = 1 := by
    calc
      _ = μ.weights.sum (fun _ w => w) := by
        simp only [errorProb_eq_sum, Finsupp.sum, ← Finset.sum_add_distrib, hf.2 z hz, hf.1 o ho]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht₀ := (depth_le_depth ht).trans_eq (hd.trans h₀)
        cases t with
        | leaf b => cases b <;> simp
        | node i t₀ t₁ =>
          simp only [DecisionTree.depth_node] at ht₀
          omega
      _ = 1 := μ.total
  have hzero := hμ z (Or.inr hz)
  have hone := hμ o (Or.inl ho)
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hzero hone
  linarith

/-- Every total Boolean completion of Gap Majority has randomized query complexity at least
`(⌊n / 3⌋ + 1) / 3` at error `1/3`. Choose a false input of greatest weight: setting any of
its remaining zero bits forces the output to become true. -/
theorem div_three_add_one_le_three_mul_randomizedComplexity_of_gapMajority
    {n : ℕ} (hn : 0 < n) {f : BooleanFunction n} (hf : (gapMajority n hn).SolvedBy f) :
    n / 3 + 1 ≤ 3 * randomizedComplexity (1 / 3) f := by
  classical
  have hzero : f (fun _ => false) = false :=
    hf.2 _ (by simp [gapMajority, weight])
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun x => f x = false)
    weight ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  have hx0 := (Finset.mem_filter.mp hx).2
  have hw : ¬2 * n ≤ 3 * weight x := fun hy => Bool.false_ne_true (hx0.symm.trans (hf.1 x hy))
  calc
    n / 3 + 1 ≤ (Finset.univ.filter fun i => x i = false).card := by
      rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
      omega
    _ ≤ sensitivity f := by
      refine card_le_sensitivity_of_forall_isSensitiveCoord (x := x) fun i hi => ?_
      have hi0 := (Finset.mem_filter.mp hi).2
      rw [IsSensitiveCoord, hi0, Bool.not_false]
      intro heq
      have hy : Function.update x i true ∈ Finset.univ.filter (fun y => f y = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hx0⟩
      have h := hmax _ hy
      rw [weight_update_true hi0] at h
      omega
    _ ≤ blockSensitivity f := sensitivity_le_blockSensitivity f
    _ ≤ 3 * randomizedComplexity (1 / 3) f := blockSensitivity_le_three_mul_randomizedComplexity f

private example :
    (fun i : Fin 6 => decide (i.val < 2)) ∈ (gapMajority 6 (by decide)).no ∧
      (fun i : Fin 6 => decide (i.val < 4)) ∈ (gapMajority 6 (by decide)).yes := by
  change 3 * weight (fun i : Fin 6 => decide (i.val < 2)) ≤ 6 ∧
    2 * 6 ≤ 3 * weight (fun i : Fin 6 => decide (i.val < 4))
  decide

private example :
    let x : BitString 4 := fun i => decide (i.val < 2)
    (gapMajority 4 (by decide)).SolvedBy (threshold 4 2) ∧
      (gapMajority 4 (by decide)).SolvedBy (threshold 4 3) ∧
      x ∉ (gapMajority 4 (by decide)).promise ∧ threshold 4 2 x ≠ threshold 4 3 x := by
  intro x
  refine ⟨threshold_solves_gapMajority (by decide) (by decide) (by decide),
    threshold_solves_gapMajority (by decide) (by decide) (by decide), ?_⟩
  change ¬(2 * 4 ≤ 3 * weight x ∨ 3 * weight x ≤ 4) ∧ threshold 4 2 x ≠ threshold 4 3 x
  decide

private example : randomizedComplexity (1 / 3) (threshold 1 1) = 1 := by
  have hlo := div_three_add_one_le_three_mul_randomizedComplexity_of_gapMajority (n := 1)
    (by decide) (threshold_solves_gapMajority (by decide) (k := 1) (by decide) (by decide))
  have hhi := DecisionTree.randomizedComplexity_le_card (ε := 1 / 3) (threshold 1 1)
  rw [Fintype.card_fin] at hhi
  omega

end Cslib.QueryComplexity
