/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Measure.Prod
import Cslib.Algorithms.Lean.Query.Sort.Insertion.Lemmas
import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.QueriedPairs
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-!
# Expected comparison cost of sorting

The names `Fin n` label fixed positions in the input. A uniform permutation specifies
which name has each rank. Only the comparison oracle sees the ranks. Once the algorithm's
random tape is fixed, its completed comparison-answer words encode the possible sorted
outputs without one encoding being a proper prefix of another.

This is the comparison-tree model of [Morin2019ODS], Theorem 11.6. Each internal node asks
which of two named keys is smaller, and each leaf returns the names in sorted order.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Cslib.Query

variable {α β : Type}

private def answers (oracle : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) β) : List Bool :=
  (LEQuery.queriedPairs oracle p).map fun (a, b) => oracle (.le a b)

private theorem eval_eq_of_answers_prefix
    (oracle oracle' : {ι : Type} → LEQuery α ι → ι) (p : FreeM (LEQuery α) β)
    (h : answers oracle p <+: answers oracle' p) : p.eval oracle = p.eval oracle' := by
  induction p with
  | pure x => rfl
  | lift_bind op next ih =>
    rcases op with ⟨a, b⟩
    simp only [answers, FreeM.bind_eq_bind, LEQuery.queriedPairs_liftBind, List.map_cons] at h
    obtain ⟨he, hp⟩ := List.cons_prefix_cons.mp h
    change (next (oracle (.le a b))).eval oracle = (next (oracle' (.le a b))).eval oracle'
    rw [← he] at hp ⊢
    exact ih _ hp

private theorem log_factorial_le_average_comparisons {n : ℕ}
    (p : FreeM (LEQuery (Fin n)) (List (Fin n)))
    (hs : ∀ σ : Equiv.Perm (Fin n),
      p.eval (LEQuery.keyOracle σ.symm) = (List.finRange n).map σ) :
    Real.logb 2 (n.factorial : ℝ) ≤
      (∑ σ : Equiv.Perm (Fin n), (p.countQueries (LEQuery.keyOracle σ.symm) : ℝ)) /
        n.factorial := by
  classical
  let enc (σ : Equiv.Perm (Fin n)) := answers (LEQuery.keyOracle σ.symm) p
  have hdecode (σ τ : Equiv.Perm (Fin n)) (h : enc σ <+: enc τ) : σ = τ := by
    have he := eval_eq_of_answers_prefix (LEQuery.keyOracle σ.symm) (LEQuery.keyOracle τ.symm) p h
    rw [hs σ, hs τ] at he
    exact Equiv.ext fun i => List.map_inj_left.mp he i (List.mem_finRange i)
  let u := Probability.PMF.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin n)))
    Finset.univ_nonempty
  have hinj : Set.InjOn enc u.support := fun σ _ τ _ h => hdecode σ τ (h ▸ List.prefix_rfl)
  have hpf : InformationTheory.IsPrefixFree (enc '' u.support) := by
    rintro _ ⟨σ, -, rfl⟩ _ ⟨τ, -, rfl⟩ h
    exact congrArg enc (hdecode σ τ h)
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  calc
    Real.logb 2 (n.factorial : ℝ) = Probability.PMF.entropy u := by
      dsimp only [u]
      rw [Probability.PMF.entropy_uniformOfFinset, Finset.card_univ, hcard]
    _ ≤ ∑ σ, (u σ).toReal * ((enc σ).length : ℝ) :=
      Probability.Coding.entropy_le_expected_length_of_isPrefixFree u enc hinj hpf
    _ = _ := by
      simp only [u, Probability.PMF.uniformOfFinset_apply, Finset.mem_univ, ite_true,
        Finset.card_univ, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, enc, answers,
        List.length_map, LEQuery.length_queriedPairs]
      rw [← Finset.mul_sum, div_eq_inv_mul]

/-- A comparison sort of `n` distinct opaque keys uses at least `log₂(n!)` comparisons in
expectation. The tape has probability law `μ`; the independent input order is uniform over
the permutations of the fixed key names. For almost every tape, its program sorts all orders.
The reached comparison count must be a.e. measurable under the product law. Its expectation
may be infinite. -/
theorem log_factorial_le_expected_comparisons {n : ℕ} {Tape : Type*} [MeasurableSpace Tape]
    (μ : Measure Tape) [IsProbabilityMeasure μ]
    (sort : Tape → FreeM (LEQuery (Fin n)) (List (Fin n)))
    (hs : ∀ᵐ tape ∂μ, ∀ σ : Equiv.Perm (Fin n),
      (sort tape).eval (LEQuery.keyOracle σ.symm) = (List.finRange n).map σ) :
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let input := (Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let cost : Tape × Equiv.Perm (Fin n) → ℝ≥0∞ := fun p =>
      (sort p.1).countQueries (LEQuery.keyOracle p.2.symm)
    AEMeasurable cost (μ.prod input) →
      ENNReal.ofReal (Real.logb 2 (n.factorial : ℝ)) ≤ ∫⁻ p, cost p ∂μ.prod input := by
  intro input cost hcost
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hmass (σ : Equiv.Perm (Fin n)) : input {σ} = (n.factorial : ℝ≥0∞)⁻¹ := by
    dsimp only [input]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
  rw [lintegral_prod cost hcost]
  calc
    ENNReal.ofReal (Real.logb 2 (n.factorial : ℝ)) =
        ∫⁻ _ : Tape, ENNReal.ofReal (Real.logb 2 (n.factorial : ℝ)) ∂μ := by
      rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono_ae (hs.mono fun tape ht => by
      rw [lintegral_fintype]
      simp only [hmass, cost]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      have h := ENNReal.ofReal_le_ofReal (log_factorial_le_average_comparisons (sort tape) ht)
      rw [ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at h
      simpa only [ENNReal.ofReal_natCast] using h)

open scoped Asymptotics

/-- The lower bound `log₂(n!)` differs from `n log₂(n)` by at most a linear term. -/
theorem log_factorial_error_isBigO :
    (fun n : ℕ => (n : ℝ) * Real.logb 2 n - Real.logb 2 (n.factorial : ℝ)) =O[Filter.atTop]
      fun n => (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (1 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  have hlower : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    simpa only [Real.sum_log_eq_log_factorial] using Real.le_sum_log_nat n
  calc
    ‖(n : ℝ) * Real.logb 2 n - Real.logb 2 (n.factorial : ℝ)‖ =
        ((n : ℝ) * Real.log n - Real.log (n.factorial : ℝ)) / Real.log 2 := by
      simp only [Real.norm_eq_abs, Real.logb, ← mul_div_assoc, ← sub_div]
      exact abs_of_nonneg (div_nonneg (sub_nonneg.mpr hupper) hbase.le)
    _ ≤ (n : ℝ) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) hbase.le
    _ = 1 / Real.log 2 * ‖(n : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, div_eq_inv_mul]

private example :
    letI : MeasurableSpace Unit := ⊤
    letI : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
    let input := (Probability.PMF.uniformOfFintype (Equiv.Perm (Fin 2))).toMeasure
    ENNReal.ofReal (Real.logb 2 ((2 : ℕ).factorial : ℝ)) ≤
      ∫⁻ p : Unit × Equiv.Perm (Fin 2),
        ((insertionSort (List.finRange 2)).countQueries (LEQuery.keyOracle p.2.symm) : ℝ≥0∞)
        ∂(Measure.dirac ()).prod input := by
  intro input
  let _ : MeasurableSpace Unit := ⊤
  let _ : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  apply log_factorial_le_expected_comparisons (Measure.dirac ()) (fun _ =>
    insertionSort (List.finRange 2))
  · refine Filter.Eventually.of_forall fun _ σ => ?_
    let r (a b : Fin 2) : Prop := σ.symm a ≤ σ.symm b
    let _ : DecidableRel r := fun a b => inferInstanceAs (Decidable (σ.symm a ≤ σ.symm b))
    let _ : Std.Total r := ⟨fun a b => le_total (σ.symm a) (σ.symm b)⟩
    let _ : IsTrans (Fin 2) r := ⟨fun _ _ _ h h' => le_trans h h'⟩
    let _ : Std.Antisymm r := ⟨fun _ _ h h' => σ.symm.injective (le_antisymm h h')⟩
    let oracle : {ι : Type} → LEQuery (Fin 2) ι → ι := LEQuery.keyOracle σ.symm
    have hs := insertionSort_isSort.sorted (List.finRange 2) oracle r (fun _ _ => rfl)
    have hp := insertionSort_isSort.perm (List.finRange 2) oracle
    apply (hp.trans σ.map_finRange_perm.symm).eq_of_pairwise' hs
    rw [List.pairwise_map]
    exact (List.pairwise_le_finRange 2).imp fun h => by
      simpa only [r, Equiv.symm_apply_apply] using h
  · exact Measurable.of_discrete.aemeasurable

end Cslib.Query
