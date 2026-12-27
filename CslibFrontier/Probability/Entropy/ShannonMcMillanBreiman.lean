/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.InfinitePast
public import CslibFrontier.Probability.Entropy.MarkovApproximation
import CslibFrontier.Probability.Entropy.NoGapRate
import CslibFrontier.Probability.Entropy.Sandwich
import CslibFrontier.Probability.PMF.ToMeasure

/-!
# The Shannon–McMillan–Breiman theorem

The Shannon–McMillan–Breiman theorem, or general asymptotic equipartition property, says that for
a stationary ergodic process with a finite alphabet, `-(1/n) log p(X₀, …, Xₙ₋₁)` converges almost
surely to the entropy rate `H` ([CoverThomas2006], Theorem 16.8.1). This file proves it for the
two-sided process of a `StationarySource` whose shift is ergodic.

The proof is Cover and Thomas's sandwich, (16.180)–(16.186). From above, the `k`-th order Markov
approximation `pₖ` of (16.180) can beat the true probability only by a subexponential factor
((16.197), the merged sandwich lemma), and `-(1/n) log pₖ → Hₖ` (Lemma 16.8.1, (16.187)). From
below, the same holds for the product of the conditional probabilities given the infinite past
((16.198)), and `-(1/n) log` of that product tends to `H∞` ((16.188)). Then `Hₖ → H` and
`H∞ = H` (Lemma 16.8.2) close the sandwich.

Two steps differ from the book.
* The Markov approximations of the blocks of length `n ≥ k` add up to at most `1`, the bound
  `pₖ(A) ≤ 1` of (16.201)–(16.202) used in the proof of (16.197).
* For (16.198), the book compares the block's probability with its conditional probability given
  the past, which it equates with the product of one-letter conditional probabilities by the
  chain rule (16.191). Here the product is compared directly:
  `E[f(X₀ … Xₙ₋₁) / ∏_{i < n} p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …)] ≤ ∑ f`, by conditioning on the letters before
  `n - 1`, then before `n - 2`, and so on: the tower property behind (16.203)–(16.206).

## Main results

* `Cslib.Probability.StationarySource.ae_tendsto_neg_logb_block`: **the Shannon–McMillan–Breiman
  theorem** ([CoverThomas2006], Theorem 16.8.1, (16.179)).
* `Cslib.Probability.StationarySource.ae_eventually_log_markovApprox_div_block_le`: the first half
  of the sandwich lemma, (16.197), for the Markov approximations.
* `Cslib.Probability.StationarySource.ae_eventually_log_block_div_prod_condProbPast_le`: the second
  half, (16.198), for the product of the conditional probabilities given the infinite past.
* `Cslib.Probability.StationarySource.lintegral_mul_prod_inv_condProbPast_le`: the expectation
  bound behind it, (16.203)–(16.206).
* `Cslib.Probability.StationarySource.sum_markovApprox_le_one`: the Markov approximation is a
  sub-probability, (16.201)–(16.202).

## References

* [CoverThomas2006] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed.,
  §16.8, pp. 644–649.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Cslib.Probability.StationarySource

section Past

variable {α : Type*} [MeasurableSpace α]

/-- The letter at position `j` is known from the letters before any later position. -/
private lemma measurable_apply_pastSigma {i j : ℤ} (h : j < i) :
    Measurable[pastSigma i] fun x : ℤ → α => x j := by
  rw [pastSigma_def]
  exact (show Measurable fun y : Set.Iio i → α => y ⟨j, h⟩ from measurable_pi_apply _).comp
    (comap_measurable _)

/-- The letters before `i` are among the letters before any later position. -/
private lemma pastSigma_mono {i i' : ℤ} (h : i ≤ i') : pastSigma (α := α) i ≤ pastSigma i' := by
  simp only [pastSigma_def i, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  exact iSup_le fun j => (measurable_apply_pastSigma (lt_of_lt_of_le j.property h)).comap_le

/-- The block `(X₀, …, Xₙ₋₁)` of a two-sided sequence. -/
private abbrev firstBlock (n : ℕ) (x : ℤ → α) : Fin n → α := fun j => x j

private lemma measurable_firstBlock (n : ℕ) : Measurable[pastSigma n] (firstBlock (α := α) n) := by
  refine measurable_iff_comap_le.2 ?_
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_le fun j => (measurable_apply_pastSigma (by simp)).comap_le

end Past

section Markov

/-! ### The Markov approximation is a sub-probability -/

variable {α : Type*} [Fintype α] (S : StationarySource α)

/-- The conditional probabilities of the next letter, given a block, add up to at most `1`. -/
private lemma sum_condProb_snoc_le_one (k : ℕ) (w : Fin k → α) :
    ∑ a : α, S.condProb k (Fin.snoc w a : Fin (k + 1) → α) ≤ 1 := by
  have hsum : (S.block k w).toReal =
      ∑ a : α, (S.block (k + 1) (Fin.snoc w a : Fin (k + 1) → α)).toReal := by
    rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ _, ← S.map_init k, PMF.map_apply,
      tsum_fintype, ← Fintype.sum_equiv (Fin.snocEquiv fun _ => α) _ _ fun _ => rfl,
      Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (Fintype.sum_eq_single w fun y hy =>
      ite_eq_right_of_eq_false _ _ (eq_false fun h => ?_)).trans
      (ite_eq_left_of_eq_true _ _ (eq_true (Fin.init_snoc (α := fun _ => α) a w).symm))
    exact hy (h.trans (Fin.init_snoc (α := fun _ => α) a y)).symm
  simp_rw [condProb_eq, Fin.init_snoc, ← Finset.sum_div, ← hsum]
  exact div_self_le_one _

omit [Fintype α] in
private lemma condProb_nonneg (k : ℕ) (x : Fin (k + 1) → α) : 0 ≤ S.condProb k x := by
  rw [condProb_eq]; positivity

omit [Fintype α] in
private lemma markovApprox_nonneg (k : ℕ) (x : ℕ → α) (n : ℕ) : 0 ≤ S.markovApprox k x n := by
  rw [markovApprox_eq]
  exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ => S.condProb_nonneg k _)

omit [Fintype α] in
/-- For `n ≥ k`, the `k`-th order Markov approximation reads only the first `n` letters. -/
private lemma markovApprox_congr {k n : ℕ} (hk : k ≤ n) {x x' : ℕ → α} (h : ∀ j < n, x j = x' j) :
    S.markovApprox k x n = S.markovApprox k x' n := by
  rw [markovApprox_eq, markovApprox_eq]
  congr 1
  · congr 2; funext j; have := j.isLt; exact h j (by omega)
  · refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_Ico.1 hi
    congr 1; funext j; have := j.isLt; exact h _ (by omega)

omit [Fintype α] in
private lemma markovApprox_succ {k n : ℕ} (hk : k ≤ n) (x : ℕ → α) :
    S.markovApprox k x (n + 1) = S.markovApprox k x n * S.condProb k fun j => x (n - k + j) := by
  rw [markovApprox_eq, markovApprox_eq, Finset.prod_Ico_succ_top hk, mul_assoc]

omit [Fintype α] in
private lemma extend_val_of_lt {n : ℕ} (y : Fin n → α) {a₀ : α} {i : ℕ} (hi : i < n) :
    Function.extend Fin.val y (fun _ => a₀) i = y ⟨i, hi⟩ :=
  Fin.val_injective.extend_apply y _ ⟨i, hi⟩

/-- **The Markov approximation is a sub-probability** (Cover and Thomas, (16.201)–(16.202)): for
`n ≥ k`, the `k`-th order Markov approximations of the blocks of length `n` add up to at most
`1`. -/
theorem sum_markovApprox_le_one {k n : ℕ} (hk : k ≤ n) (a₀ : α) :
    ∑ y : Fin n → α, S.markovApprox k (Function.extend Fin.val y fun _ => a₀) n ≤ 1 := by
  induction n, hk using Nat.le_induction with
  | base =>
    have h (y : Fin k → α) :
        S.markovApprox k (Function.extend Fin.val y fun _ => a₀) k = (S.block k y).toReal := by
      rw [markovApprox_eq, Finset.Ico_self, Finset.prod_empty, mul_one]
      congr 3; funext j; exact extend_val_of_lt _ j.isLt
    simp_rw [h]
    have h1 := (S.block k).tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum fun y _ => PMF.apply_ne_top _ _, h1, ENNReal.toReal_one]
  | succ n hk ih =>
    set w : (Fin n → α) → Fin k → α := fun y j => y ⟨n - k + j, by omega⟩
    have h (y : Fin n → α) (a : α) :
        S.markovApprox k (Function.extend Fin.val (Fin.snoc y a) fun _ => a₀) (n + 1) =
          S.markovApprox k (Function.extend Fin.val y fun _ => a₀) n *
            S.condProb k (Fin.snoc (w y) a) := by
      rw [S.markovApprox_succ hk, S.markovApprox_congr hk fun j hj => ?_]
      · congr 2
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [extend_val_of_lt _ (by simp only [Fin.val_last]; omega), Fin.snoc_last]
          convert Fin.snoc_last (α := fun _ => α) a y using 2
          exact Fin.ext (by simp only [Fin.val_last]; omega)
        · have : n - k + (j : ℕ) < n := by omega
          rw [extend_val_of_lt _ (by simp only [Fin.val_castSucc]; omega), Fin.snoc_castSucc]
          exact Fin.snoc_castSucc (α := fun _ => α) (i := ⟨_, this⟩) ..
      · rw [extend_val_of_lt _ (show j < n + 1 by omega), extend_val_of_lt _ hj]
        exact Fin.snoc_castSucc (α := fun _ => α) (i := ⟨j, hj⟩) ..
    rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => α) _ _ fun _ => rfl, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Fin.snocEquiv_apply, h, ← Finset.mul_sum]
    calc ∑ y, S.markovApprox k (Function.extend Fin.val y fun _ => a₀) n *
          ∑ a, S.condProb k (Fin.snoc (w y) a)
        ≤ ∑ y, S.markovApprox k (Function.extend Fin.val y fun _ => a₀) n * 1 :=
          Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (S.sum_condProb_snoc_le_one k _) (S.markovApprox_nonneg ..)
      _ ≤ 1 := by simpa using ih

end Markov

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (S : StationarySource α)

section Countable

variable [Countable α]

private lemma map_twoSided_firstBlock (n : ℕ) :
    S.twoSided.map (firstBlock n) = (S.block n).toMeasure := by
  simpa [firstBlock] using S.map_twoSided_block 0 n

/-- The stationary source of the two-sided process, read off its letters `X₀, X₁, …`, is the
source itself. -/
theorem ofMeasurePreserving_shift (hT : MeasurePreserving shift S.twoSided S.twoSided) :
    ofMeasurePreserving hT (measurable_pi_apply 0) = S := by
  ext1
  funext n
  apply PMF.toMeasure_injective
  rw [toMeasure_block_ofMeasurePreserving, ← S.map_twoSided_firstBlock n]
  congr 1
  funext x i
  simp [processBlock_apply, shift_iterate_apply]

/-- Almost surely, every window of the two-sided process has positive probability. -/
private lemma ae_forall_block_window_ne_zero :
    ∀ᵐ x ∂S.twoSided, ∀ (a N : ℕ), S.block N (fun i => x (a + i)) ≠ 0 := by
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun N => ?_
  have hm : Measurable fun (x : ℤ → α) (i : Fin N) => x (a + i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h := Cslib.Probability.PMF.ae_mem_support (S.block N)
  rw [← S.map_twoSided_block a N] at h
  exact ae_of_ae_map hm.aemeasurable h

end Countable

section InfinitePast

/-! ### The product of the conditional probabilities given the past -/

variable [Fintype α]

/-- `p(Xᵢ | Xᵢ₋₁, …)` is known from the letters before `i + 1`. -/
private lemma measurable_condProbPast (i : ℤ) :
    Measurable[pastSigma (i + 1)] (S.condProbPast i) := by
  have e : S.condProbPast i = fun x => ∑ a, {y : ℤ → α | y i = a}.indicator
      (S.twoSided[{y : ℤ → α | y i = a}.indicator fun _ => (1 : ℝ) | pastSigma i]) x := by
    funext x
    rw [condProbPast_eq, Fintype.sum_eq_single (x i) fun b hb =>
      Set.indicator_of_notMem (fun (h : x i = b) => hb h.symm) _]
    exact (Set.indicator_of_mem (show x ∈ {y : ℤ → α | y i = x i} from rfl) _).symm
  rw [e]
  refine Finset.measurable_sum _ fun a _ => Measurable.indicator
    (stronglyMeasurable_condExp.measurable.mono (pastSigma_mono (by omega)) le_rfl) ?_
  exact measurable_apply_pastSigma (α := α) (by omega) (measurableSet_singleton a)

/-- **The product of the one-letter conditional probabilities is a sub-density**
(Cover and Thomas, (16.203)–(16.206)). For every `f ≥ 0` on blocks of length `n`,
`E[f(X₀ … Xₙ₋₁) / ∏_{i < n} p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …)] ≤ ∑_y f(y)`. -/
theorem lintegral_mul_prod_inv_condProbPast_le (n : ℕ) (f : (Fin n → α) → ℝ≥0∞) :
    ∫⁻ x, f (fun j => x j) * ∏ i : Fin n, (ENNReal.ofReal (S.condProbPast i x))⁻¹ ∂S.twoSided ≤
      ∑ y, f y := by
  induction n with
  | zero =>
    have h0 (x : ℤ → α) : (fun j : Fin 0 => x j) = default := Subsingleton.elim _ _
    simp [h0]
  | succ n ih =>
    set W : (ℤ → α) → ℝ≥0∞ := fun x => ∏ i : Fin n, (ENNReal.ofReal (S.condProbPast i x))⁻¹
    set c : α → (ℤ → α) → ℝ :=
      fun a => S.twoSided[{y : ℤ → α | y n = a}.indicator fun _ => (1 : ℝ) | pastSigma n]
    have hW : Measurable[pastSigma n] W := Finset.measurable_prod _ fun i _ =>
      ((S.measurable_condProbPast i).mono (pastSigma_mono (by omega)) le_rfl).ennreal_ofReal.inv
    have hA (a : α) : MeasurableSet {y : ℤ → α | y n = a} :=
      show MeasurableSet ((fun y : ℤ → α => y n) ⁻¹' {a}) from
        measurable_pi_apply _ (measurableSet_singleton a)
    have hsplit (x : ℤ → α) :
        f (fun j => x j) * ∏ i : Fin (n + 1), (ENNReal.ofReal (S.condProbPast i x))⁻¹ =
          ∑ a, {y : ℤ → α | y n = a}.indicator (fun x =>
            f (Fin.snoc (firstBlock n x) a) * W x * (ENNReal.ofReal (c a x))⁻¹) x := by
      rw [Fintype.sum_eq_single (x n) fun b hb =>
        Set.indicator_of_notMem (fun (h : x n = b) => hb h.symm) _,
        Set.indicator_of_mem (show x ∈ {y : ℤ → α | y n = x n} from rfl), Fin.prod_univ_castSucc]
      have hY : (fun j : Fin (n + 1) => x j) = Fin.snoc (firstBlock n x) (x n) := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp
        · simp [firstBlock]
      simp only [hY, Fin.val_castSucc, Fin.val_last, condProbPast_eq, W, c, mul_assoc]
    set F : α → (ℤ → α) → ℝ≥0∞ := fun a x => f (Fin.snoc (firstBlock n x) a)
    have hF (a : α) : Measurable[pastSigma n] (F a) :=
      (measurable_of_countable fun y : Fin n → α => f (Fin.snoc y a)).comp
        (measurable_firstBlock n)
    have hc (a : α) : Measurable[pastSigma n] fun x => (ENNReal.ofReal (c a x))⁻¹ :=
      stronglyMeasurable_condExp.measurable.ennreal_ofReal.inv
    simp_rw [hsplit]
    rw [lintegral_finsetSum (f := fun a x => {y : ℤ → α | y n = a}.indicator (fun x =>
      F a x * W x * (ENNReal.ofReal (c a x))⁻¹) x) _ fun a _ =>
      ((((hF a).mul hW).mul (hc a)).mono (pastSigma_le n) le_rfl).indicator (hA a)]
    calc ∑ a, ∫⁻ x, {y : ℤ → α | y n = a}.indicator (fun x => F a x * W x *
          (ENNReal.ofReal (c a x))⁻¹) x ∂S.twoSided
        ≤ ∑ a, ∫⁻ x, F a x * W x ∂S.twoSided := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [lintegral_indicator (hA a), setLIntegral_eq_lintegral_condExp_mul (pastSigma_le n)
            (hA a) (h := fun x => F a x * W x * (ENNReal.ofReal (c a x))⁻¹)
            (((hF a).mul hW).mul (hc a))]
          refine lintegral_mono fun x => ?_
          rw [mul_comm, mul_assoc]
          exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)
      _ = ∫⁻ x, (∑ a, f (Fin.snoc (fun j : Fin n => x j) a)) * W x ∂S.twoSided := by
          rw [← lintegral_finsetSum (f := fun a x => F a x * W x) _ fun a _ =>
            ((hF a).mul hW).mono (pastSigma_le n) le_rfl]
          simp_rw [Finset.sum_mul]
          rfl
      _ ≤ ∑ y : Fin n → α, ∑ a, f (Fin.snoc y a) := ih fun y => ∑ a, f (Fin.snoc y a)
      _ = ∑ z, f z := by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type',
            ← Fintype.sum_equiv (Fin.snocEquiv fun _ => α) _ _ fun _ => rfl]
          simp [Fin.snocEquiv_apply]

/-- **The sandwich lemma, second half, for the infinite past** (Cover and Thomas, Lemma 16.8.3,
(16.198)): almost surely
`(1/n) log (p(X₀ … Xₙ₋₁) / ∏_{i < n} p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …)) ≤ ε` for all large `n`, for every
`ε > 0`. -/
theorem ae_eventually_log_block_div_prod_condProbPast_le :
    ∀ᵐ x ∂S.twoSided, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log ((S.block n fun j => x j).toReal /
        ∏ i ∈ Finset.range n, S.condProbPast i x) ≤ ε := by
  set Z : ℕ → (ℤ → α) → ℝ≥0∞ := fun n x =>
    S.block n (fun j => x j) * ∏ i : Fin n, (ENNReal.ofReal (S.condProbPast i x))⁻¹
  have hZ (n : ℕ) : Measurable[pastSigma n] (Z n) :=
    ((measurable_of_countable fun y : Fin n → α => S.block n y).comp
      (measurable_firstBlock n)).mul (Finset.measurable_prod _ fun i _ =>
        ((S.measurable_condProbPast i).mono (pastSigma_mono (by omega)) le_rfl).ennreal_ofReal.inv)
  have h1 (n : ℕ) : ∫⁻ x, Z n x ∂S.twoSided ≤ 1 :=
    (S.lintegral_mul_prod_inv_condProbPast_le n fun y => S.block n y).trans_eq
      (by simpa using (S.block n).tsum_coe)
  filter_upwards [ae_eventually_log_le_of_lintegral_le_one
    (fun n => ((hZ n).mono (pastSigma_le n) le_rfl).aemeasurable) h1,
    ae_all_iff.2 S.ae_condProbPast_pos] with x hx hpos ε hε
  refine (hx ε hε).mono fun n hn => ?_
  convert hn using 3
  simp only [Z, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hpos _).le, div_eq_mul_inv, Finset.prod_inv_distrib,
    Fin.prod_univ_eq_prod_range (fun i : ℕ => S.condProbPast i x)]

end InfinitePast

/-! ### The theorem -/

/-- `-(1/n) log₂ v ≤ -(1/n) log₂ u + ε / log 2` from `(1/n) log (u / v) ≤ ε`. -/
private lemma neg_logb_le_of_log_div_le {u v ε : ℝ} (n : ℕ) (hu : 0 < u) (hv : 0 < v)
    (h : (n : ℝ)⁻¹ * Real.log (u / v) ≤ ε) :
    -(n : ℝ)⁻¹ * Real.logb 2 v ≤ -(n : ℝ)⁻¹ * Real.logb 2 u + ε / Real.log 2 := by
  have h2 := Real.log_pos one_lt_two
  have e : -(n : ℝ)⁻¹ * Real.logb 2 v - -(n : ℝ)⁻¹ * Real.logb 2 u =
      (n : ℝ)⁻¹ * Real.log (u / v) / Real.log 2 := by
    rw [Real.log_div hu.ne' hv.ne', Real.logb, Real.logb]; ring
  have := div_le_div_of_nonneg_right h h2.le
  linarith

/-- **The sandwich lemma, first half, for the Markov approximations** (Cover and Thomas,
Lemma 16.8.3, (16.197)): almost surely
`(1/n) log (pₖ(X₀ … Xₙ₋₁) / p(X₀ … Xₙ₋₁)) ≤ ε` for all large `n`, for every `ε > 0`. -/
theorem ae_eventually_log_markovApprox_div_block_le [Finite α] (k : ℕ) :
    ∀ᵐ x ∂S.twoSided, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log (S.markovApprox k (fun i => x i) n /
        (S.block n fun j => x j).toReal) ≤ ε := by
  have := Fintype.ofFinite α
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact .of_forall fun x => isEmptyElim (x 0)
  have hY (n : ℕ) : Measurable (firstBlock (α := α) n) :=
    (measurable_firstBlock n).mono (pastSigma_le n) le_rfl
  set q : (n : ℕ) → (Fin n → α) → ℝ≥0∞ := fun n y =>
    if k ≤ n then ENNReal.ofReal (S.markovApprox k (Function.extend Fin.val y fun _ => a₀) n)
    else S.block n y
  have hq (n : ℕ) : ∑' y, q n y ≤ 1 := by
    by_cases hk : k ≤ n
    · simp only [q, hk, ↓reduceIte, tsum_fintype]
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => S.markovApprox_nonneg ..]
      exact ENNReal.ofReal_le_one.2 (S.sum_markovApprox_le_one hk a₀)
    · simp only [q, hk, ↓reduceIte, PMF.tsum_coe, le_refl]
  filter_upwards [ae_eventually_log_div_le hY hq] with x hx ε hε
  filter_upwards [hx ε hε, eventually_ge_atTop k] with n hn hk
  have hfib : S.twoSided.real (firstBlock n ⁻¹' {firstBlock n x}) =
      (S.block n fun j => x j).toReal := by
    rw [measureReal_def, ← Measure.map_apply (hY n) (measurableSet_singleton _),
      S.map_twoSided_firstBlock n, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hq' : (q n (firstBlock n x)).toReal = S.markovApprox k (fun i => x i) n := by
    simp only [q, hk, ↓reduceIte, ENNReal.toReal_ofReal (S.markovApprox_nonneg ..)]
    exact S.markovApprox_congr hk fun j hj => extend_val_of_lt _ hj
  rwa [hfib, hq'] at hn

/-- **The Shannon–McMillan–Breiman theorem** (Cover and Thomas, Theorem 16.8.1, (16.179)): if
the shift is ergodic for the two-sided process of a stationary source with a finite alphabet,
then almost surely `-(1/n) log₂ p(X₀, …, Xₙ₋₁) → H`, the entropy rate. -/
theorem ae_tendsto_neg_logb_block [Finite α] (hE : Ergodic shift S.twoSided) :
    ∀ᵐ x ∂S.twoSided, Tendsto (fun n : ℕ => -(n : ℝ)⁻¹ *
        Real.logb 2 (S.block n fun j => x j).toReal) atTop (𝓝 S.entropyRate) := by
  have := Fintype.ofFinite α
  have hS := S.ofMeasurePreserving_shift hE.toMeasurePreserving
  have hM (k : ℕ) : ∀ᵐ x ∂S.twoSided, Tendsto (fun n : ℕ => -(n : ℝ)⁻¹ *
      Real.logb 2 (S.markovApprox k (fun i => x i) n)) atTop (𝓝 (S.nextLetterEntropy k)) := by
    have h := ae_tendsto_neg_logb_markovApprox hE (measurable_pi_apply (0 : ℤ)) k
    rw [hS] at h
    simpa [shift_iterate_apply] using h
  have hP := S.ae_tendsto_neg_logb_prod_condProbPast hE
  rw [← S.entropyRate_eq_entropyInfinitePast] at hP
  have h2 := Real.log_pos one_lt_two
  filter_upwards [ae_all_iff.2 hM, ae_all_iff.2 S.ae_eventually_log_markovApprox_div_block_le,
    S.ae_eventually_log_block_div_prod_condProbPast_le, hP, ae_all_iff.2 S.ae_condProbPast_pos,
    S.ae_forall_block_window_ne_zero] with x hMx hUx hLx hPx hpos hB
  have hwin (a N : ℕ) : 0 < (S.block N fun j : Fin N => x ((a + j : ℕ) : ℤ)).toReal :=
    ENNReal.toReal_pos (by simpa using hB a N) (PMF.apply_ne_top _ _)
  have hblock (n : ℕ) : 0 < (S.block n fun j => x j).toReal := by simpa using hwin 0 n
  have hmarkov (k n : ℕ) : 0 < S.markovApprox k (fun i => x i) n := by
    rw [markovApprox_eq]
    refine mul_pos (hblock k) (Finset.prod_pos fun i _ => ?_)
    rw [condProb_eq]
    exact div_pos (hwin (i - k) (k + 1)) (hwin (i - k) k)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set δ := (S.entropyRate - a) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    filter_upwards [hLx (δ * Real.log 2) (by positivity),
      (tendsto_order.1 hPx).1 (a + δ) (by simp only [δ]; linarith)] with n hn hn'
    have := neg_logb_le_of_log_div_le n (hblock n) (Finset.prod_pos fun (i : ℕ) _ => hpos i) hn
    rw [mul_div_cancel_right₀ _ h2.ne'] at this
    linarith
  · set δ := (b - S.entropyRate) / 3
    have hδ : 0 < δ := by simp only [δ]; linarith
    obtain ⟨k, hk⟩ := ((tendsto_order.1 S.tendsto_nextLetterEntropy).2 (S.entropyRate + δ)
      (by linarith)).exists
    filter_upwards [hUx k (δ * Real.log 2) (by positivity),
      (tendsto_order.1 (hMx k)).2 (S.entropyRate + 2 * δ) (by linarith)] with n hn hn'
    have := neg_logb_le_of_log_div_le n (hmarkov k n) (hblock n) hn
    rw [mul_div_cancel_right₀ _ h2.ne'] at this
    simp only [δ] at *
    linarith

end Cslib.Probability.StationarySource
