/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.Rate
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.Dynamics.BirkhoffSum.Pointwise
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The process of a stationary transformation, and its Markov approximations

[Cover and Thomas, §16.8, p. 644][CoverThomas2006] present a stationary ergodic source as a
probability space `(Ω, P)` with a stationary (measure-preserving) transformation `T`, the time
shift, and a random variable `X`; the process is `Xₙ = X ∘ Tⁿ`. When `X` takes countably many
values, the laws of the blocks `(X₀, …, Xₙ₋₁)` form a `StationarySource`; for finitely many, the
process then has the entropy rate and the conditional entropies `Hₖ = H(Xₖ | X₀ … Xₖ₋₁)`, its
`nextLetterEntropy k`.

The `k`-th order Markov approximation of the probability of a block (16.180) is
`pₖ(x₀ … xₙ₋₁) = p(x₀ … xₖ₋₁) ∏_{i = k}^{n - 1} p(xᵢ | xᵢ₋ₖ … xᵢ₋₁)`, where the conditional
probabilities are those of the source. For an ergodic `T`, Birkhoff's theorem gives
`−(1/n) log pₖ(X₀ … Xₙ₋₁) → Hₖ` almost surely: the first half of the Markov-approximation lemma
[Cover and Thomas, Lemma 16.8.1, (16.187), p. 646][CoverThomas2006], with the book's proof
(16.189)–(16.190).

## Main definitions

* `Cslib.Probability.processBlock`: the block `(X₀, …, Xₙ₋₁)` of the process `Xᵢ = X ∘ Tⁱ`.
* `Cslib.Probability.StationarySource.ofMeasurePreserving`: the laws of these blocks, a
  stationary source.
* `Cslib.Probability.StationarySource.condProb`: `p(xₖ | x₀ … xₖ₋₁)` under the source.
* `Cslib.Probability.StationarySource.markovApprox`: the `k`-th order Markov approximation (16.180).

## Main results

* `Cslib.Probability.StationarySource.ae_tendsto_neg_logb_markovApprox`: for an ergodic `T`,
  `−(1/n) log₂ pₖ(X₀ … Xₙ₋₁) → Hₖ` almost surely.
* `Cslib.Probability.StationarySource.sum_mul_neg_logb_condProb`: the expected value of
  `−log₂ p(Xₖ | X₀ … Xₖ₋₁)` is `Hₖ`.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  §16.8, pp. 644–647.
-/

public section

open MeasureTheory Filter Topology Cslib.Probability.PMF

namespace Cslib.Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The block `(X₀, …, Xₙ₋₁)` of the process `Xᵢ = X ∘ Tⁱ` at the point `ω`. -/
def processBlock (T : Ω → Ω) (X : Ω → α) (n : ℕ) (ω : Ω) : Fin n → α :=
  fun i => X (T^[i] ω)

omit [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem processBlock_apply (T : Ω → Ω) (X : Ω → α) (n : ℕ) (ω : Ω) (i : Fin n) :
    processBlock T X n ω i = X (T^[i] ω) := by
  rw [processBlock]

omit [MeasurableSingletonClass α] in
theorem measurable_processBlock {T : Ω → Ω} {X : Ω → α} (hT : Measurable T) (hX : Measurable X)
    (n : ℕ) : Measurable (processBlock T X n) :=
  measurable_pi_iff.2 fun i => hX.comp (hT.iterate i)

namespace StationarySource

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω} {X : Ω → α}
  [Countable α]

/-- The stationary source of the process `Xᵢ = X ∘ Tⁱ` for a measure-preserving `T`
(Cover and Thomas, §16.8, p. 644): the law of the first `n` letters is the law of
`(X₀, …, Xₙ₋₁)` under `P`. -/
noncomputable def ofMeasurePreserving (hT : MeasurePreserving T P P) (hX : Measurable X) :
    StationarySource α where
  block n := (P.map (processBlock T X n)).toPMF
  map_init n := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ .of_discrete, Measure.toPMF_toMeasure, Measure.toPMF_toMeasure,
      Measure.map_map .of_discrete (measurable_processBlock hT.measurable hX _)]
    rfl
  map_tail n := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ .of_discrete, Measure.toPMF_toMeasure, Measure.toPMF_toMeasure,
      Measure.map_map .of_discrete (measurable_processBlock hT.measurable hX _)]
    have : Fin.tail ∘ processBlock T X (n + 1) = processBlock T X n ∘ T :=
      funext fun ω => funext fun i => congrArg X (Function.iterate_succ_apply T i ω)
    rw [this, ← Measure.map_map (measurable_processBlock hT.measurable hX _) hT.measurable,
      hT.map_eq]

theorem toMeasure_block_ofMeasurePreserving (hT : MeasurePreserving T P P) (hX : Measurable X)
    (n : ℕ) : ((ofMeasurePreserving hT hX).block n).toMeasure = P.map (processBlock T X n) := by
  simp only [ofMeasurePreserving, Measure.toPMF_toMeasure]

end StationarySource

namespace StationarySource

variable (S : StationarySource α)

/-- The conditional probability `p(xₖ | x₀ … xₖ₋₁)` of the last letter of a block of length
`k + 1` given the others, under the source. It is `0` where the conditioning block has
probability `0`. -/
noncomputable def condProb (k : ℕ) (x : Fin (k + 1) → α) : ℝ :=
  (S.block (k + 1) x).toReal / (S.block k (Fin.init x)).toReal

/-- The `k`-th order Markov approximation of the probability of the first `n` letters of the
sequence `x` (Cover and Thomas, (16.180)):
`pₖ(x₀ … xₙ₋₁) = p(x₀ … xₖ₋₁) ∏_{i = k}^{n - 1} p(xᵢ | xᵢ₋ₖ … xᵢ₋₁)`. The source defines it for
`n ≥ k`; for `n < k` the product is empty, and the value is `p(x₀ … xₖ₋₁)`, which reads letters
past the first `n`. -/
noncomputable def markovApprox (k : ℕ) (x : ℕ → α) (n : ℕ) : ℝ :=
  (S.block k fun j => x j).toReal *
    ∏ i ∈ Finset.Ico k n, S.condProb k fun j => x (i - k + j)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem condProb_eq (k : ℕ) (x : Fin (k + 1) → α) :
    S.condProb k x = (S.block (k + 1) x).toReal / (S.block k (Fin.init x)).toReal := by
  rw [condProb]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem markovApprox_eq (k : ℕ) (x : ℕ → α) (n : ℕ) :
    S.markovApprox k x n = (S.block k fun j => x j).toReal *
      ∏ i ∈ Finset.Ico k n, S.condProb k fun j => x (i - k + j) := by
  rw [markovApprox]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A block is at most as likely as its prefix. -/
private lemma block_le_block_init {k : ℕ} (x : Fin (k + 1) → α) :
    S.block (k + 1) x ≤ S.block k (Fin.init x) := by
  classical
  rw [← S.map_init k, PMF.map_apply]
  refine le_trans ?_ (le_tsum _ x)
  simp

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The expected value of `−log₂ p(Xₖ | X₀ … Xₖ₋₁)` under the source is `Hₖ`. -/
theorem sum_mul_neg_logb_condProb [Fintype α] (k : ℕ) :
    ∑ x, (S.block (k + 1) x).toReal * -Real.logb 2 (S.condProb k x) =
      S.nextLetterEntropy k := by
  have hsplit : ∀ x, (S.block (k + 1) x).toReal * -Real.logb 2 (S.condProb k x) =
      (S.block (k + 1) x).toReal * surprisal (S.block (k + 1)) x -
        (S.block (k + 1) x).toReal * surprisal (S.block k) (Fin.init x) := by
    intro x
    by_cases hx : (S.block (k + 1) x).toReal = 0
    · simp [hx]
    have hpos : 0 < (S.block (k + 1) x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
    have hinit : 0 < (S.block k (Fin.init x)).toReal := hpos.trans_le
      (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (S.block_le_block_init x))
    rw [condProb, Real.logb_div hpos.ne' hinit.ne', surprisal, surprisal]
    ring
  have hinit : ∑ x : Fin (k + 1) → α,
      (S.block (k + 1) x).toReal * surprisal (S.block k) (Fin.init x) =
        ∑ y : Fin k → α, (S.block k y).toReal * surprisal (S.block k) y := by
    let _ : MeasurableSpace α := ⊤
    have e : ∫ x, surprisal (S.block k) (Fin.init x) ∂(S.block (k + 1)).toMeasure =
        ∫ y, surprisal (S.block k) y ∂(S.block k).toMeasure := by
      rw [← S.map_init k, ← PMF.toMeasure_map _ _ .of_discrete,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
    simpa only [PMF.integral_eq_sum, smul_eq_mul] using e
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_sub_distrib, hinit,
    nextLetterEntropy_eq, entropy_eq_sum_surprisal, entropy_eq_sum_surprisal]

end StationarySource

namespace StationarySource

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω} {X : Ω → α}

/-- Almost surely, every block of the process has positive probability under its source. -/
private lemma ae_block_ne_zero [Countable α] (hT : MeasurePreserving T P P) (hX : Measurable X)
    (n : ℕ) :
    ∀ᵐ ω ∂P, (ofMeasurePreserving hT hX).block n (processBlock T X n ω) ≠ 0 := by
  have hmeas := measurable_processBlock hT.measurable hX n
  have h : (P.map (processBlock T X n)) {y | (ofMeasurePreserving hT hX).block n y = 0} = 0 := by
    rw [← toMeasure_block_ofMeasurePreserving hT hX n,
      PMF.toMeasure_apply_eq_zero_iff _ (.of_discrete)]
    exact Set.disjoint_left.2 fun y hy hy0 => hy hy0
  rw [Measure.map_apply hmeas (.of_discrete)] at h
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- **Markov approximations** (Cover and Thomas, Lemma 16.8.1, first half, (16.187)): for an
ergodic `T`, almost surely `−(1/n) log₂ pₖ(X₀ … Xₙ₋₁) → Hₖ`, where `pₖ` is the `k`-th order
Markov approximation (16.180) and `Hₖ = H(Xₖ | X₀ … Xₖ₋₁)` the conditional entropy, both of the
stationary source of the process `Xᵢ = X ∘ Tⁱ`. The proof is the source's (16.189)–(16.190):
`log pₖ` splits into the first block and a Birkhoff sum of `log p(Xᵢ | Xᵢ₋ₖ … Xᵢ₋₁)`, to which the
ergodic theorem applies. -/
theorem ae_tendsto_neg_logb_markovApprox [Finite α] (hT : Ergodic T P) (hX : Measurable X) (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => -(n : ℝ)⁻¹ * Real.logb 2
        ((ofMeasurePreserving hT.toMeasurePreserving hX).markovApprox k
          (fun i => X (T^[i] ω)) n)) atTop
      (𝓝 ((ofMeasurePreserving hT.toMeasurePreserving hX).nextLetterEntropy k)) := by
  have := Fintype.ofFinite α
  set S := ofMeasurePreserving hT.toMeasurePreserving hX
  have hT' := hT.toMeasurePreserving
  set g : Ω → ℝ := fun ω => -Real.logb 2 (S.condProb k (processBlock T X (k + 1) ω))
  have hmeas := measurable_processBlock hT'.measurable hX (k + 1)
  have hg : Integrable g P := by
    have : Integrable (fun x : Fin (k + 1) → α => -Real.logb 2 (S.condProb k x))
        (P.map (processBlock T X (k + 1))) := Integrable.of_finite
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have hint : ∫ ω, g ω ∂P = S.nextLetterEntropy k := by
    rw [← integral_map (f := fun x => -Real.logb 2 (S.condProb k x)) hmeas.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, ← toMeasure_block_ofMeasurePreserving hT' hX,
      PMF.integral_eq_sum]
    simpa only [smul_eq_mul] using S.sum_mul_neg_logb_condProb k
  -- Almost surely, every window of length `k` or `k + 1` has positive probability.
  have hpos : ∀ m, ∀ᵐ ω ∂P, ∀ j, S.block m (processBlock T X m (T^[j] ω)) ≠ 0 := fun m =>
    ae_all_iff.2 fun j => (hT'.iterate j).quasiMeasurePreserving.ae (ae_block_ne_zero hT' hX m)
  filter_upwards [hpos k, hpos (k + 1),
    Cslib.ForMathlib.Ergodic.ae_tendsto_birkhoffAverage_integral hT hg]
    with ω hωk hωk1 hB
  have hcond : ∀ j, S.condProb k (processBlock T X (k + 1) (T^[j] ω)) ≠ 0 := fun j => by
    have h1 := hωk1 j
    have h0 := hωk j
    rw [condProb, show Fin.init (processBlock T X (k + 1) (T^[j] ω)) =
      processBlock T X k (T^[j] ω) from rfl]
    exact div_ne_zero (ENNReal.toReal_ne_zero.2 ⟨h1, PMF.apply_ne_top _ _⟩)
      (ENNReal.toReal_ne_zero.2 ⟨h0, PMF.apply_ne_top _ _⟩)
  have hfirst : (S.block k fun j => X (T^[j] ω)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hωk 0, PMF.apply_ne_top _ _⟩
  -- `−log₂ pₖ` of the first `m + k` letters is the first block plus a Birkhoff sum of `g`.
  have hsum : ∀ m : ℕ, -Real.logb 2 (S.markovApprox k (fun i => X (T^[i] ω)) (m + k)) =
      -Real.logb 2 (S.block k fun j => X (T^[j] ω)).toReal + birkhoffSum T g m ω := by
    intro m
    have hprod : ∏ i ∈ Finset.Ico k (m + k), S.condProb k (fun j => X (T^[i - k + j] ω)) =
        ∏ j ∈ Finset.range m, S.condProb k (processBlock T X (k + 1) (T^[j] ω)) := by
      rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      funext i
      simp only [Nat.add_sub_cancel_left, processBlock, ← Function.iterate_add_apply, add_comm]
    rw [markovApprox, hprod, Real.logb_mul hfirst (Finset.prod_ne_zero_iff.2 fun j _ => hcond j),
      Real.logb_prod _ _ fun j _ => hcond j, neg_add, ← Finset.sum_neg_distrib, birkhoffSum]
  -- The first block over `m + k` tends to `0`, and `m / (m + k)` times the average to `Hₖ`.
  rw [← tendsto_add_atTop_iff_nat k]
  have hlim := ((tendsto_const_div_atTop_nhds_zero_nat
    (-Real.logb 2 (S.block k fun j => X (T^[j] ω)).toReal)).comp (tendsto_add_atTop_nat k)).add
    ((tendsto_natCast_div_add_atTop (k : ℝ)).mul hB)
  rw [zero_add, one_mul, hint] at hlim
  refine hlim.congr fun m => ?_
  rw [Function.comp_apply, neg_mul, ← mul_neg, hsum m, birkhoffAverage, smul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [div_eq_inv_mul]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  push_cast
  field_simp

end StationarySource

end Cslib.Probability
