/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Collision
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.StatisticalDistance

/-!
# Min-entropy and weak random sources

The min-entropy of a distribution is the least information content `-log₂ p(a)` of a possible
outcome, measured in bits like `Cslib.Probability.PMF.entropy`. A distribution has min-entropy at
least `k` exactly when every outcome has probability at most `2⁻ᵏ` (`le_minEntropy_iff`); such a
distribution is called a `k`-source. A `(k, ε)`-source is within statistical distance `ε` of a
`k`-source. These are the weak random sources from which randomness extractors produce nearly
uniform bits [Chor, Goldreich][ChorGoldreich1988], [Vadhan, Chapter 6][Vadhan2012].

Min-entropy never exceeds Shannon entropy and bounds the collision probability. A mixture of
`k`-sources is a `k`-source; conversely, every `k`-source is a mixture of flat `k`-sources
(`Cslib.Probability.PMF.exists_eq_bind_uniformOfFinset_of_le_minEntropy`). Discarding rare heavy
outcomes turns a distribution into a `(k, ε)`-source (`isSource_of_heavy_le`).

## Main definitions

* `Cslib.Probability.PMF.minEntropy`: min-entropy in bits.
* `Cslib.Probability.PMF.IsSource`: `(k, ε)`-sources.

## Main results

* `Cslib.Probability.PMF.le_minEntropy_iff`: min-entropy at least `k` means every outcome has
  probability at most `2⁻ᵏ`.
* `Cslib.Probability.PMF.minEntropy_le_entropy`: min-entropy is at most Shannon entropy.
* `Cslib.Probability.PMF.minEntropy_uniformOfFinset`: a flat distribution on `K` outcomes has
  min-entropy `log₂ K`.
* `Cslib.Probability.PMF.le_minEntropy_bind`: a mixture of `k`-sources is a `k`-source.
* `Cslib.Probability.PMF.le_minEntropy_map_snd`: discarding the first coordinate of a finite joint
  distribution lowers its min-entropy by at most `log₂ |α|`.
* `Cslib.Probability.PMF.collisionProbability_le_rpow_neg_minEntropy`: collision probability is
  at most `2^(-H∞)`.
* `Cslib.Probability.PMF.isSource_zero_iff`: a `(k, 0)`-source is a `k`-source.
* `Cslib.Probability.PMF.isSource_of_heavy_le`: discarding rare heavy outcomes gives a
  `(k, ε)`-source.
* `Cslib.Probability.PMF.exists_mass_le_and_dist_eq_sum_excess`: capping a finite distribution at
  threshold `M` (`1 ≤ |α| * M`) and redistributing excess mass proportionally attains pointwise
  bound `M` at exact statistical distance `∑ a, max ((p a).toReal - M) 0`.
* `Cslib.Probability.PMF.isSource_of_heavy_le_exact`: capping heavy outcomes at `1 / K` and
  redistributing excess mass gives an exact `(log₂ K, δ)`-source without `log₂ (1 - δ)` loss.

## References

* [B. Chor, O. Goldreich, *Unbiased Bits from Sources of Weak Randomness and Probabilistic
  Communication Complexity*][ChorGoldreich1988]
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6
-/

@[expose] public section

namespace Cslib.Probability.PMF

open scoped NNReal

variable {α β : Type*}

/-! ### Min-entropy -/

/-- Min-entropy in bits: the least information content `-log₂ p(a)` of a possible outcome `a`.
Its lower bounds are upper bounds on the outcome probabilities (`le_minEntropy_iff`). -/
noncomputable def minEntropy (p : PMF α) : ℝ := ⨅ a : p.support, surprisal p a

/-- On the support, a lower information bound is exactly an upper probability bound. -/
theorem le_surprisal_iff_mass_le (p : PMF α) {a : α} (ha : a ∈ p.support) {k : ℝ} :
    k ≤ surprisal p a ↔ (p a).toReal ≤ 2 ^ (-k) := by
  rw [surprisal, le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (ENNReal.toReal_pos ha (PMF.apply_ne_top _ _))]

private theorem bddBelow_surprisal (p : PMF α) :
    BddBelow (Set.range fun a : p.support => surprisal p a) :=
  ⟨0, by rintro _ ⟨a, rfl⟩; exact surprisal_nonneg p a⟩

/-- Min-entropy is at most the information content of every possible outcome. -/
theorem minEntropy_le_surprisal (p : PMF α) {a : α} (ha : a ∈ p.support) :
    minEntropy p ≤ surprisal p a :=
  ciInf_le (bddBelow_surprisal p) ⟨a, ha⟩

/-- Min-entropy is nonnegative. -/
theorem minEntropy_nonneg (p : PMF α) : 0 ≤ minEntropy p :=
  Real.iInf_nonneg fun a => surprisal_nonneg p a

/-- **Min-entropy lower bounds.** A distribution has min-entropy at least `k` exactly when every
outcome has probability at most `2⁻ᵏ`. -/
theorem le_minEntropy_iff (p : PMF α) {k : ℝ} :
    k ≤ minEntropy p ↔ ∀ a, (p a).toReal ≤ 2 ^ (-k) := by
  have : Nonempty p.support := p.support_nonempty.to_subtype
  rw [minEntropy, le_ciInf_iff (bddBelow_surprisal p)]
  constructor
  · intro h a
    by_cases ha : a ∈ p.support
    · exact (le_surprisal_iff_mass_le p ha).mp (h ⟨a, ha⟩)
    · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero]
      positivity
  · rintro h ⟨a, ha⟩
    exact (le_surprisal_iff_mass_le p ha).mpr (h a)

/-- Every outcome has probability at most `2` to the power of minus the min-entropy. -/
theorem toReal_apply_le_rpow_neg_minEntropy (p : PMF α) (a : α) :
    (p a).toReal ≤ 2 ^ (-minEntropy p) :=
  (le_minEntropy_iff p).mp le_rfl a

/-- Collision probability is at most `2` to the power of minus the min-entropy. -/
theorem collisionProbability_le_rpow_neg_minEntropy (p : PMF α) :
    collisionProbability p ≤ 2 ^ (-minEntropy p) :=
  collisionProbability_le_of_mass_le p (toReal_apply_le_rpow_neg_minEntropy p)

/-- On a finite type the least information content is attained by some possible outcome. -/
theorem exists_surprisal_eq_minEntropy [Finite α] (p : PMF α) :
    ∃ a ∈ p.support, surprisal p a = minEntropy p := by
  have : Nonempty p.support := p.support_nonempty.to_subtype
  obtain ⟨⟨a, ha⟩, h⟩ := exists_eq_ciInf_of_finite (f := fun a : p.support => surprisal p a)
  exact ⟨a, ha, h⟩

/-- Min-entropy is at most Shannon entropy, which averages the information content. -/
theorem minEntropy_le_entropy [Finite α] (p : PMF α) : minEntropy p ≤ entropy p := by
  let := Fintype.ofFinite α
  rw [entropy_eq_sum_surprisal]
  exact le_sum_toReal_mul_of_support p fun _ ha => minEntropy_le_surprisal p ha

/-- Min-entropy is at most the logarithm of the size of a finite type. -/
theorem minEntropy_le_logb_card [Fintype α] (p : PMF α) :
    minEntropy p ≤ Real.logb 2 (Fintype.card α) :=
  (minEntropy_le_entropy p).trans (entropy_le_log_card p)

/-- The uniform distribution on a nonempty finite set `s` has min-entropy `log₂ |s|`. -/
theorem minEntropy_uniformOfFinset (s : Finset α) (hs : s.Nonempty) :
    minEntropy (uniformOfFinset s hs) = Real.logb 2 s.card := by
  classical
  obtain ⟨a, ha⟩ := id hs
  apply le_antisymm
  · refine (minEntropy_le_surprisal _ ((mem_support_uniformOfFinset_iff hs a).mpr ha)).trans_eq ?_
    rw [surprisal, uniformOfFinset_apply, ite_eq_left ha, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Real.logb_inv, neg_neg]
  · rw [le_minEntropy_iff, Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hs.card_pos)]
    intro b
    by_cases hb : b ∈ s <;> simp [uniformOfFinset_apply, hb]

/-- The uniform distribution on a finite type has min-entropy the logarithm of its size. -/
@[simp] theorem minEntropy_uniformOfFintype [Fintype α] [Nonempty α] :
    minEntropy (uniformOfFintype α) = Real.logb 2 (Fintype.card α) :=
  minEntropy_uniformOfFinset _ _

/-- A deterministic value has no min-entropy. -/
@[simp] theorem minEntropy_pure (a : α) : minEntropy (PMF.pure a) = 0 :=
  le_antisymm ((minEntropy_le_surprisal _ ((PMF.mem_support_pure_iff a a).mpr rfl)).trans_eq
    (by simp [surprisal])) (minEntropy_nonneg _)

/-- **Mixtures of `k`-sources are `k`-sources.** If every possible component of a mixture has
min-entropy at least `k`, so does the mixture. -/
theorem le_minEntropy_bind (μ : PMF β) (f : β → PMF α) {k : ℝ}
    (h : ∀ b ∈ μ.support, k ≤ minEntropy (f b)) : k ≤ minEntropy (μ.bind f) := by
  rw [le_minEntropy_iff]
  intro a
  have hk : (0 : ℝ) ≤ 2 ^ (-k) := by positivity
  apply ENNReal.toReal_le_of_le_ofReal hk
  rw [PMF.bind_apply]
  exact tsum_mul_le_of_support μ fun b hb =>
    (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hk).mpr
      ((le_minEntropy_iff (f b)).mp (h b hb) a)

/-- Discarding the first coordinate of a finite joint distribution lowers its min-entropy by at
most `log₂ |α|`. -/
theorem le_minEntropy_map_snd [Fintype α] (Q : PMF (α × β))
    {k : ℝ} (hQ : k + Real.logb 2 (Fintype.card α) ≤ minEntropy Q) :
    k ≤ minEntropy (Q.map Prod.snd) := by
  classical
  have : Nonempty α := ⟨Q.support_nonempty.choose.1⟩
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_minEntropy_iff] at hQ ⊢
  intro y
  have hsum : ((Q.map Prod.snd) y).toReal = ∑ a : α, (Q (a, y)).toReal := by
    rw [show (Q.map Prod.snd) y = ∑ a : α, Q (a, y) by
      rw [PMF.map_apply, tsum_prod', tsum_fintype]
      exact Finset.sum_congr rfl fun a _ => by
        rw [tsum_eq_single y (fun b hb => ite_eq_right (Ne.symm hb)), ite_eq_left rfl],
      ENNReal.toReal_sum fun a _ => PMF.apply_ne_top Q (a, y)]
  rw [hsum]
  calc ∑ a : α, (Q (a, y)).toReal
      ≤ ∑ _a : α, (2 : ℝ) ^ (-(k + Real.logb 2 (Fintype.card α))) :=
        Finset.sum_le_sum fun a _ => hQ (a, y)
    _ = (Fintype.card α : ℝ) * (2 ^ (-k) * (Fintype.card α : ℝ)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, neg_add, Real.rpow_add two_pos,
          Real.rpow_neg zero_le_two (Real.logb 2 (Fintype.card α)),
          Real.rpow_logb two_pos (by norm_num) hcard_pos]
    _ = 2 ^ (-k) := by field_simp

/-! ### Weak random sources -/

/-- A `(k, ε)`-source: a distribution within statistical distance `ε` of one with min-entropy at
least `k`. A `k`-source is a `(k, 0)`-source (`isSource_zero_iff`). -/
def IsSource [Fintype α] (p : PMF α) (k : ℝ) (ε : ℝ≥0) : Prop :=
  ∃ q : PMF α, k ≤ minEntropy q ∧ StatisticallyClose p q ε

/-- A `(k, 0)`-source is exactly a distribution of min-entropy at least `k`. -/
@[simp] theorem isSource_zero_iff [Fintype α] (p : PMF α) {k : ℝ} :
    IsSource p k 0 ↔ k ≤ minEntropy p := by
  exact ⟨fun ⟨q, hq, hclose⟩ => (statisticallyClose_zero_iff p q).mp hclose ▸ hq,
    fun h => ⟨p, h, StatisticallyClose.refl p⟩⟩

/-- A distribution of min-entropy at least `k` is a `(k, ε)`-source for every `ε`. -/
theorem isSource_of_le_minEntropy [Fintype α] {p : PMF α} {k : ℝ} (h : k ≤ minEntropy p)
    (ε : ℝ≥0) : IsSource p k ε :=
  ⟨p, h, StatisticallyClose.mono (zero_le (a := ε)) (StatisticallyClose.refl p)⟩

/-- Sources remain sources with less min-entropy and more error. -/
theorem IsSource.mono [Fintype α] {p : PMF α} {k k' : ℝ} {ε ε' : ℝ≥0}
    (h : IsSource p k ε) (hk : k' ≤ k) (hε : ε ≤ ε') : IsSource p k' ε' :=
  let ⟨q, hq, hclose⟩ := h
  ⟨q, hk.trans hq, StatisticallyClose.mono hε hclose⟩

/-- A distribution `δ`-close to a `(k, ε)`-source is a `(k, δ + ε)`-source. -/
theorem IsSource.of_statisticallyClose [Fintype α] {p q : PMF α} {k : ℝ} {ε δ : ℝ≥0}
    (h : IsSource q k ε) (hpq : StatisticallyClose p q δ) : IsSource p k (δ + ε) :=
  let ⟨r, hr, hclose⟩ := h
  ⟨r, hr, hpq.trans hclose⟩

/-- **Smoothing by discarding heavy outcomes.** If the outcomes of probability more than `2⁻ᵏ`
have total probability at most `δ < 1`, the distribution is a `(k + log₂ (1 - δ), δ)`-source.
Conditioning on the light outcomes moves it by the discarded probability and multiplies each
remaining mass by at most `1 / (1 - δ)`. For `δ ≤ 1 / 2` the min-entropy loss is at most one bit. -/
theorem isSource_of_heavy_le [Fintype α] (p : PMF α) {k : ℝ} {δ : ℝ≥0} (hδ : (δ : ℝ) < 1)
    (hheavy : (p.toOuterMeasure {a | 2 ^ (-k) < (p a).toReal}).toReal ≤ δ) :
    IsSource p (k + Real.logb 2 (1 - δ)) δ := by
  let light := {a | (p a).toReal ≤ 2 ^ (-k)}
  have hpartition : (p.toOuterMeasure light).toReal +
      (p.toOuterMeasure {a | 2 ^ (-k) < (p a).toReal}).toReal = 1 := by
    simpa only [light, Set.compl_ofPred, not_le] using toOuterMeasure_toReal_add_compl p light
  have hlight : 1 - δ ≤ (p.toOuterMeasure light).toReal := by linarith
  have hevent := (toOuterMeasure_toReal_pos_iff p light).mp (by linarith)
  refine ⟨p.filter light hevent, (le_minEntropy_iff _).mpr fun a => ?_, ?_⟩
  · rw [filter_apply_toReal]
    split_ifs with ha
    · rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two (Real.logb 2 (1 - δ)),
        Real.rpow_logb two_pos (by norm_num) (by linarith), ← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) ha (by linarith) hlight
    · positivity
  · rw [StatisticallyClose, dist_filter]
    simpa only [light, Set.compl_ofPred, not_le] using hheavy

/-- Capping a finite PMF at threshold `M` (`1 ≤ |α| * M`) and redistributing excess mass
proportionally onto available slack produces a distribution bounded pointwise by `M` at exact
statistical distance `∑ a, max ((p a).toReal - M) 0`. -/
theorem exists_mass_le_and_dist_eq_sum_excess [Fintype α] (p : PMF α)
    {M : ℝ} (hcard : 1 ≤ (Fintype.card α : ℝ) * M) :
    ∃ q : PMF α, (∀ a, (q a).toReal ≤ M) ∧
      dist p q = ∑ a : α, max ((p a).toReal - M) 0 := by
  classical
  have hM : 0 < M := pos_of_mul_pos_right (zero_lt_one.trans_le hcard) (Nat.cast_nonneg _)
  set l : α → ℝ := fun a => min (p a).toReal M
  set D : ℝ := ∑ a : α, ((p a).toReal - l a)
  set R : ℝ := ∑ a : α, (M - l a)
  have hD_eq : D = ∑ a : α, max ((p a).toReal - M) 0 :=
    Finset.sum_congr rfl fun a _ => by rcases le_total (p a).toReal M with h | h <;> simp [l, h]
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun a _ => sub_nonneg.mpr (min_le_left _ _)
  have hDR : D ≤ R := by
    have : R - D = (Fintype.card α : ℝ) * M - 1 := by
      simp only [R, D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sum_toReal]
      ring
    linarith
  by_cases hDz : D = 0
  · refine ⟨p, fun a => ?_, by rw [dist_self, ← hD_eq, hDz]⟩
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      sub_nonneg.mpr (min_le_left (p b).toReal M)).mp hDz a (Finset.mem_univ a)
    exact (sub_eq_zero.mp hterm).le.trans (min_le_right _ _)
  · have hRpos : 0 < R := (lt_of_le_of_ne hD0 (Ne.symm hDz)).trans_le hDR
    have hrat_le : D / R ≤ 1 := (div_le_one hRpos).mpr hDR
    have hrat_nn : 0 ≤ D / R := div_nonneg hD0 hRpos.le
    set qf : α → ℝ := fun a => l a + (D / R) * (M - l a)
    have hq_nn (a : α) : 0 ≤ qf a :=
      add_nonneg (le_min ENNReal.toReal_nonneg hM.le)
        (mul_nonneg hrat_nn (sub_nonneg.mpr (min_le_right _ _)))
    have hq_sum : ∑ a : α, qf a = 1 := by
      have hl : ∑ a : α, l a = 1 - D := by
        linarith [sum_toReal p, show D = (∑ a : α, (p a).toReal) - ∑ a : α, l a from
          Finset.sum_sub_distrib _ _]
      simp only [qf, Finset.sum_add_distrib, ← Finset.mul_sum, hl,
        show ∑ a : α, (M - l a) = R from rfl, div_mul_cancel₀ _ hRpos.ne']
      ring
    let q : PMF α := ⟨fun a => ENNReal.ofReal (qf a), by
      have hsum_enn : ∑ a : α, ENNReal.ofReal (qf a) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hq_nn a, hq_sum, ENNReal.ofReal_one]
      rw [← hsum_enn]
      exact hasSum_fintype _⟩
    have hq_toReal (a : α) : (q a).toReal = qf a := ENNReal.toReal_ofReal (hq_nn a)
    refine ⟨q, fun a => ?_, ?_⟩
    · rw [hq_toReal]
      linarith [mul_le_mul_of_nonneg_right hrat_le (sub_nonneg.mpr (min_le_right (p a).toReal M))]
    · rw [dist_eq, ← hD_eq]
      have habs (a : α) : |(p a).toReal - (q a).toReal| =
          ((p a).toReal - l a) + (D / R) * (M - l a) := by
        rw [hq_toReal]
        rcases le_total (p a).toReal M with ha | ha
        · simp [qf, l, min_eq_left ha, abs_of_nonneg (mul_nonneg hrat_nn (sub_nonneg.mpr ha))]
        · simp [qf, l, min_eq_right ha, abs_of_nonneg (sub_nonneg.mpr ha)]
      rw [Finset.sum_congr rfl fun a _ => habs a, Finset.sum_add_distrib, ← Finset.mul_sum,
        show ∑ a : α, ((p a).toReal - l a) = D from rfl,
        show ∑ a : α, (M - l a) = R from rfl, div_mul_cancel₀ _ hRpos.ne']
      ring

/-- **Exact-min-entropy smoothing by redistributing heavy mass.** If outcomes with probability
strictly exceeding `1 / K` (`1 ≤ K ≤ |α|`) have total probability at most `δ`, capping each
outcome at `1 / K` and redistributing the excess mass proportionally onto the available slack
produces a `(log₂ K, δ)`-source without the `log₂ (1 - δ)` min-entropy loss of
`isSource_of_heavy_le`. -/
theorem isSource_of_heavy_le_exact [Fintype α] (p : PMF α) {K : ℕ} (hK_pos : 1 ≤ K)
    (hK_le : K ≤ Fintype.card α) {δ : ℝ≥0}
    (hheavy : (p.toOuterMeasure {a | (K : ℝ)⁻¹ < (p a).toReal}).toReal ≤ δ) :
    IsSource p (Real.logb 2 K) δ := by
  classical
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) * (K : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hK_real_pos]
    exact_mod_cast hK_le
  obtain ⟨q, hq_le, hq_dist⟩ := exists_mass_le_and_dist_eq_sum_excess p hcard
  refine ⟨q, (le_minEntropy_iff q).mpr fun a => ?_, ?_⟩
  · rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hK_real_pos]
    exact hq_le a
  · rw [StatisticallyClose, hq_dist]
    refine (Finset.sum_le_sum fun a _ => ?_).trans
      ((toOuterMeasure_apply_toReal p {a | (K : ℝ)⁻¹ < (p a).toReal}).symm.trans_le hheavy)
    simp only [Set.mem_ofPred_eq]
    by_cases ha : (K : ℝ)⁻¹ < (p a).toReal
    · rw [ite_eq_left ha, max_eq_left (sub_nonneg.mpr ha.le)]
      have hinv : (0 : ℝ) ≤ (K : ℝ)⁻¹ := by positivity
      linarith
    · rw [ite_eq_right ha, max_eq_right (sub_nonpos.mpr (not_lt.mp ha))]

end Cslib.Probability.PMF
