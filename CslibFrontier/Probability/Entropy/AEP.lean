/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.InfinitePast
import CslibFrontier.Probability.Entropy.ShannonMcMillanBreiman
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.PMF.Variance

/-!
# The asymptotic equipartition property

For a source of entropy rate `H`, the **typical set** `A_ε^(n)` holds the words `x` of `n` letters
with `2 ^ (-n (H + ε)) ≤ p(x) ≤ 2 ^ (-n (H - ε))` ([CoverThomas2006], (3.6)). The asymptotic
equipartition property says that the typical set carries almost all the probability: the sample
entropy `-(1/n) log₂ p(X₁, …, Xₙ)` tends to `H` in probability. So almost all words are almost
equally likely, and there are about `2 ^ (n H)` of them.

For independent letters this is Theorem 3.1.1 of [CoverThomas2006], by the weak law of large
numbers (`PMF.iid_expect_abs_sub_gt_le`), and the typical set has the four properties of
Theorem 3.1.2; no set of high probability is much smaller than the typical set (Theorem 3.3.1).
For a stationary ergodic source it follows from the Shannon–McMillan–Breiman theorem
(`StationarySource.ae_tendsto_neg_logb_block`), since almost sure convergence implies convergence
in probability ([Gray1990], §3.5, p. 68).

## Main definitions

* `StationarySource.typicalSet`: the typical set `A_ε^(n)` at the source's entropy rate.

## Main results

* `StationarySource.mem_typicalSet_iff`: Theorem 3.1.2 (1), a word is typical exactly when its
  sample entropy is within `ε` of `H`.
* `StationarySource.card_typicalSet_le`: Theorem 3.1.2 (3), `|A_ε^(n)| ≤ 2 ^ (n (H + ε))`.
* `StationarySource.toReal_toOuterMeasure_typicalSet_mul_le_card`:
  `P(A_ε^(n)) 2 ^ (n (H - ε)) ≤ |A_ε^(n)|`, the step behind Theorem 3.1.2 (4).
* `StationarySource.toReal_toOuterMeasure_inter_typicalSet_mul_le_card`:
  `P(B ∩ A_ε^(n)) 2 ^ (n (H - ε)) ≤ |B|` for any set `B` of words.
* `PMF.tendsto_iid_neg_logb`: Theorem 3.1.1, the AEP for independent letters.
* `StationarySource.eventually_lt_iid_typicalSet`,
  `StationarySource.eventually_le_card_iid_typicalSet`: Theorem 3.1.2 (2) and (4) for independent
  letters.
* `StationarySource.eventually_lt_iid_logb_card`: Theorem 3.3.1, for independent letters every set
  of probability at least `1 - δ` has `(1/n) log₂ |B| > H - δ'` for large `n`.
* `StationarySource.tendsto_neg_logb_block`, `StationarySource.eventually_lt_typicalSet`: the AEP
  for a stationary ergodic source, and the probability of its typical set ([Gray1990], §3.5,
  p. 68).

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], §3.1,
  pp. 57–60, §3.3, pp. 62–63, and Problem 3.11, p. 67.
* [R. M. Gray, *Entropy and Information Theory*][Gray1990], §3.5, pp. 67–68.
-/

public section

namespace Cslib.Probability.PMF

open Filter Topology
open scoped BigOperators

variable {α : Type*}

/-- **The AEP for independent letters** ([CoverThomas2006], Theorem 3.1.1): for independent
letters with law `p`, `-(1/n) log₂ p(X₁, …, Xₙ) → H(p)` in probability. As in the book, this is the
weak law of large numbers (`iid_expect_abs_sub_gt_le`) for the surprisal `-log₂ p(Xᵢ)`, whose
mean is `H(p)` and whose average over a word of positive probability is its sample entropy. -/
theorem tendsto_iid_neg_logb [Finite α] (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((iid p n).toOuterMeasure
      {x | ε < |-(n : ℝ)⁻¹ * Real.logb 2 (iid p n x).toReal - entropy p|}).toReal)
      atTop (𝓝 0) := by
  have := Fintype.ofFinite α
  have hexp : expect p (surprisal p) = entropy p := (entropy_eq_sum_surprisal p).symm
  have hlim : Tendsto (fun n : ℕ => variance p (surprisal p) / (n * ε ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_)
    (iid_expect_abs_sub_gt_le p hn (surprisal p) hε)
  rw [← PMF.toOuterMeasure_apply_inter_support]
  refine MeasureTheory.measure_mono fun x ⟨hx, hsupp⟩ => ?_
  have hne0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), (p (x i)).toReal ≠ 0 := fun i _ =>
    ENNReal.toReal_ne_zero.2 ⟨fun h0 => (PMF.mem_support_iff _ _).1 hsupp (by
      rw [iid_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0), PMF.apply_ne_top _ _⟩
  have he : (𝔼 l, surprisal p (x l)) = -(n : ℝ)⁻¹ * Real.logb 2 (iid p n x).toReal := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, iid_apply, ENNReal.toReal_prod,
      Real.logb_prod _ _ hne0]
    simp only [surprisal, Finset.sum_neg_distrib]
    ring
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rwa [he, hexp]

end Cslib.Probability.PMF

namespace Cslib.Probability.StationarySource

open MeasureTheory Filter Topology Cslib.Probability.PMF

variable {α : Type*}

section Typical

variable [Finite α] (S : StationarySource α)

open Classical in
/-- **The typical set** `A_ε^(n)` ([CoverThomas2006], (3.6)): the words of `n` letters whose
probability lies between `2 ^ (-n (H + ε))` and `2 ^ (-n (H - ε))`, where `H` is the source's
entropy rate. -/
noncomputable def typicalSet (n : ℕ) (ε : ℝ) : Finset (Fin n → α) :=
  have := Fintype.ofFinite α
  {x | (2 : ℝ) ^ (-(n * (S.entropyRate + ε))) ≤ (S.block n x).toReal ∧
    (S.block n x).toReal ≤ (2 : ℝ) ^ (-(n * (S.entropyRate - ε)))}

/-- Membership in the typical set, unfolded. -/
theorem mem_typicalSet {n : ℕ} {ε : ℝ} {x : Fin n → α} :
    x ∈ S.typicalSet n ε ↔ (2 : ℝ) ^ (-(n * (S.entropyRate + ε))) ≤ (S.block n x).toReal ∧
      (S.block n x).toReal ≤ (2 : ℝ) ^ (-(n * (S.entropyRate - ε))) := by
  classical
  have := Fintype.ofFinite α
  simp [typicalSet]

/-- **Typical words have sample entropy near `H`** ([CoverThomas2006], Theorem 3.1.2 (1)): for
`n > 0`, a word is in `A_ε^(n)` exactly when its probability is positive and
`|-(1/n) log₂ p(x) - H| ≤ ε`. -/
theorem mem_typicalSet_iff {n : ℕ} (hn : 0 < n) {ε : ℝ} {x : Fin n → α} :
    x ∈ S.typicalSet n ε ↔ 0 < (S.block n x).toReal ∧
      |-(n : ℝ)⁻¹ * Real.logb 2 (S.block n x).toReal - S.entropyRate| ≤ ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.logb 2 (S.block n x).toReal
  have hf : -(n : ℝ)⁻¹ * L - S.entropyRate = (-L - n * S.entropyRate) / n := by
    field_simp
  rw [mem_typicalSet, hf, abs_le, le_div_iff₀ hn', div_le_iff₀ hn']
  constructor
  · rintro ⟨h1, h2⟩
    have hp : 0 < (S.block n x).toReal := lt_of_lt_of_le (by positivity) h1
    have hl := (Real.le_logb_iff_rpow_le one_lt_two hp).2 h1
    have hu := (Real.logb_le_iff_le_rpow one_lt_two hp).2 h2
    exact ⟨hp, by linarith, by linarith⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨(Real.le_logb_iff_rpow_le one_lt_two hp).1 (by linarith),
      (Real.logb_le_iff_le_rpow one_lt_two hp).1 (by linarith)⟩

/-- **The typical set is small** ([CoverThomas2006], Theorem 3.1.2 (3)):
`|A_ε^(n)| ≤ 2 ^ (n (H + ε))`, since each typical word has probability at least
`2 ^ (-n (H + ε))`. -/
theorem card_typicalSet_le (n : ℕ) (ε : ℝ) :
    ((S.typicalSet n ε).card : ℝ) ≤ (2 : ℝ) ^ (n * (S.entropyRate + ε)) := by
  have := Fintype.ofFinite α
  have hsum : ∑ x ∈ S.typicalSet n ε, (2 : ℝ) ^ (-(n * (S.entropyRate + ε))) ≤ 1 :=
    calc ∑ x ∈ S.typicalSet n ε, (2 : ℝ) ^ (-(n * (S.entropyRate + ε)))
        ≤ ∑ x ∈ S.typicalSet n ε, (S.block n x).toReal :=
          Finset.sum_le_sum fun x hx => ((S.mem_typicalSet).1 hx).1
      _ ≤ ∑ x, (S.block n x).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            ENNReal.toReal_nonneg
      _ = 1 := sum_toReal _
  rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_neg zero_le_two, ← div_eq_mul_inv,
    div_le_one (by positivity)] at hsum
  exact hsum

/-- **Typical words in a set are few**: for any set `B` of words of `n` letters,
`P(B ∩ A_ε^(n)) 2 ^ (n (H - ε)) ≤ |B|`, since each typical word has probability at most
`2 ^ (-n (H - ε))` ([CoverThomas2006], Problem 3.11 (b), (3.35)–(3.38)). -/
theorem toReal_toOuterMeasure_inter_typicalSet_mul_le_card (n : ℕ) (ε : ℝ)
    (B : Finset (Fin n → α)) :
    ((S.block n).toOuterMeasure ((B : Set (Fin n → α)) ∩ S.typicalSet n ε)).toReal *
        (2 : ℝ) ^ (n * (S.entropyRate - ε)) ≤ B.card := by
  classical
  have := Fintype.ofFinite α
  have hP : ((S.block n).toOuterMeasure ((B : Set (Fin n → α)) ∩ S.typicalSet n ε)).toReal =
      ∑ x ∈ B ∩ S.typicalSet n ε, (S.block n x).toReal := by
    rw [← Finset.coe_inter, toOuterMeasure_apply_toReal]
    simp only [Finset.mem_coe]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hle : ∑ x ∈ B ∩ S.typicalSet n ε, (S.block n x).toReal ≤
      ∑ x ∈ B ∩ S.typicalSet n ε, (2 : ℝ) ^ (-(n * (S.entropyRate - ε))) :=
    Finset.sum_le_sum fun x hx => ((S.mem_typicalSet).1 (Finset.mem_inter.1 hx).2).2
  rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_neg zero_le_two] at hle
  rw [hP]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (n * (S.entropyRate - ε)) := by positivity
  have hcard : ((B ∩ S.typicalSet n ε).card : ℝ) ≤ B.card :=
    by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  calc (∑ x ∈ B ∩ S.typicalSet n ε, (S.block n x).toReal) * 2 ^ (n * (S.entropyRate - ε))
      ≤ (B ∩ S.typicalSet n ε).card * (2 ^ (n * (S.entropyRate - ε)))⁻¹ *
          2 ^ (n * (S.entropyRate - ε)) := mul_le_mul_of_nonneg_right hle h2.le
    _ = (B ∩ S.typicalSet n ε).card := inv_mul_cancel_right₀ h2.ne' _
    _ ≤ B.card := hcard

/-- **The typical set is not too small**: `P(A_ε^(n)) 2 ^ (n (H - ε)) ≤ |A_ε^(n)|`, since each
typical word has probability at most `2 ^ (-n (H - ε))`. With `P(A_ε^(n)) > 1 - ε` this is
[CoverThomas2006], Theorem 3.1.2 (4). -/
theorem toReal_toOuterMeasure_typicalSet_mul_le_card (n : ℕ) (ε : ℝ) :
    ((S.block n).toOuterMeasure (S.typicalSet n ε)).toReal *
        (2 : ℝ) ^ (n * (S.entropyRate - ε)) ≤ (S.typicalSet n ε).card := by
  simpa only [Set.inter_self] using
    S.toReal_toOuterMeasure_inter_typicalSet_mul_le_card n ε (S.typicalSet n ε)

/-- If the sample entropy tends to `H` in probability, the typical set eventually has probability
above `1 - ε`. -/
private theorem eventually_of_tendsto {ε : ℝ} (hε : 0 < ε)
    (h : Tendsto (fun n : ℕ => ((S.block n).toOuterMeasure
      {x | ε < |-(n : ℝ)⁻¹ * Real.logb 2 (S.block n x).toReal - S.entropyRate|}).toReal)
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 1 - ε < ((S.block n).toOuterMeasure (S.typicalSet n ε)).toReal := by
  classical
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hn0
  have hcompl : (S.block n).toOuterMeasure (S.typicalSet n ε)ᶜ ≤
      (S.block n).toOuterMeasure
        {x | ε < |-(n : ℝ)⁻¹ * Real.logb 2 (S.block n x).toReal - S.entropyRate|} := by
    rw [← PMF.toOuterMeasure_apply_inter_support]
    refine OuterMeasure.mono _ fun x ⟨hx, hsupp⟩ => ?_
    have hp : 0 < (S.block n x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hsupp) (PMF.apply_ne_top _ _)
    simp only [Set.mem_compl_iff, Finset.mem_coe, S.mem_typicalSet_iff hn0, not_and, not_le] at hx
    exact hx hp
  have h1 := toOuterMeasure_toReal_add_compl (S.block n) (S.typicalSet n ε : Set (Fin n → α))
  have h2 := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hcompl
  linarith

/-- **High-probability sets are not much smaller than the typical set**, for any source whose
typical sets eventually carry probability above `1 - ε`: for `δ < 1` and `δ' > 0`, every set of
words with probability at least `1 - δ` has `(1/n) log₂ |B| > H - δ'` for large `n`. This is the
argument of [CoverThomas2006], Problem 3.11. -/
private theorem eventually_lt_logb_card_of_typicalSet {δ δ' : ℝ} (hδ : δ < 1) (hδ' : 0 < δ')
    (hA : ∀ ε > 0, ∀ᶠ n in atTop, 1 - ε < ((S.block n).toOuterMeasure (S.typicalSet n ε)).toReal) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset (Fin n → α),
      1 - δ ≤ ((S.block n).toOuterMeasure B).toReal →
        S.entropyRate - δ' < (n : ℝ)⁻¹ * Real.logb 2 B.card := by
  classical
  set ε := min (δ' / 2) ((1 - δ) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεδ' : ε ≤ δ' / 2 := min_le_left _ _
  have hc : 0 < 1 - δ - ε := by linarith [min_le_right (δ' / 2) ((1 - δ) / 2)]
  have hlim : Tendsto (fun n : ℕ => Real.logb 2 (1 - δ - ε) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hA ε hε, hlim.eventually (lt_mem_nhds (by linarith : -(δ' / 2) < 0)),
    eventually_gt_atTop 0] with n hAn hlogn hn B hB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set μ := (S.block n).toOuterMeasure
  set A : Finset (Fin n → α) := S.typicalSet n ε
  -- `P(B ∩ A) > 1 - δ - ε` ([CoverThomas2006], Problem 3.11 (a))
  have hAle' := toOuterMeasure_toReal_le_add (S.block n) (E := (A : Set (Fin n → α)))
    (s := (B : Set (Fin n → α)) ∩ A) (t := (B : Set _)ᶜ) fun x hx => (em (x ∈ B)).imp (⟨·, hx⟩) id
  have hcompl := toOuterMeasure_toReal_add_compl (S.block n) (B : Set (Fin n → α))
  have hinter : 1 - δ - ε < (μ ((B : Set (Fin n → α)) ∩ A)).toReal := by linarith
  -- `|B| > (1 - δ - ε) 2 ^ (n (H - ε))` ([CoverThomas2006], Problem 3.11 (b))
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (n * (S.entropyRate - ε)) := by positivity
  have hcard : (1 - δ - ε) * (2 : ℝ) ^ (n * (S.entropyRate - ε)) < B.card :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hinter h2)
      (S.toReal_toOuterMeasure_inter_typicalSet_mul_le_card n ε B)
  have hlog := Real.logb_lt_logb one_lt_two (by positivity) hcard
  rw [Real.logb_mul hc.ne' h2.ne', Real.logb_rpow two_pos (by norm_num)] at hlog
  have hdiv : Real.logb 2 (1 - δ - ε) / n + (S.entropyRate - ε) <
      (n : ℝ)⁻¹ * Real.logb 2 B.card :=
    calc Real.logb 2 (1 - δ - ε) / n + (S.entropyRate - ε)
        = (n : ℝ)⁻¹ * (Real.logb 2 (1 - δ - ε) + n * (S.entropyRate - ε)) := by field_simp
      _ < (n : ℝ)⁻¹ * Real.logb 2 B.card := mul_lt_mul_of_pos_left hlog (inv_pos.2 hn')
  linarith

end Typical

section IID

/-- **The typical set of independent letters carries almost all the probability**
([CoverThomas2006], Theorem 3.1.2 (2)): `P(A_ε^(n)) > 1 - ε` for large `n`. -/
theorem eventually_lt_iid_typicalSet [Finite α] (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε < ((PMF.iid p n).toOuterMeasure ((StationarySource.iid p).typicalSet n ε)).toReal := by
  have h : Tendsto (fun n : ℕ => (((StationarySource.iid p).block n).toOuterMeasure
      {x | ε < |-(n : ℝ)⁻¹ * Real.logb 2 ((StationarySource.iid p).block n x).toReal -
        (StationarySource.iid p).entropyRate|}).toReal) atTop (𝓝 0) := by
    simpa only [iid_block, entropyRate_iid] using PMF.tendsto_iid_neg_logb p hε
  simpa only [iid_block] using (StationarySource.iid p).eventually_of_tendsto hε h

/-- **The typical set of independent letters has about `2 ^ (n H)` words** ([CoverThomas2006],
Theorem 3.1.2 (4)): `|A_ε^(n)| ≥ (1 - ε) 2 ^ (n (H(p) - ε))` for large `n`. -/
theorem eventually_le_card_iid_typicalSet [Finite α] (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * (2 : ℝ) ^ (n * (entropy p - ε)) ≤
      ((StationarySource.iid p).typicalSet n ε).card := by
  filter_upwards [eventually_lt_iid_typicalSet p hε] with n hn
  have h := (StationarySource.iid p).toReal_toOuterMeasure_typicalSet_mul_le_card n ε
  rw [entropyRate_iid, iid_block] at h
  exact le_trans (mul_le_mul_of_nonneg_right hn.le (by positivity)) h

/-- **The smallest high-probability set has about `2 ^ (n H)` words** ([CoverThomas2006],
Theorem 3.3.1, (3.25)): for independent letters with law `p`, `δ < 1` and `δ' > 0`, for large `n`
every set `B` of words of `n` letters with `P(B) ≥ 1 - δ` has `(1/n) log₂ |B| > H(p) - δ'`. So the
typical set, with `2 ^ (n (H ± ε))` words, is about as small as a set of high probability can be. -/
theorem eventually_lt_iid_logb_card [Finite α] (p : PMF α) {δ δ' : ℝ} (hδ : δ < 1)
    (hδ' : 0 < δ') :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset (Fin n → α),
      1 - δ ≤ ((PMF.iid p n).toOuterMeasure B).toReal →
        entropy p - δ' < (n : ℝ)⁻¹ * Real.logb 2 B.card := by
  have h := (StationarySource.iid p).eventually_lt_logb_card_of_typicalSet hδ hδ'
    fun ε hε => by simpa only [iid_block] using eventually_lt_iid_typicalSet p hε
  simpa only [iid_block, entropyRate_iid] using h

end IID

section Ergodic

variable [MeasurableSpace α] [MeasurableSingletonClass α] (S : StationarySource α)

/-- **The AEP for a stationary ergodic source** ([Gray1990], §3.5): if the shift of the source's
two-sided process is ergodic, `-(1/n) log₂ p(X₀, …, Xₙ₋₁) → H` in probability, since by the
Shannon–McMillan–Breiman theorem it converges almost surely. -/
theorem tendsto_neg_logb_block [Finite α] (hE : Ergodic shift S.twoSided) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((S.block n).toOuterMeasure
      {x | ε < |-(n : ℝ)⁻¹ * Real.logb 2 (S.block n x).toReal - S.entropyRate|}).toReal)
      atTop (𝓝 0) := by
  have := Fintype.ofFinite α
  set f : ℕ → (ℤ → α) → ℝ := fun n x =>
    -(n : ℝ)⁻¹ * Real.logb 2 (S.block n fun j => x j).toReal
  have hproj : ∀ n : ℕ, Measurable fun (x : ℤ → α) (i : Fin n) => x i := fun n =>
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hmeas : ∀ n, Measurable (f n) := fun n =>
    (measurable_of_countable fun y : Fin n → α =>
      -(n : ℝ)⁻¹ * Real.logb 2 (S.block n y).toReal).comp (hproj n)
  have hconv := tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable)
    (S.ae_tendsto_neg_logb_block hE)
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hconv (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  set B : Set (Fin n → α) :=
    {x | ε < |-(n : ℝ)⁻¹ * Real.logb 2 (S.block n x).toReal - S.entropyRate|}
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := hB), ← S.map_twoSided_block 0 n]
  simp only [zero_add]
  rw [Measure.map_apply (hproj n) hB]
  refine measure_mono fun x hx => ?_
  simp only [Set.mem_preimage, B, Set.mem_ofPred_eq] at hx ⊢
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal hx.le

/-- **The typical set of a stationary ergodic source carries almost all the probability**
([Gray1990], §3.5): `P(A_ε^(n)) > 1 - ε` for large `n`. -/
theorem eventually_lt_typicalSet [Finite α] (hE : Ergodic shift S.twoSided) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 - ε < ((S.block n).toOuterMeasure (S.typicalSet n ε)).toReal :=
  S.eventually_of_tendsto hε (S.tendsto_neg_logb_block hE hε)

end Ergodic

end Cslib.Probability.StationarySource
