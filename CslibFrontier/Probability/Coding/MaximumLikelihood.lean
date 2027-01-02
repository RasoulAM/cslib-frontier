/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.NearestDecoding
public import CslibFrontier.Probability.Coding.Bhattacharyya
public import CslibFrontier.Probability.Coding.MaximumLikelihoodDecoder
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union

/-!
# Maximum-likelihood decoding of block codes

A maximum-likelihood decoder returns a message whose codeword gives the received word the
greatest probability. This file bounds its error on a memoryless channel by a sum of
Bhattacharyya products over the rival codewords, and compares it with nearest-codeword and
log-likelihood decoding.

[Roth2006] states the equivalence with nearest-codeword decoding on the binary symmetric channel
for all `p < 1 / 2` (Example 1.6). At `p = 0` a word outside the code has likelihood zero for every
codeword, so the implication from maximum likelihood to nearest needs `0 < p`.

## Main results

* `Cslib.Code.memorylessError_le_sum_bhattacharyya`: the union Bhattacharyya bound.
* `Cslib.Code.memorylessError_le_card_sub_one_mul_pow`: its form for a code of given distance.
* `Cslib.Code.memorylessError_qarySymmetric_le_bhattacharyya`: its weight-enumerator form for a
  linear code on the q-ary symmetric channel.
* `Cslib.Code.isMaximumLikelihoodDecoder_qarySymmetric_iff`: on the q-ary symmetric channel with
  `0 < p < 1 - 1 / q`, maximum likelihood is nearest-codeword decoding.
* `Cslib.Code.isMaximumLikelihoodDecoder_iff_logLikelihoodRatio`: decoding by log-likelihood
  ratios on a binary-input channel.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Example 1.6 (pp. 8–9) and
  Problems 1.7–1.9 (pp. 19–21), and Problem 4.19 (p. 125).
-/

public section

namespace Cslib.Code

open Finset Real Cslib.Probability

variable {ι F Y M : Type*} [Fintype ι]

section Union

variable [Fintype M] [DecidableEq M]

/-- The error at `m` is the total probability of the decoding regions of the other messages
[Roth2006], Problem 1.9(1), p. 20. -/
theorem memorylessError_eq_sum_region [DecidableEq ι] [Fintype Y] (W : F → PMF Y) (w : ι → F)
    (D : (ι → Y) → M) (m : M) :
    memorylessError W w D m =
      ∑ m' ∈ univ.erase m, ∑ y with D y = m', (PMF.pi (W ∘ w) y).toReal := by
  classical
  rw [memorylessError, PMF.toOuterMeasure_apply_toReal]
  trans ∑ y with D y ≠ m, (PMF.pi (W ∘ w) y).toReal
  · rw [sum_filter]
    exact sum_congr rfl fun y _ => by by_cases h : D y = m <;> simp [h]
  rw [← sum_fiberwise_of_maps_to (t := univ.erase m) (g := D) (by simp)]
  refine sum_congr rfl fun m' hm' => sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact ne_of_mem_erase hm'

/-- On each rival decoding region the likelihood is at most the geometric mean of the two
likelihoods [Roth2006], Problem 1.9(2), p. 20. -/
theorem memorylessError_le_sum_region_sqrt [DecidableEq ι] [Fintype Y] (W : F → PMF Y)
    {E : M → ι → F} {D : (ι → Y) → M}
    (hD : IsMaximumLikelihoodDecoder (fun x => PMF.pi (W ∘ x)) E D) (m : M) :
    memorylessError W (E m) D m ≤ ∑ m' ∈ univ.erase m, ∑ y with D y = m',
      √((PMF.pi (W ∘ E m) y).toReal * (PMF.pi (W ∘ E m') y).toReal) := by
  rw [memorylessError_eq_sum_region]
  refine sum_le_sum fun m' _ => sum_le_sum fun y hy => ?_
  obtain rfl := (mem_filter.mp hy).2
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hD y m)) ENNReal.toReal_nonneg

variable [DecidableEq F]

/-- **The union Bhattacharyya bound** [Roth2006], Problem 1.9(3), p. 21. The error of a
maximum-likelihood decoder at `m` is at most the sum over the other messages of the products of
symbol affinities, taken over the coordinates where the two codewords differ. -/
theorem memorylessError_le_sum_bhattacharyya [Finite Y] (W : F → PMF Y) {E : M → ι → F}
    {D : (ι → Y) → M} (hD : IsMaximumLikelihoodDecoder (fun x => PMF.pi (W ∘ x)) E D) (m : M) :
    memorylessError W (E m) D m ≤ ∑ m' ∈ univ.erase m,
      ∏ i with E m i ≠ E m' i, PMF.bhattacharyya (W (E m i)) (W (E m' i)) := by
  have hsub : {y | D y ≠ m} ⊆ ⋃ m' ∈ univ.erase m,
      {y | PMF.pi (W ∘ E m) y ≤ PMF.pi (W ∘ E m') y} := fun y hy =>
    Set.mem_iUnion₂.mpr ⟨D y, mem_erase.mpr ⟨hy, mem_univ _⟩, hD y m⟩
  exact (PMF.toOuterMeasure_toReal_mono _ hsub).trans
    ((PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _).trans
      (sum_le_sum fun m' _ => memoryless_likelihood_le_bhattacharyya W (E m) (E m')))

/-- When distinct input symbols have affinity at most `γ`, each rival contributes a power of `γ`.
Equality of all affinities gives [Roth2006], Problem 1.9(5) and (6), p. 21. -/
theorem memorylessError_le_sum_pow_hammingDist [Finite Y] (W : F → PMF Y) {γ : ℝ}
    (hγ : ∀ x x', x ≠ x' → PMF.bhattacharyya (W x) (W x') ≤ γ) {E : M → ι → F}
    {D : (ι → Y) → M} (hD : IsMaximumLikelihoodDecoder (fun x => PMF.pi (W ∘ x)) E D) (m : M) :
    memorylessError W (E m) D m ≤ ∑ m' ∈ univ.erase m, γ ^ hammingDist (E m) (E m') := by
  refine (memorylessError_le_sum_bhattacharyya W hD m).trans (sum_le_sum fun m' _ => ?_)
  rw [hammingDist, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => PMF.bhattacharyya_nonneg _ _)
    fun i hi => hγ _ _ (mem_filter.mp hi).2

omit [DecidableEq M] in
/-- An `(n, M, d)` code has maximum-likelihood error at most `(M - 1) γ ^ d`
[Roth2006], Problem 1.9(7), p. 21. -/
theorem memorylessError_le_card_sub_one_mul_pow [Finite Y] (W : F → PMF Y) {γ : ℝ}
    (hγ : ∀ x x', x ≠ x' → PMF.bhattacharyya (W x) (W x') ≤ γ) {E : M → ι → F}
    (hE : Function.Injective E) {D : (ι → Y) → M}
    (hD : IsMaximumLikelihoodDecoder (fun x => PMF.pi (W ∘ x)) E D) {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (Set.range E)) (m : M) :
    memorylessError W (E m) D m ≤ (Fintype.card M - 1) * γ ^ d := by
  classical
  have hM : 1 ≤ Fintype.card M := Fintype.card_pos_iff.mpr ⟨m⟩
  have hcard : (#(univ.erase m) : ℝ) = Fintype.card M - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub hM, Nat.cast_one]
  rw [← hcard, ← nsmul_eq_mul]
  rcases le_or_gt γ 1 with hγ1 | hγ1
  · refine (memorylessError_le_sum_pow_hammingDist W hγ hD m).trans
      (sum_le_card_nsmul _ _ (γ ^ d) fun m' hm' => ?_)
    have hne : E m ≠ E m' := hE.ne (ne_of_mem_erase hm').symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact pow_le_pow_of_le_one ((PMF.bhattacharyya_nonneg _ _).trans (hγ _ _ hi)) hγ1
      (Nat.cast_le.mp (hd.trans (minDist_le_hammingDist ⟨m, rfl⟩ ⟨m', rfl⟩ hne)))
  · rcases (univ.erase m).eq_empty_or_nonempty with h | h
    · exact (memorylessError_le_sum_pow_hammingDist W hγ hD m).trans (by simp [h])
    · refine (PMF.toOuterMeasure_toReal_le_one _ _).trans ?_
      rw [nsmul_eq_mul]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h.card_pos) (one_le_pow₀ hγ1.le)

end Union

section Symmetric

variable [DecidableEq F] [AddGroup F] [Fintype F] [Nontrivial F] {p : ℝ}

omit [DecidableEq F] [AddGroup F] in
/-- A given wrong symbol is less likely than the sent one exactly when `p < 1 - 1 / q`. -/
private theorem div_card_sub_one_lt_iff :
    p / (Fintype.card F - 1 : ℝ) < 1 - p ↔ p < 1 - 1 / (Fintype.card F : ℝ) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  rw [div_lt_iff₀ (sub_pos.mpr hq), lt_sub_comm, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

omit [DecidableEq F] [AddGroup F] in
private theorem div_card_sub_one_le_iff :
    p / (Fintype.card F - 1 : ℝ) ≤ 1 - p ↔ p ≤ 1 - 1 / (Fintype.card F : ℝ) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  rw [div_le_iff₀ (sub_pos.mpr hq), le_sub_comm, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Nearest-codeword decoding is maximum likelihood on the q-ary symmetric channel
[Roth2006], Problem 1.7, p. 19. The endpoint `p = 1 - 1 / q` is allowed. -/
theorem _root_.Cslib.BitString.IsNearestDecoder.isMaximumLikelihoodDecoder
    {E : M → ι → F} {D : (ι → F) → M} (hD : BitString.IsNearestDecoder E D)
    (hp : p ∈ Set.Icc 0 1) (hp' : p ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    IsMaximumLikelihoodDecoder (fun x => PMF.pi (qarySymmetric hp ∘ x)) E D := by
  intro y m
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    pi_qarySymmetric_apply_toReal, pi_qarySymmetric_apply_toReal]
  exact pow_mul_pow_sub_antitone (div_nonneg hp.1 (sub_pos.mpr hq).le)
    (div_card_sub_one_le_iff.mpr hp') (hD y m) hammingDist_le_card_fintype

/-- On the q-ary symmetric channel with `0 < p < 1 - 1 / q`, the maximum-likelihood decoders are
exactly the nearest-codeword decoders. For `q = 2` this is [Roth2006], Example 1.6, pp. 8–9, with
the endpoint `p = 0` excluded. -/
theorem isMaximumLikelihoodDecoder_qarySymmetric_iff (hp : p ∈ Set.Icc 0 1) (hp0 : 0 < p)
    (hp' : p < 1 - 1 / (Fintype.card F : ℝ)) {E : M → ι → F} {D : (ι → F) → M} :
    IsMaximumLikelihoodDecoder (fun x => PMF.pi (qarySymmetric hp ∘ x)) E D ↔
      BitString.IsNearestDecoder E D := by
  refine ⟨fun hD y m => ?_, fun hD => hD.isMaximumLikelihoodDecoder hp hp'.le⟩
  by_contra! hlt
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have ha : 0 < p / (Fintype.card F - 1 : ℝ) := div_pos hp0 (sub_pos.mpr hq)
  have hab := div_card_sub_one_lt_iff.mpr hp'
  have h := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hD y m)
  rw [pi_qarySymmetric_apply_toReal, pi_qarySymmetric_apply_toReal] at h
  have hn := hammingDist_le_card_fintype (x := E (D y)) (y := y)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
  refine h.not_gt ?_
  rw [hk, show Fintype.card ι - hammingDist (E m) y =
    (k + 1) + (Fintype.card ι - (hammingDist (E m) y + k + 1)) by omega,
    add_assoc _ k 1, pow_add _ _ (k + 1), pow_add (1 - p), mul_assoc]
  have hb := ha.trans hab
  gcongr

end Symmetric

/-- **The Bhattacharyya bound for a linear code** on the q-ary symmetric channel [Roth2006],
Problem 4.19, p. 125. The sum over nonzero codewords is the weight enumerator at the
Bhattacharyya coefficient without its constant term. It bounds the error of maximum-likelihood
decoding for each transmitted codeword. -/
theorem memorylessError_qarySymmetric_le_bhattacharyya [DecidableEq F] [Field F] [Fintype F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (C : Submodule F (ι → F)) [Fintype C]
    {D : (ι → F) → C}
    (hD : IsMaximumLikelihoodDecoder (fun x => PMF.pi (qarySymmetric hp ∘ x))
      (fun v : C => (v : ι → F)) D) (c : C) :
    memorylessError (qarySymmetric hp) (c : ι → F) D c ≤
      ∑ v ∈ univ.erase (0 : C), (2 * √(p * (1 - p) / (Fintype.card F - 1)) +
        p * (Fintype.card F - 2) / (Fintype.card F - 1)) ^ hammingNorm (v : ι → F) := by
  refine (memorylessError_le_sum_pow_hammingDist (qarySymmetric hp)
    (fun x x' h => (bhattacharyya_qarySymmetric hp h).le) hD c).trans_eq ?_
  refine sum_equiv (Equiv.subRight c) (fun v => ?_) fun v _ => ?_
  · simp [sub_eq_zero]
  · rw [hammingDist_comm, ← ForMathlib.hammingNorm_sub]
    rfl

/-- **Decoding by log-likelihood ratios** [Roth2006], Problem 1.8, pp. 19–20. On a memoryless
binary-input channel with positive transition probabilities, a decoder is maximum likelihood
exactly when its codeword maximizes `∑ⱼ (-1) ^ cⱼ μ(yⱼ)`, where `μ(y) = log₂ (W(y|0) / W(y|1))`. -/
theorem isMaximumLikelihoodDecoder_iff_logLikelihoodRatio [Finite Y] (W : Bool → PMF Y)
    (hW : ∀ b y, W b y ≠ 0) {E : M → ι → Bool} {D : (ι → Y) → M} :
    IsMaximumLikelihoodDecoder (fun x => PMF.pi (W ∘ x)) E D ↔ ∀ y m,
      ∑ i, (if E m i then -1 else 1) * logb 2 ((W false (y i)).toReal / (W true (y i)).toReal) ≤
        ∑ i, (if E (D y) i then -1 else 1) *
          logb 2 ((W false (y i)).toReal / (W true (y i)).toReal) := by
  have hpos (b : Bool) (y : Y) : 0 < (W b y).toReal :=
    ENNReal.toReal_pos (hW b y) (PMF.apply_ne_top _ _)
  have hprod (x : ι → Bool) (y : ι → Y) :
      (PMF.pi (W ∘ x) y).toReal = ∏ i, (W (x i) (y i)).toReal := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    rfl
  have hsum (x : ι → Bool) (y : ι → Y) :
      ∑ i, (if x i then -1 else 1) * logb 2 ((W false (y i)).toReal / (W true (y i)).toReal) =
        2 * logb 2 (PMF.pi (W ∘ x) y).toReal -
          ∑ i, (logb 2 (W false (y i)).toReal + logb 2 (W true (y i)).toReal) := by
    rw [hprod, logb_prod _ _ fun i _ => (hpos _ _).ne', mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [logb_div (hpos _ _).ne' (hpos _ _).ne']
    cases x i
    · simp only [Bool.false_eq_true, ite_false]
      ring
    · simp only [ite_true]
      ring
  refine forall₂_congr fun y m => ?_
  have hpi (x : ι → Bool) : 0 < (PMF.pi (W ∘ x) y).toReal := by
    rw [hprod]
    exact prod_pos fun i _ => hpos _ _
  rw [hsum, hsum, sub_le_sub_iff_right, mul_le_mul_iff_right₀ two_pos,
    logb_le_logb one_lt_two (hpi _) (hpi _),
    ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

end Cslib.Code
