/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Conditioning
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.Analysis.Convex.Integral

/-!
# Discrete Shannon entropy

Entropy is measured in bits. For arbitrary discrete laws, `extendedEntropy` allows infinity.
The real-valued `entropy` agrees with it on finite alphabets.
On finite alphabets conditional entropy is the joint entropy minus the entropy of the
observed first component. For general discrete laws we average conditional entropies directly.
For a joint distribution presented as a marginal and a conditional
kernel, this is exactly the average entropy of the kernel. Both descriptions use ordinary PMFs.

The deterministic chain rule accounts for all the entropy of a source after exposing a function
and then a predicate. This is the entropy accounting used in the OWF-to-PRG construction; an
entropy identity alone makes no claim about computational indistinguishability.

## Main definitions

* `Cslib.Probability.PMF.surprisal`: information content of a supported outcome in bits.
* `Cslib.Probability.PMF.extendedEntropy`: discrete Shannon entropy with values in `ℝ≥0∞`.
* `Cslib.Probability.PMF.entropy`: finite Shannon entropy.
* `Cslib.Probability.PMF.extendedConditionalEntropy`: average entropy given a discrete observation.
* `Cslib.Probability.PMF.conditionalEntropy`: remaining entropy after an observation.

## Main results

* `Cslib.Probability.PMF.extendedEntropy_eq_zero_iff`: zero entropy characterizes point masses.
* `Cslib.Probability.PMF.extendedEntropy_map_eq_iff`: with finite observed entropy, preservation
  is equivalent to injectivity on the support.

* `Cslib.Probability.PMF.extendedEntropy_chain_rule`: additive chain rule for discrete laws.
* `Cslib.Probability.PMF.entropy_bind_pair`, `.entropy_bind_sigma`: joint entropy decompositions.
* `Cslib.Probability.PMF.conditionalEntropy_eq_sum`: average of conditional entropies.
* `Cslib.Probability.PMF.conditionalEntropy_map_fst_ge`: forgetting observations increases entropy.
* `Cslib.Probability.PMF.entropy_chain_rule_deterministic`,
  `.conditionalEntropy_le_add_conditionalEntropy`: deterministic chain rule and conditional entropy
  subadditivity along an intermediate observation.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Sections 3.3 and 5.
  Section 5 uses `H(g(W)) + H(P(W) | g(W)) + H(W | g(W), P(W)) = H(W)` to count output bits.

* [PolyanskiyWu2025], prepublication 2024-08-16, pp. 8–9 and 11–12, Definitions 1.1–1.2
  and Theorem 1.4(a,c,e). We use the law itself, including product laws, and base two.
  For (e), the first coordinate is observed and the second is predicted. The chain rule
  and subadditivity both hold without any finiteness premise.
  Part (d) for discrete observations has an extra equality case at infinity, as shown
  in `CslibFrontier.Probability.Entropy.Infinite`.
  For the equality criterion in (f), we require finite observed entropy since equality at
  infinity alone need not imply injectivity.

Adapted from Probability/Entropy.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the shared PMF and conditioning APIs.
-/

public section

namespace Cslib.Probability.PMF

variable {α β γ : Type*}

/-- Information content of an outcome, in bits. For finite entropy sums we assign zero at null
outcomes, which are never sampled. Identities requiring positive mass explicitly require support
membership. -/
@[expose] noncomputable def surprisal (p : PMF α) (a : α) : ℝ := -Real.logb 2 (p a).toReal

/-- Information content is nonnegative, including the chosen value at null outcomes. -/
theorem surprisal_nonneg (p : PMF α) (a : α) : 0 ≤ surprisal p a :=
  neg_nonneg.mpr (Real.logb_nonpos (by norm_num) ENNReal.toReal_nonneg (toReal_apply_le_one p a))

/-- A lower bound on the outcome's probability bounds its information content. -/
theorem surprisal_le_of_mass_ge (p : PMF α) (a : α) {bound : ℝ}
    (hmass : (2 : ℝ) ^ (-bound) ≤ (p a).toReal) : surprisal p a ≤ bound := by
  have hpos : 0 < (p a).toReal := lt_of_lt_of_le (by positivity) hmass
  rwa [surprisal, neg_le, Real.le_logb_iff_rpow_le (by norm_num) hpos]

/-- On the support, an upper information bound is exactly a lower probability bound. -/
theorem surprisal_le_iff_mass_ge (p : PMF α) (a : α) (ha : a ∈ p.support) {bound : ℝ} :
    surprisal p a ≤ bound ↔ (2 : ℝ) ^ (-bound) ≤ (p a).toReal := by
  rw [surprisal, neg_le, Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
    (ENNReal.toReal_pos ha (PMF.apply_ne_top _ _))]

/-- A supported outcome with zero surprisal carries probability `1`. -/
theorem apply_eq_one_of_surprisal_eq_zero (p : PMF α) {a : α}
    (ha : a ∈ p.support) (h0 : surprisal p a = 0) : p a = 1 := by
  refine (ENNReal.toReal_eq_one_iff (p a)).1 ((toReal_apply_le_one p a).antisymm ?_)
  simpa using (surprisal_le_iff_mass_ge p a ha (bound := 0)).1 h0.le

/-- Shannon entropy of a finite distribution, in bits. Zero masses contribute zero. -/
noncomputable def entropy [Finite α] (p : PMF α) : ℝ :=
  let := Fintype.ofFinite α
  (∑ a, Real.negMulLog (p a).toReal) / Real.log 2

/-- The finite sum formula does not depend on the choice of enumeration. -/
theorem entropy_eq_sum [Fintype α] (p : PMF α) :
    entropy p = (∑ a, Real.negMulLog (p a).toReal) / Real.log 2 := by
  rw [entropy, Subsingleton.elim (Fintype.ofFinite α) ‹Fintype α›]

/-- Entropy is the expected information content `-log₂ p(a)`. -/
theorem entropy_eq_sum_surprisal [Fintype α] (p : PMF α) :
    entropy p = ∑ a, (p a).toReal * surprisal p a := by
  simp only [entropy_eq_sum, Finset.sum_div, Real.negMulLog, surprisal, Real.logb,
    neg_div, neg_mul, mul_neg, mul_div_assoc]

/-- Finite entropy is nonnegative. -/
theorem entropy_nonneg [Finite α] (p : PMF α) : 0 ≤ entropy p := by
  let := Fintype.ofFinite α
  rw [entropy_eq_sum_surprisal]
  exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg p a)

/-- A deterministic value carries no entropy. -/
@[simp] theorem entropy_pure [Finite α] (a : α) : entropy (PMF.pure a) = 0 := by
  classical
  simp [entropy, PMF.pure_apply, apply_ite]

/-- A uniform sample has the logarithm of its cardinality as entropy. -/
@[simp] theorem entropy_uniform [Fintype α] [Nonempty α] :
    entropy (PMF.uniformOfFintype α) = Real.logb 2 (Fintype.card α) := by
  simp [entropy_eq_sum, PMF.uniformOfFintype_apply, Real.negMulLog, Real.log_inv, Real.logb,
    Fintype.card_ne_zero]

/-- Uniform sampling maximizes entropy on a fixed finite type. -/
theorem entropy_le_log_card [Fintype α] (p : PMF α) :
    entropy p ≤ Real.logb 2 (Fintype.card α) := by
  let : Nonempty α := ⟨p.support_nonempty.choose⟩
  have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := fun a => (p a).toReal)
    (fun _ _ => by positivity) (by simp [Fintype.card_ne_zero]) (fun _ _ => ENNReal.toReal_nonneg)
  rw [entropy_eq_sum, Real.logb, div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  exact (mul_le_mul_iff_right₀ (a := (Fintype.card α : ℝ)⁻¹) (by positivity)).1 <| by
    simpa [smul_eq_mul, ← Finset.mul_sum, sum_toReal, Real.negMulLog, Real.log_inv] using h

/-- Entropy of a deterministic observation, averaged over its original source. -/
theorem entropy_map_eq_sum [Fintype α] [Finite β] (p : PMF α) (f : α → β) :
    entropy (p.map f) = ∑ a, (p a).toReal * surprisal (p.map f) (f a) := by
  let := Fintype.ofFinite β
  rw [entropy_eq_sum_surprisal, sum_map_mul]

open scoped ENNReal

/-- Shannon entropy in bits for any discrete law, allowing infinite expectation.
Applied to a law on a product, this is joint entropy. -/
noncomputable def extendedEntropy (p : PMF α) : ℝ≥0∞ :=
  ∑' a, p a * ENNReal.ofReal (surprisal p a)

/-- The expected information content, including when the series diverges. -/
theorem extendedEntropy_eq_tsum (p : PMF α) :
    extendedEntropy p = ∑' a, p a * ENNReal.ofReal (surprisal p a) := by
  rw [extendedEntropy]

/-- On a finite alphabet the extended value agrees with the real entropy in bits. -/
theorem extendedEntropy_eq_ofReal [Finite α] (p : PMF α) :
    extendedEntropy p = ENNReal.ofReal (entropy p) := by
  let := Fintype.ofFinite α
  rw [extendedEntropy, tsum_fintype, entropy_eq_sum_surprisal,
    ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg p a)]
  exact Finset.sum_congr rfl fun a _ => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top a)]

private theorem weighted_surprisal_map_le (p : PMF α) (f : α → β) (a : α) :
    p a * ENNReal.ofReal (surprisal (p.map f) (f a)) ≤ p a * ENNReal.ofReal (surprisal p a) := by
  by_cases ha : p a = 0
  · simp [ha]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (neg_le_neg
    (Real.logb_le_logb_of_le one_lt_two (ENNReal.toReal_pos ha (p.apply_ne_top a))
      (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_map_apply p f a))))) _

/-- Deterministic processing cannot increase discrete entropy, even for infinite alphabets. -/
theorem extendedEntropy_map_le (p : PMF α) (f : α → β) :
    extendedEntropy (p.map f) ≤ extendedEntropy p := by
  rw [extendedEntropy, tsum_map_mul, extendedEntropy]
  exact tsum_le_tsum (weighted_surprisal_map_le p f)

/-- Injectivity on the support suffices to preserve entropy even when it is infinite. -/
theorem extendedEntropy_map_of_injOn (p : PMF α) {f : α → β} (hf : Set.InjOn f p.support) :
    extendedEntropy (p.map f) = extendedEntropy p := by
  let : Nonempty α := ⟨p.support_nonempty.choose⟩
  exact (extendedEntropy_map_le p f).antisymm <| by
    simpa only [PMF.map_comp, map_congr_on_support p (Function.invFunOn f p.support ∘ f) id
      fun _ ha => hf.leftInvOn_invFunOn ha, PMF.map_id] using
      extendedEntropy_map_le (p.map f) (Function.invFunOn f p.support)

/-- If the observed entropy is finite, equality forces the observation to distinguish
all supported outcomes. The finiteness condition rules out equality at infinity. -/
theorem extendedEntropy_map_eq_iff (p : PMF α) (f : α → β)
    (hfin : extendedEntropy (p.map f) ≠ ⊤) :
    extendedEntropy (p.map f) = extendedEntropy p ↔ Set.InjOn f p.support := by
  classical
  refine ⟨?_, extendedEntropy_map_of_injOn p⟩
  intro he a ha b hb hab
  by_contra hne
  have hlt : p a < p.map f (f a) := by
    rw [PMF.map_apply]
    refine lt_of_lt_of_le ?_ (sum_le_tsum {a, b})
    rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_left hab]
    exact ENNReal.lt_add_right (p.apply_ne_top a) hb
  have hs : surprisal (p.map f) (f a) < surprisal p a :=
    neg_lt_neg (Real.logb_lt_logb one_lt_two (ENNReal.toReal_pos ha (p.apply_ne_top a))
      ((ENNReal.toReal_lt_toReal (p.apply_ne_top a) (PMF.apply_ne_top _ _)).2 hlt))
  rw [extendedEntropy, tsum_map_mul] at he hfin
  exact he.not_lt (ENNReal.tsum_lt_tsum (i := a) hfin (weighted_surprisal_map_le p f)
    (ENNReal.mul_lt_mul_right ha (p.apply_ne_top a)
      ((ENNReal.ofReal_lt_ofReal_iff ((surprisal_nonneg _ _).trans_lt hs)).2 hs)))

/-- A discrete law has zero entropy exactly when it is concentrated at one outcome. -/
theorem extendedEntropy_eq_zero_iff (p : PMF α) :
    extendedEntropy p = 0 ↔ p.support.Subsingleton := by
  have hc : extendedEntropy (p.map (Function.const α ())) = 0 := by
    rw [PMF.map_const, extendedEntropy_eq_ofReal, entropy_pure, ENNReal.ofReal_zero]
  have h := extendedEntropy_map_eq_iff p (Function.const α ()) (hc ▸ ENNReal.zero_ne_top)
  rw [hc, eq_comm] at h
  exact h.trans ⟨fun hf _ ha _ hb => hf ha hb rfl, fun hs _ ha _ hb _ => hs ha hb⟩

/-- A deterministic observation cannot increase entropy. -/
theorem entropy_map_le [Finite α] [Finite β] (p : PMF α) (f : α → β) :
    entropy (p.map f) ≤ entropy p := by
  simpa only [extendedEntropy_eq_ofReal, ENNReal.ofReal_le_ofReal_iff (entropy_nonneg p)] using
    extendedEntropy_map_le p f

/-- A deterministic observation preserves finite entropy exactly when it separates the
supported outcomes. A collision outside the support loses no information. -/
theorem entropy_map_eq_iff [Finite α] [Finite β] (p : PMF α) (f : α → β) :
    entropy (p.map f) = entropy p ↔ Set.InjOn f p.support := by
  have hfin : extendedEntropy (p.map f) ≠ ⊤ := by
    rw [extendedEntropy_eq_ofReal]
    exact ENNReal.ofReal_ne_top
  simpa only [extendedEntropy_eq_ofReal,
    ENNReal.ofReal_eq_ofReal_iff (entropy_nonneg _) (entropy_nonneg _)] using
    extendedEntropy_map_eq_iff p f hfin

/-- A finite law carries no entropy exactly when its support has at most one element. -/
theorem entropy_eq_zero_iff [Finite α] (p : PMF α) :
    entropy p = 0 ↔ p.support.Subsingleton := by
  rw [← extendedEntropy_eq_zero_iff, extendedEntropy_eq_ofReal, ENNReal.ofReal_eq_zero]
  exact ⟨fun h => h.le, fun h => h.antisymm (entropy_nonneg p)⟩

/-- Injective re-encoding preserves entropy. -/
theorem entropy_map_of_injective [Finite α] [Finite β] (p : PMF α) {f : α → β}
    (hf : Function.Injective f) : entropy (p.map f) = entropy p :=
  (entropy_map_eq_iff p f).2 hf.injOn

open Filter MeasureTheory in
private theorem negMulLog_bind (p : PMF α) (k : α → PMF β) (b : β) :
    let lhs := ∑' a, p a * ENNReal.ofReal (Real.negMulLog (k a b).toReal)
    let rhs := ENNReal.ofReal (Real.negMulLog (p.bind k b).toReal)
    lhs ≤ rhs ∧ (lhs = rhs → ∀ a ∈ p.support, k a b = p.bind k b) := by
  let : MeasurableSpace α := ⊤
  let f := fun a => (k a b).toReal
  have hf : Integrable f p.toMeasure :=
    Integrable.of_bound (show Measurable f from fun _ _ => trivial).aestronglyMeasurable 1
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact toReal_apply_le_one _ _)
  have hg : Integrable (Real.negMulLog ∘ f) p.toMeasure :=
    Integrable.of_bound (show Measurable (Real.negMulLog ∘ f) from fun _ _ =>
      trivial).aestronglyMeasurable 1 (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg
          (Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_apply_le_one _ _))]
        exact (Real.negMulLog_le_one_sub_self ENNReal.toReal_nonneg).trans
          (sub_le_self _ ENNReal.toReal_nonneg))
  have h := Real.strictConcaveOn_negMulLog.ae_eq_const_or_lt_map_average
    Real.continuous_negMulLog.continuousOn isClosed_Ici
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hf hg
  have he : (⨍ a, f a ∂p.toMeasure) = (p.bind k b).toReal := by
    rw [average_eq_integral, integral_toMeasure_eq_tsum p hf, bind_apply_toReal_tsum]
  rw [he] at h
  rcases h with h | h
  · have hc : ∀ a ∈ p.support, k a b = p.bind k b := by
      rw [Filter.EventuallyEq, ae_iff, p.toMeasure_apply_eq_zero_iff (by trivial)] at h
      intro a ha
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
        (of_not_not fun hn => Set.disjoint_left.mp h ha hn)
    exact ⟨(tsum_mul_eq_const_of_support p fun a ha => by rw [hc a ha]).le, fun _ => hc⟩
  · have hn : 0 ≤ᵐ[p.toMeasure] Real.negMulLog ∘ f :=
      Eventually.of_forall fun a =>
        Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_apply_le_one _ _)
    rw [average_eq_integral] at h
    have hl := (ENNReal.ofReal_lt_ofReal_iff ((integral_nonneg_of_ae hn).trans_lt h)).mpr h
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun a => Real.negMulLog (f a)) hg hn,
      PMF.lintegral_toMeasure p (fun _ _ => trivial)] at hl
    exact ⟨hl.le, fun heq => (hl.ne heq).elim⟩

private theorem extendedEntropy_eq_negMulLog (p : PMF α) :
    extendedEntropy p = (∑' a, ENNReal.ofReal (Real.negMulLog (p a).toReal)) /
      ENNReal.ofReal (Real.log 2) := by
  rw [extendedEntropy_eq_tsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (Real.log_pos one_lt_two),
    Real.negMulLog, neg_mul, ← mul_neg, mul_div_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (p.apply_ne_top a), neg_div, ← Real.logb, surprisal]

/-- The entropy of a discrete mixture bounds the average entropy of its components. -/
theorem tsum_mul_extendedEntropy_le_extendedEntropy_bind (p : PMF α) (k : α → PMF β) :
    (∑' a, p a * extendedEntropy (k a)) ≤ extendedEntropy (p.bind k) := by
  simp only [extendedEntropy_eq_negMulLog, div_eq_mul_inv, ← mul_assoc,
    ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact mul_le_mul_left (tsum_le_tsum (fun b => (negMulLog_bind p k b).1)) _

/-- Equality in the entropy bound for a discrete mixture with finite entropy forces every
positive-weight component to be the mixture itself. -/
theorem tsum_mul_extendedEntropy_eq_iff (p : PMF α) (k : α → PMF β) :
    (∑' a, p a * extendedEntropy (k a)) = extendedEntropy (p.bind k) ↔
      (∑' a, p a * extendedEntropy (k a)) = ⊤ ∨ ∀ a ∈ p.support, k a = p.bind k := by
  constructor
  · intro he
    refine or_iff_not_imp_left.mpr fun hfin a ha => ?_
    simp only [extendedEntropy_eq_negMulLog, div_eq_mul_inv, ← mul_assoc,
      ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left] at he hfin
    rw [tsum_comm] at he hfin
    have hc : ENNReal.ofReal (Real.log 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
    ext b
    refine (negMulLog_bind p k b).2 ?_ a ha
    by_contra hne
    apply he.not_lt
    apply ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hc)
    refine ENNReal.tsum_lt_tsum (i := b) ?_ (fun j => (negMulLog_bind p k j).1)
      (lt_of_le_of_ne (negMulLog_bind p k b).1 hne)
    intro htop
    rw [htop, ENNReal.top_mul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hfin
    exact hfin rfl
  · rintro (ht | h)
    · exact (tsum_mul_extendedEntropy_le_extendedEntropy_bind p k).antisymm (ht ▸ le_top)
    exact tsum_mul_eq_const_of_support p fun a ha => congrArg extendedEntropy (h a ha)

/-- Mixing finite distributions cannot lower their average entropy. -/
theorem sum_mul_entropy_le_entropy_bind [Fintype α] [Finite β]
    (p : PMF α) (kernel : α → PMF β) :
    (∑ a, (p a).toReal * entropy (kernel a)) ≤ entropy (p.bind kernel) := by
  have h := tsum_mul_extendedEntropy_le_extendedEntropy_bind p kernel
  simp only [tsum_fintype, extendedEntropy_eq_ofReal] at h
  apply (ENNReal.ofReal_le_ofReal_iff (entropy_nonneg _)).mp
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (entropy_nonneg _)]
  simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using h

/-- Discrete chain rule for dependent alphabets. The sum is meaningful even if the
first sample or some conditional law has infinite entropy. -/
theorem extendedEntropy_bind_sigma {β : α → Type*} (p : PMF α) (k : (a : α) → PMF (β a)) :
    extendedEntropy (p.bind fun a => (k a).map (Sigma.mk a)) =
      extendedEntropy p + ∑' a, p a * extendedEntropy (k a) := by
  rw [extendedEntropy, tsum_sigma', extendedEntropy, ← tsum_add]
  refine tsum_congr fun a => ?_
  rw [extendedEntropy, ← ENNReal.tsum_mul_left,
    ← one_mul (p a * ENNReal.ofReal (surprisal p a)), ← (k a).tsum_coe,
    ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun b => ?_
  rw [bind_sigma_apply]
  by_cases ha : p a = 0
  · simp [ha]
  by_cases hb : k a b = 0
  · simp [hb]
  have hs : surprisal (p.bind fun i => (k i).map (Sigma.mk i)) ⟨a, b⟩ =
      surprisal p a + surprisal (k a) b := by
    rw [surprisal, bind_sigma_apply, ENNReal.toReal_mul,
      Real.logb_mul (ENNReal.toReal_ne_zero.mpr ⟨ha, p.apply_ne_top a⟩)
        (ENNReal.toReal_ne_zero.mpr ⟨hb, (k a).apply_ne_top b⟩), neg_add, surprisal, surprisal]
  rw [hs, ENNReal.ofReal_add (surprisal_nonneg _ _) (surprisal_nonneg _ _), mul_add,
    mul_assoc, mul_left_comm (k a b), mul_assoc]

/-- Conditional entropy of the second coordinate given the first for a discrete joint law.
A null observation contributes zero regardless of the choice of conditional law there. -/
@[expose] noncomputable def extendedConditionalEntropy (joint : PMF (α × β)) : ℝ≥0∞ :=
  ∑' a, joint.map Prod.fst a * extendedEntropy (conditionalSnd joint a)

/-- Chain rule for a discrete sample paired with the output of a kernel. -/
theorem extendedEntropy_bind_pair (p : PMF α) (k : α → PMF β) :
    extendedEntropy (p.bind fun a => (k a).map (a, ·)) =
      extendedEntropy p + ∑' a, p a * extendedEntropy (k a) := by
  rw [← extendedEntropy_bind_sigma p k,
    ← extendedEntropy_map_of_injOn _ (Equiv.sigmaEquivProd α β).injective.injOn]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Equiv.sigmaEquivProd_apply]

/-- The discrete chain rule uses addition and therefore never subtracts infinities. -/
theorem extendedEntropy_chain_rule (joint : PMF (α × β)) :
    extendedEntropy joint =
      extendedEntropy (joint.map Prod.fst) + extendedConditionalEntropy joint := by
  rw [extendedConditionalEntropy, ← extendedEntropy_bind_pair, bind_conditionalSnd]

/-- Entropy also decomposes when the second sample's alphabet depends on the first. -/
theorem entropy_bind_sigma {β : α → Type*} [Fintype α] [∀ a, Finite (β a)]
    (p : PMF α) (kernel : (a : α) → PMF (β a)) :
    entropy (p.bind (fun a => (kernel a).map (Sigma.mk a))) =
      entropy p + ∑ a, (p a).toReal * entropy (kernel a) := by
  have h := congrArg ENNReal.toReal (extendedEntropy_bind_sigma p kernel)
  simp only [extendedEntropy_eq_ofReal, tsum_fintype] at h
  have hf (a : α) : p a * ENNReal.ofReal (entropy (kernel a)) ≠ ⊤ :=
    ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun a _ => hf a),
    ENNReal.toReal_sum fun a _ => hf a] at h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (entropy_nonneg _)] using h

/-- The joint entropy is the marginal entropy plus the average conditional entropy. -/
theorem entropy_bind_pair [Fintype α] [Finite β] (p : PMF α) (kernel : α → PMF β) :
    entropy (p.bind (fun a => (kernel a).map (a, ·))) =
      entropy p + ∑ a, (p a).toReal * entropy (kernel a) := by
  rw [← entropy_bind_sigma p kernel,
    ← entropy_map_of_injective _ (Equiv.sigmaEquivProd α β).injective]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Equiv.sigmaEquivProd_apply]

/-- Independent sources add their entropies. -/
theorem entropy_prod [Finite α] [Finite β] (p : PMF α) (q : PMF β) :
    entropy (p.bind (fun a => q.map (a, ·))) = entropy p + entropy q := by
  let := Fintype.ofFinite α
  rw [entropy_bind_pair, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Entropy of the second component given the first, in bits. -/
@[expose] noncomputable def conditionalEntropy [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  entropy joint - entropy (joint.map Prod.fst)

/-- Conditioning leaves nonnegative entropy. -/
theorem conditionalEntropy_nonneg [Finite α] [Finite β] (joint : PMF (α × β)) :
    0 ≤ conditionalEntropy joint := sub_nonneg.mpr (entropy_map_le joint Prod.fst)

/-- A constant observation reveals nothing about the sampled value. -/
@[simp] theorem conditionalEntropy_map_const [Finite α] [Finite β] (p : PMF β) (a : α) :
    conditionalEntropy (p.map (a, ·)) = entropy p := by
  simp [conditionalEntropy, entropy_map_of_injective p (Prod.mk_right_injective a),
    PMF.map_comp, show Prod.fst ∘ (a, ·) = Function.const β a from rfl, PMF.map_const]

/-- The difference-of-entropies definition equals the usual average of conditional entropies. -/
theorem conditionalEntropy_bind_pair [Fintype α] [Finite β]
    (p : PMF α) (kernel : α → PMF β) :
    conditionalEntropy (p.bind (fun a => (kernel a).map (a, ·))) =
      ∑ a, (p a).toReal * entropy (kernel a) := by
  simp [conditionalEntropy, entropy_bind_pair]

/-- When a branch index is public, its remaining conditional entropy is the average over
branches. The observed alphabet may depend on the index, as with variable-length hashes. -/
theorem conditionalEntropy_bind_sigma {β : α → Type*}
    [Fintype α] [∀ a, Finite (β a)] [Finite γ]
    (p : PMF α) (kernel : (a : α) → PMF (β a × γ)) :
    conditionalEntropy (p.bind (fun a => (kernel a).map
      (fun pair => ((⟨a, pair.1⟩ : Sigma β), pair.2)))) =
        ∑ a, (p a).toReal * conditionalEntropy (kernel a) := by
  have h := entropy_map_of_injective (p.bind fun a => (kernel a).map (Sigma.mk a))
    (Equiv.sigmaProdDistrib β γ).symm.injective
  have hfst := entropy_bind_sigma p fun a => (kernel a).map Prod.fst
  simp only [conditionalEntropy, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Equiv.sigmaProdDistrib_symm_apply, entropy_bind_sigma] at h hfst ⊢
  simp only [h, hfst, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]

/-- For any joint law, conditional entropy averages the normalized conditional distributions. -/
theorem conditionalEntropy_eq_sum [Fintype α] [Finite β] (joint : PMF (α × β)) :
    conditionalEntropy joint =
      ∑ a, ((joint.map Prod.fst) a).toReal * entropy (conditionalSnd joint a) := by
  simpa only [bind_conditionalSnd] using
    conditionalEntropy_bind_pair (joint.map Prod.fst) (conditionalSnd joint)

/-- On finite alphabets the conditional expectation agrees with the entropy difference. -/
theorem extendedConditionalEntropy_eq_ofReal [Finite α] [Finite β] (joint : PMF (α × β)) :
    extendedConditionalEntropy joint = ENNReal.ofReal (conditionalEntropy joint) := by
  let := Fintype.ofFinite α
  rw [extendedConditionalEntropy, tsum_fintype, conditionalEntropy_eq_sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (entropy_nonneg _)]
  simp only [extendedEntropy_eq_ofReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- Observing a discrete first coordinate cannot increase the entropy of the second. -/
theorem extendedConditionalEntropy_le_extendedEntropy_map_snd (joint : PMF (α × β)) :
    extendedConditionalEntropy joint ≤ extendedEntropy (joint.map Prod.snd) := by
  have h := tsum_mul_extendedEntropy_le_extendedEntropy_bind
    (joint.map Prod.fst) (conditionalSnd joint)
  rwa [← map_snd_bind_pair, bind_conditionalSnd] at h

/-- Equality in the discrete conditioning bound holds exactly for independent coordinates
or infinite conditional entropy. The second case corrects the unrestricted equality claim
for discrete observations in [PolyanskiyWu2025], Theorem 1.4(d), p. 11. -/
theorem extendedConditionalEntropy_eq_iff (joint : PMF (α × β)) :
    extendedConditionalEntropy joint = extendedEntropy (joint.map Prod.snd) ↔
      extendedConditionalEntropy joint = ⊤ ∨
        joint = (joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·) := by
  have hm : (joint.map Prod.fst).bind (conditionalSnd joint) = joint.map Prod.snd := by
    rw [← map_snd_bind_pair, bind_conditionalSnd]
  have h := tsum_mul_extendedEntropy_eq_iff (joint.map Prod.fst) (conditionalSnd joint)
  rw [hm] at h
  rw [extendedConditionalEntropy, h]
  apply or_congr_right
  constructor
  · intro he
    exact (bind_conditionalSnd joint).symm.trans
      (bind_congr_on_support _ _ _ fun a ha => congrArg (PMF.map (a, ·)) (he a ha))
  · intro he a ha
    exact (congrArg (fun p => conditionalSnd p a) he).trans
      (conditionalSnd_bind_pair _ _ a ha)

/-- Joint entropy is subadditive, including for infinite discrete alphabets. -/
theorem extendedEntropy_le_add_marginals (joint : PMF (α × β)) :
    extendedEntropy joint ≤ extendedEntropy (joint.map Prod.fst) +
      extendedEntropy (joint.map Prod.snd) := by
  rw [extendedEntropy_chain_rule joint]
  exact add_le_add_right (extendedConditionalEntropy_le_extendedEntropy_map_snd joint) _

/-- Observing a function of the input leaves at least the average entropy of the output kernel.
The observation may merge inputs, including inputs whose conditional laws differ. -/
theorem conditionalEntropy_observe_ge [Fintype α] [Finite β] [Finite γ]
    (p : PMF α) (kernel : α → PMF β) (observe : α → γ) :
    (∑ a, (p a).toReal * entropy (kernel a)) ≤
      conditionalEntropy (p.bind (fun a => (kernel a).map (observe a, ·))) := by
  let := Fintype.ofFinite γ
  rw [← sum_conditionalSnd_map p observe fun _ a => entropy (kernel a),
    ← sum_map_mul p observe fun c =>
      ∑ a, (conditionalSnd (p.map fun x => (observe x, x)) c a).toReal * entropy (kernel a)]
  refine (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_mul_entropy_le_entropy_bind _ kernel) ENNReal.toReal_nonneg).trans_eq ?_
  rw [← conditionalEntropy_bind_pair]
  exact congrArg conditionalEntropy <| by
    simpa only [PMF.map_comp, Function.comp_def, PMF.map_bind, PMF.bind_bind, PMF.bind_map] using
      congrArg (·.bind fun pair => (kernel pair.2).map (pair.1, ·))
        (bind_conditionalSnd (p.map fun a => (observe a, a)))

/-- Replacing the observation by a function of it can only increase conditional entropy. -/
theorem conditionalEntropy_map_fst_ge [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) (observe : α → γ) :
    conditionalEntropy joint ≤
      conditionalEntropy (joint.map (fun pair => (observe pair.1, pair.2))) := by
  let := Fintype.ofFinite α
  conv_rhs => rw [← bind_conditionalSnd joint]
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, ← conditionalEntropy_eq_sum] using
    conditionalEntropy_observe_ge (joint.map Prod.fst) (conditionalSnd joint) observe

/-- Conditional entropy is the expected information content of the hidden value after its
observation. Null observations are automatically weighted by zero. -/
theorem conditionalEntropy_eq_sum_surprisal [Fintype α] [Fintype β]
    (joint : PMF (α × β)) :
    conditionalEntropy joint =
      ∑ pair, (joint pair).toReal * surprisal (conditionalSnd joint pair.1) pair.2 := by
  simp only [conditionalEntropy_eq_sum, Fintype.sum_prod_type, entropy_eq_sum_surprisal,
    Finset.mul_sum, ← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]

/-- When `H(Y | X) = 0`, every supported pair `(a, b)` has the same mass as its first marginal. -/
theorem conditionalEntropy_eq_zero_apply_eq_fst [Finite α] [Finite β]
    (joint : PMF (α × β)) (h0 : conditionalEntropy joint = 0)
    {a : α} {b : β} (hmem : (a, b) ∈ joint.support) :
    joint (a, b) = (joint.map Prod.fst) a := by
  rcases And.intro (nonempty_fintype α) (nonempty_fintype β) with ⟨⟨_⟩, ⟨_⟩⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg _ _)).1
    (conditionalEntropy_eq_sum_surprisal joint ▸ h0) (a, b) (Finset.mem_univ _)
  rw [← marginal_mul_conditionalSnd, apply_eq_one_of_surprisal_eq_zero _
    ((mem_support_conditionalSnd_iff joint a
      ((PMF.mem_support_map_iff ..).2 ⟨(a, b), hmem, rfl⟩) b).2 hmem)
    ((mul_eq_zero.1 hterm).resolve_left (ENNReal.toReal_pos hmem (joint.apply_ne_top _)).ne'),
    mul_one]

/-- Side information leaves at most the logarithm of the unobserved alphabet's size. -/
theorem conditionalEntropy_le_log_card [Finite α] [Fintype β] (joint : PMF (α × β)) :
    conditionalEntropy joint ≤ Real.logb 2 (Fintype.card β) := by
  let := Fintype.ofFinite α
  simpa only [conditionalEntropy_eq_sum] using sum_mul_le _ _ _ fun _ => entropy_le_log_card _

/-- A bit has at most one bit of conditional entropy. -/
theorem conditionalEntropy_bool_le_one [Finite α] (joint : PMF (α × Bool)) :
    conditionalEntropy joint ≤ 1 := by
  simpa using conditionalEntropy_le_log_card joint

/-- If an observation determines a value except on bad observations, its remaining entropy is
at most the bad probability times the logarithm of the value's alphabet size. -/
theorem conditionalEntropy_map_le_of_determined [Fintype α] [Finite β] [Fintype γ]
    (p : PMF α) (observe : α → β) (value : α → γ) (bad : β → Prop) [DecidablePred bad]
    (hdetermined : ∀ x y, ¬bad (observe x) → observe x = observe y → value x = value y) :
    conditionalEntropy (p.map (fun x => (observe x, value x))) ≤
      ∑ x, (p x).toReal * (if bad (observe x) then Real.logb 2 (Fintype.card γ) else 0) := by
  let := Fintype.ofFinite β
  set joint := p.map fun x => (observe x, value x)
  rw [← sum_map_mul p observe (fun b => if bad b then Real.logb 2 (Fintype.card γ) else 0),
    show p.map observe = joint.map Prod.fst by simp only [joint, PMF.map_comp, Function.comp_def],
    conditionalEntropy_eq_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with hbad
  · exact mul_le_mul_of_nonneg_left (entropy_le_log_card _) ENNReal.toReal_nonneg
  · refine (eq_or_ne ((joint.map Prod.fst) b) 0).elim (fun hb => by simp [hb]) fun hb => ?_
    rw [(entropy_eq_zero_iff _).2 fun _ hz _ hw => ?_, mul_zero]
    simp only [mem_support_conditionalSnd_iff joint b hb, joint, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hz hw
    rcases And.intro hz hw with ⟨⟨x, -, rfl, rfl⟩, ⟨y, -, hy, rfl⟩⟩
    exact hdetermined x y hbad hy.symm

open Classical in
/-- Entropy can remain only when the observation has more than one possible preimage. -/
theorem conditionalEntropy_map_le_collision [Fintype α] [Finite β] [Fintype γ]
    (p : PMF α) (observe : α → β) (value : α → γ) :
    conditionalEntropy (p.map (fun x => (observe x, value x))) ≤
      ∑ x, (p x).toReal *
        (if ∃ y, y ≠ x ∧ observe y = observe x then Real.logb 2 (Fintype.card γ) else 0) := by
  let bad (b : β) := ¬Set.Subsingleton {x | observe x = b}
  have hbad (x : α) : bad (observe x) ↔ ∃ y, y ≠ x ∧ observe y = observe x := by
    simpa only [bad, Set.not_subsingleton_iff, Set.mem_ofPred_eq, and_comm] using
      Set.nontrivial_iff_exists_ne (s := {y | observe y = observe x}) rfl
  simpa only [hbad] using conditionalEntropy_map_le_of_determined p observe value bad
    fun x y hgood hxy => congrArg value (not_not.1 hgood rfl hxy.symm)

/-- Exposing a function, then another observation, accounts for all the source entropy. -/
theorem entropy_chain_rule_deterministic [Finite α] [Finite β] [Finite γ]
    (p : PMF α) (f : α → β) (g : α → γ) :
    entropy (p.map f) + conditionalEntropy (p.map (fun a => (f a, g a))) +
      conditionalEntropy (p.map (fun a => ((f a, g a), a))) = entropy p := by
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def,
    entropy_map_of_injective p (f := fun a => ((f a, g a), a)) fun _ _ => congrArg Prod.snd]
  ring

/-- Conditional entropy subadditivity along an intermediate revelation `mid`:
`H(tgt | obs) ≤ H(mid | obs) + H(tgt | obs, mid)`. -/
theorem conditionalEntropy_le_add_conditionalEntropy {Ω Obs Mid Tgt : Type*}
    [Finite Obs] [Finite Mid] [Finite Tgt]
    (p : PMF Ω) (obs : Ω → Obs) (mid : Ω → Mid) (tgt : Ω → Tgt) :
    conditionalEntropy (p.map fun ω => (obs ω, tgt ω)) ≤
      conditionalEntropy (p.map fun ω => (obs ω, mid ω)) +
        conditionalEntropy (p.map fun ω => ((obs ω, mid ω), tgt ω)) := by
  have hle := entropy_map_le (p.map fun ω => ((obs ω, mid ω), tgt ω)) fun x => (x.1.1, x.2)
  simp only [conditionalEntropy, _root_.PMF.map_comp, Function.comp_def] at hle ⊢
  linarith

/-- Two deterministic maps with identical fibers induce distributions of equal Shannon entropy. -/
theorem extendedEntropy_map_eq_of_eq_iff {Ω : Type*}
    (ν : PMF Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, f ω₁ = f ω₂ ↔ g ω₁ = g ω₂) :
    extendedEntropy (ν.map f) = extendedEntropy (ν.map g) := by
  let : Nonempty Ω := ⟨ν.support_nonempty.choose⟩
  refine le_antisymm ?_ ?_
  · simpa only [PMF.map_comp, Function.comp_def, fun ω => (h _ _).2 (Function.invFun_eq ⟨ω, rfl⟩)]
      using extendedEntropy_map_le (ν.map g) (f ∘ Function.invFun g)
  · simpa only [PMF.map_comp, Function.comp_def, fun ω => (h _ _).1 (Function.invFun_eq ⟨ω, rfl⟩)]
      using extendedEntropy_map_le (ν.map f) (g ∘ Function.invFun f)

/-- Two deterministic maps with identical fibers induce distributions of equal Shannon entropy. -/
theorem entropy_map_eq_of_eq_iff {Ω : Type*} [Finite α] [Finite β]
    (ν : PMF Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, f ω₁ = f ω₂ ↔ g ω₁ = g ω₂) :
    entropy (ν.map f) = entropy (ν.map g) := by
  simpa only [extendedEntropy_eq_ofReal, ENNReal.ofReal_eq_ofReal_iff
    (entropy_nonneg _) (entropy_nonneg _)] using extendedEntropy_map_eq_of_eq_iff ν f g h

end Cslib.Probability.PMF
