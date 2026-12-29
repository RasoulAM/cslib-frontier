/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.OneWay
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Thresholds
public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.Privacy.DifferentialPrivacy.PrivatePAC

import CslibFrontier.Computability.Communication.OneWay.GreaterThan
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-way communication complexity characterization of pure-DP PAC learning

This module formalizes the characterization of the sample complexity of pure `(ε, 0)`-differentially
private (possibly improper) PAC learning in terms of randomized one-way communication complexity
([Vadhan2016, §8.3, Theorem 8.9, pp. 71–72], attributing the result to Feldman–Xiao 2014), together
with the resulting `Ω(d / ε)` sample-complexity lower bound for pure-DP learning of 1D threshold
functions on `Fin (2 ^ d)` (contrasting with `vcDim (thresholdClass (Fin (2 ^ d))) = 1`).

For a concept class `C : ConceptClass α Bool`, the associated one-way evaluation problem gives
Alice a concept `c : ↥C` and Bob an input `x : α`, and asks Bob to output `c.val x` after receiving
a single message from Alice (`OneWayProtocol`, `OneWayPublicCoin` in
`CslibFrontier.Computability.Communication.OneWay`).

* **Lower bound (pure-DP PAC learner ⇒ short one-way protocol, [Vadhan2016, §8.3, Theorem 8.9]):**
  given any `(ε, 0)`-differentially private (possibly improper) `(α_err, β_conf)`-PAC learner `L`
  for `C` over `realizableDistributions C` using `m` samples, group privacy
  (`hammingDist_le_of_pure`) implies that a reference distribution `q₀ = L S₀` puts mass at least
  `(1 - β_conf) * exp (-m * ε)` on hypotheses with error at most `α_err` under any realizable
  distribution. Drawing `2 ^ k` shared hypotheses independently from `q₀` (`Probability.PMF.iid`)
  and having Alice send the best index yields a `k`-bit one-way protocol with distributional error
  at most `α_err + η` under any joint distribution `ν : PMF (↥C × α)` once
  `log (1 / η) * exp (m * ε) ≤ (1 - β_conf) * 2 ^ k`
  (`oneWayDistributionalComplexity_le_of_isPrivatePACLearner`). On finite domains, Yao's minimax
  principle (`OneWayPublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le`) lifts this to
  worst-case public-coin one-way complexity (`oneWayEcomplexity_le_of_isPrivatePACLearner`) and the
  sample lower bound `m * ε ≥ log 2 * (r - 1) - log (max 1 (log (1 / η) / (1 - β_conf)))` whenever
  `r ≤ R^{→,pub}_{α_err + η}(C)` (`sample_mul_eps_ge_of_isPrivatePACLearner`).
* **Upper bound (short one-way protocol ⇒ pure-DP PAC learner, [Vadhan2016, §8.3, Theorem 8.9]):**
  given a public-coin one-way protocol `μ : OneWayPublicCoin ↥C α Bool` of cost at most `k`, each
  deterministic realization `P` defines a finite hypothesis class `oneWayHypClass P` of size at most
  `2 ^ k`. Drawing `P ∼ μ` independently of the data and running `privateERM` (`PrivatePAC.lean`)
  on `oneWayHypClass P` yields an `(ε, 0)`-differentially private learner `oneWayPrivateLearner`
  (`differentiallyPrivate_oneWayPrivateLearner`) that is `(α_err, β_conf)`-PAC accurate over
  `realizableDistributions C` at sample complexity
  `O((k + log (1 / β_conf)) * (1 / (ε * α_err) + 1 / α_err ^ 2))` (linear in `k` for fixed
  `α_err, β_conf, ε`) once `4 * γ ≤ α_err * β_conf`
  (`isPrivatePACLearner_oneWayPrivateLearner`). Majority amplification
  (`OneWayPublicCoin.ecomplexityFun_le_two_mul_mul`) extends this from any worst-case error
  `γ < 1 / 2` with constant overhead `oneWayAmpFactor γ α_err β_conf`
  (`exists_isPrivatePACLearner_of_oneWayEcomplexity_le`, and the distributional-supremum form
  `exists_isPrivatePACLearner_of_forall_oneWayDistributionalComplexity_le`).
* **1D threshold separation (`Q_thr(Fin (2 ^ d))`):** combining the `Ω(d)` one-way lower bound for
  Greater-Than (`ecomplexityFun_greaterThan_lower_bound`) with
  `sample_mul_eps_ge_of_isPrivatePACLearner` proves that every `(ε, 0)`-DP (even improper)
  `(α_err, β_conf)`-PAC learner for `thresholdClass (Fin (2 ^ d))` requires `m * ε = Ω(d)` samples
  (`thresholdClass_privatePAC_sample_lower_bound`, and `(1 / 18) * d - 2 ≤ m * ε` at
  `α_err = 1 / 6`, `β_conf = 1 / 3` in `thresholdClass_privatePAC_sample_lower_bound_std`), whereas
  `vcDim (thresholdClass (Fin (2 ^ d))) = 1` for all `d ≥ 1`.

### Source-correspondence notes ([Vadhan2016, §8.3, Theorem 8.9])

* **Fixed-parameter vs. asymptotic `Θ`:** Theorem 8.9 is stated asymptotically in `Θ` for constant
  `ε > 0` and `α ∈ (0, 1 / 2)` over `{0, 1} ^ d`. This module proves explicit non-asymptotic upper
  and lower bounds at fixed parameters `(m, k, α_err, β_conf, ε, γ, η)` on arbitrary measurable
  spaces with measurable singletons (resp. finite domains) `α` using `IsPrivatePACLearner` from
  `PrivatePAC.lean`; Direction 1 incurs an explicit error slack `η > 0` (bounding complexity at
  `α_err + η`), and Direction 2 accepts any protocol error `γ < 1 / 2` (amplifying via
  `oneWayAmpFactor`).
* **Hypothesis-error PAC vs. single-point challenge prediction:** As in `PrivatePAC.lean`,
  `IsPrivatePACLearner` bounds expected hypothesis-error failure `error D h > optimalError D C + α`
  over `S ∼ D ^ m` and `h ∼ L S` rather than single-point challenge prediction
  `h(x_{n+1}) = c(x_{n+1})`.
* **Deterministic distributional complexity vs. public-coin distributional complexity:** Vadhan
  writes `CC^{→,pub}_{μ,α}(C)` for shared-randomness distributional protocols; by averaging, its
  minimum equals deterministic distributional complexity `OneWayProtocol.distributionalComplexity`,
  and by Yao's minimax principle on finite domains both supremums equal worst-case public-coin
  complexity `OneWayPublicCoin.ecomplexityFun`.
* **Constant-error amplification and Dwork–Roth normalization:** In the upper bound, a general
  constant-error protocol (`γ < 1 / 2`) is amplified via majority vote (`oneWayAmpFactor`) to error
  `≤ α_err * β_conf / 4` before applying Markov's inequality and `privateERM` (which uses
  Dwork–Roth `2Δ` normalization for exact `(ε, 0)`-DP); computational sampling cost is not modelled.
* **Historical attributions:** Vadhan §8.3 attributes Theorem 8.9 to Feldman–Xiao (2014) and the
  `Ω(d)` Greater-Than lower bound to Miltersen et al. (1998); those original papers were not
  inspected firsthand here, and `OneWay.GreaterThan` proves the `Ω(d)` Greater-Than bound via
  information-theoretic round elimination (`dist_round_elim_alice_prefix`).

## Main definitions

* `Cslib.Privacy.oneWayHypClass`: the finite nonempty hypothesis class `{P.decide m | m}` induced
  by a deterministic one-way protocol `P`.
* `Cslib.Privacy.oneWayPrivateLearner`: the `(ε, 0)`-DP PAC learner drawing `P ∼ μ` and running
  `privateERM` on `oneWayHypClass P`.
* `Cslib.Privacy.oneWayAmpFactor`: the repetition factor amplifying one-way error `γ < 1 / 2` to
  `≤ α_err * β_conf / 4`.

## Main results

* `Cslib.Privacy.oneWayDistributionalComplexity_le_of_isPrivatePACLearner`,
  `Cslib.Privacy.oneWayEcomplexity_le_of_isPrivatePACLearner`,
  `Cslib.Privacy.sample_mul_eps_ge_of_isPrivatePACLearner`: pure-DP PAC learning lower bound via
  one-way communication complexity ([Vadhan2016, §8.3, Theorem 8.9]).
* `Cslib.Privacy.differentiallyPrivate_oneWayPrivateLearner`,
  `Cslib.Privacy.isPrivatePACLearner_oneWayPrivateLearner`,
  `Cslib.Privacy.exists_isPrivatePACLearner_of_oneWayEcomplexity_le`,
  `Cslib.Privacy.exists_isPrivatePACLearner_of_forall_oneWayDistributionalComplexity_le`: pure-DP
  PAC learning upper bound from one-way communication protocols ([Vadhan2016, §8.3, Theorem 8.9]).
* `Cslib.Privacy.thresholdClass_privatePAC_sample_lower_bound`,
  `Cslib.Privacy.thresholdClass_privatePAC_sample_lower_bound_std`: `Ω(d / ε)` improper pure-DP
  PAC sample lower bound for 1D thresholds on `Fin (2 ^ d)` ([Vadhan2016, §8.3, p. 72]).

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §8.3 Theorem 8.9 and discussion
  (printed pp. 71–72 / PDF pp. 72–73 of the August 9, 2016 tutorial manuscript).
-/

open MeasureTheory Set
open Cslib.Communication Cslib.MachineLearning.PACLearning
open Cslib.MachineLearning.OnlineLearning.MistakeBound
open scoped ENNReal

public section

namespace Cslib.Privacy

/-! ### Direction 1: Pure-DP PAC learner implies a short one-way protocol -/

section LowerBound

/-- For a realizable distribution formed by pushing `μ_x : PMF α` along `x ↦ (x, c x)`, the true
error `error D h` equals `μ_x.toOuterMeasure {x | h x ≠ c x}`. -/
private theorem error_labeledPMF_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ_x : PMF α) (c h : α → Bool) :
    error (μ_x.map fun x => (x, c x)).toMeasure h = μ_x.toOuterMeasure {x | h x ≠ c x} := by
  rw [error, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
  rfl

/-- Group-privacy covering lemma ([Vadhan2016, §8.3, Theorem 8.9 proof, p. 72]): if `L` is an
`(ε, 0)`-DP `(α_err, β_conf)`-PAC learner for `C` over `realizableDistributions C` using `m`
samples, then for any fixed reference dataset `S₀`, any concept `c ∈ C`, and any marginal
`μ_x : PMF α`, a draw from `L S₀` has `μ_x`-error at most `α_err` with probability at least
`(1 - β_conf) * exp (-m * ε)`. -/
private theorem exists_good_prob_ge_of_isPrivatePACLearner
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {m : ℕ} {L : LabeledSample α Bool m → PMF (α → Bool)}
    {α_err β_conf ε : ℝ} (hβ0 : 0 ≤ β_conf)
    (hL : IsPrivatePACLearner L C (realizableDistributions C) α_err β_conf ε 0)
    (S₀ : LabeledSample α Bool m) (c : ↥C) (μ_x : PMF α) :
    ENNReal.ofReal ((1 - β_conf) * Real.exp (-((m : ℝ) * ε))) ≤
      (L S₀).toOuterMeasure
        {h : α → Bool | μ_x.toOuterMeasure {x | h x ≠ c.val x} ≤ ENNReal.ofReal α_err} := by
  classical
  set D : Measure (α × Bool) := (μ_x.map fun x => (x, c.val x)).toMeasure
  have hreal : IsRealizableBy D C := ⟨c.val, c.property, by
    rw [error_labeledPMF_eq, show {x : α | c.val x ≠ c.val x} = ∅ from Set.ext fun _ => by simp,
      MeasureTheory.measure_empty]⟩
  obtain ⟨hmeas, hint⟩ := hL.2 D hreal
  obtain ⟨Sstar, hSstar⟩ := MeasureTheory.exists_le_lintegral hmeas
  set Good : Set (α → Bool) :=
    {h : α → Bool | μ_x.toOuterMeasure {x | h x ≠ c.val x} ≤ ENNReal.ofReal α_err}
  have hcompl : Goodᶜ = {h : α → Bool | optimalError D C + ENNReal.ofReal α_err < error D h} :=
    Set.ext fun h => by
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hreal.optimalError_eq_zero,
        zero_add, D, error_labeledPMF_eq]
  have hgood : ENNReal.ofReal (1 - β_conf) ≤
      ENNReal.ofReal (Real.exp ((m : ℝ) * ε)) * (L S₀).toOuterMeasure Good := by
    refine (show ENNReal.ofReal (1 - β_conf) ≤ (L Sstar).toOuterMeasure Good by
      rw [ENNReal.ofReal_sub 1 hβ0, ENNReal.ofReal_one]
      exact tsub_le_iff_right.mpr ((Probability.PMF.toOuterMeasure_add_compl_ennreal (L Sstar)
        Good).symm.trans_le (add_le_add_right (hcompl ▸ (hSstar.trans hint)) _))).trans ?_
    simpa only [add_zero] using hL.1.hammingDist_le_of_pure m
      (by simpa only [Fintype.card_fin] using hammingDist_le_card_fintype (x := Sstar) (y := S₀))
      Good
  rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (mul_le_mul_right hgood _).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul])

/-- Best-index one-way protocol induced by a table `H : BitString k → (α → Bool)` for a joint
distribution `ν : PMF (↥C × α)`: Alice sends the index `m : BitString k` minimizing the conditional
error of `H m` under `conditionalSnd ν c`, and Bob evaluates `H m x`. -/
private noncomputable def tableOneWayProtocol {α : Type*} {C : ConceptClass α Bool} {k : ℕ}
    (ν : PMF (↥C × α)) (H : BitString k → (α → Bool)) : OneWayProtocol ↥C α Bool where
  bits := k
  send c :=
    (Finset.exists_min_image (Finset.univ : Finset (BitString k))
      (fun m => (Probability.PMF.conditionalSnd ν c).toOuterMeasure {x | H m x ≠ c.val x})
      Finset.univ_nonempty).choose
  decide m x := H m x

/-- **Pure-DP PAC learning implies low distributional one-way communication complexity**
([Vadhan2016, §8.3, Theorem 8.9, lower-bound direction, pp. 71–72]): if `L` is an `(ε, 0)`-DP
(possibly improper) `(α_err, β_conf)`-PAC learner for `C` over `realizableDistributions C` using `m`
samples (`0 ≤ α_err`, `0 ≤ β_conf`) on any measurable space `α` with measurable singletons,
then for every `η > 0`, every `k : ℕ` satisfying
`log (1 / η) * exp (m * ε) ≤ (1 - β_conf) * 2 ^ k`, and every joint distribution `ν : PMF (↥C × α)`,
there is a `k`-bit deterministic one-way protocol computing `(c, x) ↦ c.val x` with
`ν`-distributional error at most `α_err + η`. -/
theorem oneWayDistributionalComplexity_le_of_isPrivatePACLearner
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {m : ℕ} {L : LabeledSample α Bool m → PMF (α → Bool)}
    {α_err β_conf ε η : ℝ} (hα : 0 ≤ α_err) (hβ0 : 0 ≤ β_conf) (hη : 0 < η)
    (hL : IsPrivatePACLearner L C (realizableDistributions C) α_err β_conf ε 0)
    {k : ℕ}
    (hk : Real.log (1 / η) * Real.exp ((m : ℝ) * ε) ≤ (1 - β_conf) * (2 : ℝ) ^ k)
    (ν : PMF (↥C × α)) :
    OneWayProtocol.distributionalComplexity (α_err + η)
      (fun (c : ↥C) (x : α) (b : Bool) => c.val x = b) ν ≤ k := by
  by_cases hβ1 : β_conf < 1
  · set S₀ : LabeledSample α Bool m := fun _ => (ν.support_nonempty.choose.2, false)
    set q₀ : PMF (α → Bool) := L S₀
    set qH : PMF (BitString k → (α → Bool)) :=
      (Probability.PMF.iid q₀ (2 ^ k)).map fun v m => v (Cslib.BitString.equivFin k m)
    set p : ℝ := (1 - β_conf) * Real.exp (-((m : ℝ) * ε))
    have hexp_le : Real.exp (-(p * (2 : ℝ) ^ k)) ≤ η := by
      have hmul := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-((m : ℝ) * ε))).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
        show (1 - β_conf) * (2 : ℝ) ^ k * Real.exp (-((m : ℝ) * ε)) = p * (2 : ℝ) ^ k by ring,
        one_div, Real.log_inv] at hmul
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hη)
    have hcond_bound (c : ↥C) :
        ∑' H, qH H * (Probability.PMF.conditionalSnd ν c).toOuterMeasure
            {x | (tableOneWayProtocol ν H).run c x ≠ c.val x} ≤
          ENNReal.ofReal α_err + ENNReal.ofReal η := by
      set μc : PMF α := Probability.PMF.conditionalSnd ν c
      set Good : Set (α → Bool) :=
        {h : α → Bool | μc.toOuterMeasure {x | h x ≠ c.val x} ≤ ENNReal.ofReal α_err}
      set Miss : Set (BitString k → (α → Bool)) := {H | ∀ b : BitString k, H b ∉ Good}
      have hpow_le : qH.toOuterMeasure Miss ≤ ENNReal.ofReal η := by
        have hmiss : q₀.toOuterMeasure Goodᶜ ≤ ENNReal.ofReal (Real.exp (-p)) := by
          have hsub := Probability.PMF.toOuterMeasure_compl_le_one_sub q₀ Good
            (exists_good_prob_ge_of_isPrivatePACLearner hβ0 hL S₀ c μc)
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (mul_pos (by linarith)
            (Real.exp_pos _)).le] at hsub
          exact hsub.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-p)]))
        rw [PMF.toOuterMeasure_map_apply,
          show (fun (v : Fin (2 ^ k) → α → Bool) (b : BitString k) =>
              v (Cslib.BitString.equivFin k b)) ⁻¹' Miss = {v | ∀ i, v i ∈ Goodᶜ} from
            Set.ext fun v => ⟨fun h i => by simpa using h ((Cslib.BitString.equivFin k).symm i),
              fun h b => h (Cslib.BitString.equivFin k b)⟩,
          Probability.PMF.toOuterMeasure_iid_forall q₀ Goodᶜ (2 ^ k)]
        refine (pow_le_pow_left hmiss _).trans ?_
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
          show ((2 ^ k : ℕ) : ℝ) * -p = -(p * (2 : ℝ) ^ k) by
            push_cast
            ring]
        exact ENNReal.ofReal_le_ofReal hexp_le
      refine (tsum_le_tsum
        (g := fun H => qH H * (ENNReal.ofReal α_err + Miss.indicator (fun _ => (1 : ℝ≥0∞)) H))
        fun H => mul_le_mul_right (by
        by_cases hH : H ∈ Miss
        · rw [Set.indicator_of_mem hH]
          exact (Probability.PMF.toOuterMeasure_le_one _ _).trans le_add_self
        · obtain ⟨b, hb⟩ : ∃ b, H b ∈ Good := by simpa [Miss] using hH
          exact ((Finset.exists_min_image (Finset.univ : Finset (BitString k))
            (fun m => μc.toOuterMeasure {x | H m x ≠ c.val x})
            Finset.univ_nonempty).choose_spec.2 b (Finset.mem_univ b) |>.trans hb).trans
            le_self_add) _).trans ?_
      rw [Probability.PMF.tsum_mul_add_of_support qH (fun _ _ => rfl),
        show (∑' H, qH H * Miss.indicator (fun _ => (1 : ℝ≥0∞)) H) = qH.toOuterMeasure Miss from
          (Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator qH Miss).symm]
      exact add_le_add_right hpow_le _
    obtain ⟨Hstar, _, hHstar⟩ := Probability.PMF.exists_mem_support_tsum_mul_le qH (ν.map Prod.fst)
      (fun H c => (Probability.PMF.conditionalSnd ν c).toOuterMeasure
        {x | (tableOneWayProtocol ν H).run c x ≠ c.val x})
      (fun c _ => hcond_bound c)
    refine OneWayProtocol.distributionalComplexity_le_bits (P := tableOneWayProtocol ν Hstar) ?_
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
    nth_rw 1 [← Probability.PMF.bind_conditionalSnd ν]
    rw [PMF.toOuterMeasure_bind_apply, ENNReal.ofReal_add hα hη.le]
    exact (tsum_congr fun c => by
      rw [PMF.toOuterMeasure_map_apply]
      congr 2
      exact Set.ext fun _ => ne_comm).trans_le hHstar
  · have hη1 : 1 ≤ η := (div_le_one hη).mp <| (Real.log_nonpos_iff (by positivity)).mp <|
      nonpos_of_mul_nonpos_left
        (hk.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) (Real.exp_pos _)
    refine (OneWayProtocol.distributionalComplexity_le_bits
      (P := ⟨0, fun _ => Fin.elim0, fun _ _ => false⟩) ?_).trans (Nat.cast_le.mpr (Nat.zero_le k))
    exact (ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((Probability.PMF.toOuterMeasure_le_one _ _).trans_eq ENNReal.ofReal_one.symm)).trans
      (by linarith)

/-- **Pure-DP PAC learning upper-bounds worst-case public-coin one-way communication complexity**
([Vadhan2016, §8.3, Theorem 8.9, lower-bound direction via Yao's minimax principle, pp. 71–72]): on
any finite domain `α`, any `(ε, 0)`-DP (possibly improper) `(α_err, β_conf)`-PAC learner
for `C` over `realizableDistributions C` using `m` samples implies
`R^{→,pub}_{α_err + η}(C) ≤ ⌈(m * ε + log (max 1 (log (1 / η) / (1 - β_conf)))) / log 2⌉₊`. -/
theorem oneWayEcomplexity_le_of_isPrivatePACLearner
    {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {m : ℕ} {L : LabeledSample α Bool m → PMF (α → Bool)}
    {α_err β_conf ε η : ℝ} (hα : 0 ≤ α_err) (hβ0 : 0 ≤ β_conf) (hβ1 : β_conf < 1) (hη : 0 < η)
    (hL : IsPrivatePACLearner L C (realizableDistributions C) α_err β_conf ε 0) :
    OneWayPublicCoin.ecomplexityFun (α_err + η) (fun (c : ↥C) (x : α) => c.val x) ≤
      Nat.ceil (((m : ℝ) * ε +
        Real.log (max 1 (Real.log (1 / η) / (1 - β_conf)))) / Real.log 2) := by
  set k : ℕ := Nat.ceil (((m : ℝ) * ε +
    Real.log (max 1 (Real.log (1 / η) / (1 - β_conf)))) / Real.log 2)
  have hmax_pos : 0 < max (1 : ℝ) (Real.log (1 / η) / (1 - β_conf)) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hk_real :
      ((m : ℝ) * ε + Real.log (max 1 (Real.log (1 / η) / (1 - β_conf)))) / Real.log 2 ≤ k :=
    Nat.le_ceil _
  have hlog_le :
      (m : ℝ) * ε + Real.log (max 1 (Real.log (1 / η) / (1 - β_conf))) ≤ (k : ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos one_lt_two)).mp hk_real
  have hexp_bound :
      Real.exp ((m : ℝ) * ε) * max 1 (Real.log (1 / η) / (1 - β_conf)) ≤ (2 : ℝ) ^ k := by
    calc Real.exp ((m : ℝ) * ε) * max 1 (Real.log (1 / η) / (1 - β_conf))
        = Real.exp ((m : ℝ) * ε + Real.log (max 1 (Real.log (1 / η) / (1 - β_conf)))) := by
          rw [Real.exp_add, Real.exp_log hmax_pos]
      _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
      _ = (2 : ℝ) ^ k := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hk : Real.log (1 / η) * Real.exp ((m : ℝ) * ε) ≤ (1 - β_conf) * (2 : ℝ) ^ k := by
    have h1 : Real.exp ((m : ℝ) * ε) * Real.log (1 / η) / (1 - β_conf) ≤ (2 : ℝ) ^ k := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le).trans hexp_bound
    have h2 : Real.exp ((m : ℝ) * ε) * Real.log (1 / η) ≤ (2 : ℝ) ^ k * (1 - β_conf) :=
      (div_le_iff₀ (show (0 : ℝ) < 1 - β_conf by linarith)).mp h1
    linarith
  exact OneWayPublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le fun ν _ =>
    oneWayDistributionalComplexity_le_of_isPrivatePACLearner hα hβ0 hη hL hk ν

/-- **Pure-DP PAC sample-complexity lower bound from one-way communication complexity**
([Vadhan2016, §8.3, Theorem 8.9, pp. 71–72]): on any finite nonempty domain `α`, if
`R^{→,pub}_{α_err + η}(C) ≥ r`, then every `(ε, 0)`-DP (possibly improper) `(α_err, β_conf)`-PAC
learner for `C` over `realizableDistributions C` satisfies
`log 2 * (r - 1) - log (max 1 (log (1 / η) / (1 - β_conf))) ≤ m * ε`. -/
theorem sample_mul_eps_ge_of_isPrivatePACLearner
    {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {m : ℕ} {L : LabeledSample α Bool m → PMF (α → Bool)}
    {α_err β_conf ε η r : ℝ} (hα : 0 ≤ α_err) (hβ0 : 0 ≤ β_conf) (hβ1 : β_conf < 1) (hη : 0 < η)
    (hL : IsPrivatePACLearner L C (realizableDistributions C) α_err β_conf ε 0)
    (hr : ENNReal.ofReal r ≤
      (OneWayPublicCoin.ecomplexityFun (α_err + η) (fun (c : ↥C) (x : α) => c.val x) : ℝ≥0∞)) :
    Real.log 2 * (r - 1) - Real.log (max 1 (Real.log (1 / η) / (1 - β_conf))) ≤ (m : ℝ) * ε := by
  have hε : 0 ≤ ε := nonneg_of_apply_le_exp_mul (DifferentiallyPrivate.iff_apply_le.mp hL.1
    (HammingAdjacent.refl (fun _ : Fin m => (Classical.arbitrary α, false))))
  set x : ℝ := ((m : ℝ) * ε +
    Real.log (max 1 (Real.log (1 / η) / (1 - β_conf)))) / Real.log 2
  have hx_nonneg : 0 ≤ x :=
    div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg m) hε)
      (Real.log_nonneg (le_max_left _ _))) (Real.log_pos one_lt_two).le
  have hle : ENNReal.ofReal r ≤ ENNReal.ofReal (Nat.ceil x : ℝ) := by
    refine hr.trans ?_
    have hcc := ENat.toENNReal_mono (oneWayEcomplexity_le_of_isPrivatePACLearner hα hβ0 hβ1 hη hL)
    simpa only [ENat.toENNReal_coe, ENNReal.ofReal_natCast] using hcc
  have hr_le : r ≤ (Nat.ceil x : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hle
  have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
  have hr_sub : r - 1 ≤ x := by linarith
  have hmul : Real.log 2 * (r - 1) ≤ Real.log 2 * x :=
    mul_le_mul_of_nonneg_left hr_sub (Real.log_pos one_lt_two).le
  have hx_eq : Real.log 2 * x =
      (m : ℝ) * ε + Real.log (max 1 (Real.log (1 / η) / (1 - β_conf))) :=
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne'
  linarith

end LowerBound

/-! ### Direction 2: Short one-way protocol implies a pure-DP PAC learner -/

section UpperBound

/-- The finite hypothesis class `{P.decide m | m : BitString P.bits}` induced by a deterministic
one-way protocol `P` ([Vadhan2016, §8.3, Theorem 8.9 proof, p. 72]). -/
noncomputable def oneWayHypClass {X α : Type*} (P : OneWayProtocol X α Bool) : Finset (α → Bool) :=
  open Classical in
  Finset.univ.image P.decide

theorem mem_oneWayHypClass_iff {X α : Type*} (P : OneWayProtocol X α Bool) (h : α → Bool) :
    h ∈ oneWayHypClass P ↔ ∃ m : BitString P.bits, P.decide m = h := by
  classical
  simp [oneWayHypClass]

theorem oneWayHypClass_nonempty {X α : Type*} (P : OneWayProtocol X α Bool) :
    (oneWayHypClass P).Nonempty := by
  classical
  exact Finset.Nonempty.image Finset.univ_nonempty P.decide

theorem mem_oneWayHypClass_of_send {X α : Type*} (P : OneWayProtocol X α Bool) (x : X) :
    P.run x ∈ oneWayHypClass P := by
  classical
  exact Finset.mem_image.mpr ⟨P.send x, Finset.mem_univ _, rfl⟩

theorem card_oneWayHypClass_le {X α : Type*} (P : OneWayProtocol X α Bool) :
    (oneWayHypClass P).card ≤ 2 ^ P.bits := by
  classical
  calc (oneWayHypClass P).card
      ≤ (Finset.univ : Finset (Cslib.BitString P.bits)).card := Finset.card_image_le
    _ = 2 ^ P.bits := by simp [Cslib.BitString]

/-- **One-way-protocol private PAC learner** ([Vadhan2016, §8.3, Theorem 8.9 proof, p. 72]):
samples a deterministic one-way protocol `P ∼ μ` independently of the dataset and runs `privateERM`
over the induced finite hypothesis class `oneWayHypClass P`. -/
noncomputable def oneWayPrivateLearner {X α : Type*} (μ : OneWayPublicCoin X α Bool)
    (m : ℕ) (ε : ℝ) (S : LabeledSample α Bool m) : PMF (α → Bool) :=
  μ.bind fun P => privateERM (oneWayHypClass P) (oneWayHypClass_nonempty P) m ε S

/-- Specification equation for `oneWayPrivateLearner`. -/
theorem oneWayPrivateLearner_eq_bind {X α : Type*} (μ : OneWayPublicCoin X α Bool)
    (m : ℕ) (ε : ℝ) (S : LabeledSample α Bool m) :
    oneWayPrivateLearner μ m ε S =
      μ.bind fun P => privateERM (oneWayHypClass P) (oneWayHypClass_nonempty P) m ε S := by
  rfl

/-- **Pure differential privacy of `oneWayPrivateLearner`**: a data-independent mixture of
`(ε, 0)`-DP `privateERM` learners is `(ε, 0)`-differentially private under `HammingAdjacent`. -/
theorem differentiallyPrivate_oneWayPrivateLearner {X α : Type*} (μ : OneWayPublicCoin X α Bool)
    (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate HammingAdjacent (oneWayPrivateLearner μ m ε) ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun S₁ S₂ hS h => ?_
  rw [oneWayPrivateLearner_eq_bind, oneWayPrivateLearner_eq_bind, PMF.bind_apply, PMF.bind_apply,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun P => ?_
  have hdp := DifferentiallyPrivate.iff_apply_le.mp
    (differentiallyPrivate_privateERM (oneWayHypClass P) (oneWayHypClass_nonempty P) m hε) hS h
  calc μ P * privateERM (oneWayHypClass P) (oneWayHypClass_nonempty P) m ε S₁ h
      ≤ μ P * (ENNReal.ofReal (Real.exp ε) *
          privateERM (oneWayHypClass P) (oneWayHypClass_nonempty P) m ε S₂ h) :=
        mul_le_mul_right hdp _
    _ = ENNReal.ofReal (Real.exp ε) *
          (μ P * privateERM (oneWayHypClass P) (oneWayHypClass_nonempty P) m ε S₂ h) := by
        ring

/-- Restricting a `PMF`-weighted `tsum` to `μ.support` leaves the sum unchanged. -/
private theorem tsum_mul_eq_tsum_support {Ω : Type*} (μ : PMF Ω) (f : Ω → ℝ≥0∞) :
    ∑' ω, μ ω * f ω = ∑' ω : ↥μ.support, μ ω.val * f ω.val := by
  symm
  refine tsum_subtype_eq_of_support_subset (f := fun ω => μ ω * f ω) fun ω hω => ?_
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hω
  exact (μ.mem_support_iff ω).mpr hω.1

/-- For a realizable distribution `D` with zero-error concept `c` and a public-coin protocol `μ`
solving evaluation with worst-case error at most `γ`, the expected error of `P.run c` under `P ∼ μ`
is at most `ENNReal.ofReal γ`. -/
private theorem tsum_error_oneWay_le
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {C : ConceptClass α Bool} {μ : OneWayPublicCoin ↥C α Bool} {γ : ℝ}
    (hsol : μ.Solves γ (fun (c : ↥C) (x : α) (b : Bool) => c.val x = b) Set.univ)
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] (c : ↥C) (hc : error D c.val = 0) :
    ∑' P, μ P * error D (P.run c) ≤ ENNReal.ofReal γ := by
  have : Countable ↥μ.support := μ.support_countable
  rw [tsum_mul_eq_tsum_support]
  simp_rw [error, ← lintegral_indicator_one (Set.to_countable _).measurableSet,
    ← lintegral_const_mul _ (measurable_of_countable _)]
  rw [← lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
  refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [ae_iff.mpr (show D {p | ¬c.val p.1 = p.2} = 0 from hc)] with p hp
  rw [show (∑' P : ↥μ.support, μ P.val * {q : α × Bool | P.val.run c q.1 ≠ q.2}.indicator 1 p) =
      μ.toOuterMeasure {P | ¬c.val p.1 = P.run c p.1} from by
    rw [← tsum_mul_eq_tsum_support μ (fun P => {q : α × Bool | P.run c q.1 ≠ q.2}.indicator 1 p),
      Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    exact tsum_congr fun P => by simp [Set.indicator, hp, eq_comm]]
  exact (ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hsol (c, p.1) trivial))

/-- Conditional PAC failure bound on a good deterministic one-way protocol `P` whose hypothesis
class has `optimalError D (oneWayHypClass P) ≤ α_err / 2` and size at most `2 ^ k`. -/
private theorem lintegral_privateERM_oneWay_good_le
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {C : ConceptClass α Bool} (D : Measure (α × Bool)) [IsProbabilityMeasure D]
    {P : OneWayProtocol ↥C α Bool} {k m : ℕ} {α_err β_conf ε : ℝ}
    (hbits : P.bits ≤ k) (hα : 0 < α_err) (hβ : 0 < β_conf) (hε : 0 ≤ ε)
    (hoptC : optimalError D C = 0)
    (hoptP : optimalError D (oneWayHypClass P : Set (α → Bool)) ≤ ENNReal.ofReal (α_err / 2))
    (hm_uc : 32 * ((k : ℝ) * Real.log 2 + Real.log (8 / β_conf)) ≤ α_err ^ 2 * (m : ℝ))
    (hm_dp : 8 * ((k : ℝ) * Real.log 2 + Real.log (4 / β_conf)) ≤ ε * α_err * (m : ℝ)) :
    ∫⁻ S, (privateERM (oneWayHypClass P) (oneWayHypClass_nonempty P) m ε S).toOuterMeasure
        {h | optimalError D C + ENNReal.ofReal α_err < error D h}
      ∂(Measure.pi fun _ : Fin m => D) ≤ ENNReal.ofReal (β_conf / 2) := by
  have hcard_pos : (0 : ℝ) < (oneWayHypClass P).card :=
    Nat.cast_pos.mpr (oneWayHypClass_nonempty P).card_pos
  have hlogH : Real.log ((oneWayHypClass P).card : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    (Real.log_le_log hcard_pos (show ((oneWayHypClass P).card : ℝ) ≤ (2 : ℝ) ^ k by
      exact_mod_cast (card_oneWayHypClass_le P).trans
        (Nat.pow_le_pow_right two_pos hbits))).trans_eq (Real.log_pow 2 k)
  have hpac := isPrivatePACLearner_privateERM_of_finite (m := m) (α_err := α_err / 2)
    (oneWayHypClass_nonempty P) (fun _ _ => (Set.to_countable _).measurableSet) (half_pos hβ) hε
    (by
      rw [show 4 * ((oneWayHypClass P).card : ℝ) / (β_conf / 2) =
          ((oneWayHypClass P).card : ℝ) * (8 / β_conf) by
        field_simp [hβ.ne']
        ring, Real.log_mul hcard_pos.ne' (div_pos (by norm_num) hβ).ne']
      linarith)
    (by
      rw [show (2 : ℝ) / (β_conf / 2) = 4 / β_conf by
        field_simp [hβ.ne']
        ring]
      linarith)
  refine (lintegral_mono fun _ => MeasureTheory.measure_mono fun h hh => ?_).trans
    (hpac.2 D trivial).2
  simp only [hoptC, zero_add, Set.mem_ofPred_eq] at hh ⊢
  exact (add_le_add_left hoptP _).trans_lt
    (by rwa [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

/-- **Short small-error one-way protocol implies pure-DP PAC learnability**
([Vadhan2016, §8.3, Theorem 8.9, upper-bound direction, p. 72]): if `μ : OneWayPublicCoin ↥C α Bool`
solves evaluation for `C` with worst-case error `γ` (`4 * γ ≤ α_err * β_conf`) and bit cost at most
`k`, then `oneWayPrivateLearner μ m ε` is an `(α_err, β_conf)`-accurate, `(ε, 0)`-differentially
private PAC learner over `realizableDistributions C` whenever
`32 * (k * log 2 + log (8 / β_conf)) ≤ α_err ^ 2 * m` and
`8 * (k * log 2 + log (4 / β_conf)) ≤ ε * α_err * m`. -/
theorem isPrivatePACLearner_oneWayPrivateLearner
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {C : ConceptClass α Bool} {μ : OneWayPublicCoin ↥C α Bool} {k : ℕ} {γ : ℝ}
    (hcost : μ.cost ≤ k)
    (hsol : μ.Solves γ (fun (c : ↥C) (x : α) (b : Bool) => c.val x = b) Set.univ)
    {m : ℕ} {α_err β_conf ε : ℝ} (hβ : 0 < β_conf) (hε : 0 ≤ ε)
    (hγ : 4 * γ ≤ α_err * β_conf)
    (hm_uc : 32 * ((k : ℝ) * Real.log 2 + Real.log (8 / β_conf)) ≤ α_err ^ 2 * (m : ℝ))
    (hm_dp : 8 * ((k : ℝ) * Real.log 2 + Real.log (4 / β_conf)) ≤ ε * α_err * (m : ℝ)) :
    IsPrivatePACLearner (oneWayPrivateLearner μ m ε) C (realizableDistributions C)
      α_err β_conf ε 0 := by
  refine ⟨differentiallyPrivate_oneWayPrivateLearner μ m hε, fun D _ hD =>
    ⟨(measurable_of_countable _).aemeasurable, ?_⟩⟩
  set BadH : Set (α → Bool) := {h | optimalError D C + ENNReal.ofReal α_err < error D h}
  by_cases htriv : 1 ≤ β_conf ∨ 1 ≤ α_err
  · rcases htriv with hβ1 | hα1
    · exact ((lintegral_mono fun _ => Probability.PMF.toOuterMeasure_le_one _ _).trans_eq
        (by simp)).trans (ENNReal.one_le_ofReal.mpr hβ1)
    · have hempty : BadH = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun h hh =>
        not_le.mpr hh
          ((prob_le_one (μ := D)).trans ((ENNReal.one_le_ofReal.mpr hα1).trans le_add_self))
      simp [hempty]
  push Not at htriv
  have hα : 0 < α_err := by
    by_contra hα0
    have hlog4 : 0 < Real.log (4 / β_conf) := Real.log_pos ((one_lt_div hβ).mpr (by linarith))
    have hle := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hε (not_lt.mp hα0)) (Nat.cast_nonneg m)
    nlinarith [Real.log_pos one_lt_two]
  obtain ⟨c, hcC, hcerr⟩ := hD
  have hoptC : optimalError D C = 0 := IsRealizableBy.optimalError_eq_zero ⟨c, hcC, hcerr⟩
  have : Countable ↥μ.support := μ.support_countable
  simp_rw [oneWayPrivateLearner_eq_bind, PMF.toOuterMeasure_bind_apply, tsum_mul_eq_tsum_support]
  rw [lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
  simp_rw [lintegral_const_mul _ (measurable_of_countable _)]
  set BadP : Set (OneWayProtocol ↥C α Bool) :=
    {P | ENNReal.ofReal (α_err / 2) ≤ error D (P.run ⟨c, hcC⟩)}
  have hmarkov : μ.toOuterMeasure BadP ≤ ENNReal.ofReal (β_conf / 2) :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (half_pos hα)).ne'
      ENNReal.ofReal_ne_top).mp
      (((Probability.PMF.mul_toOuterMeasure_le_tsum μ
        (fun P => error D (P.run ⟨c, hcC⟩)) (ENNReal.ofReal (α_err / 2))).trans
        (tsum_error_oneWay_le hsol D ⟨c, hcC⟩ hcerr)).trans (by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)))
  refine (tsum_le_tsum (g := fun P : ↥μ.support =>
      μ P.val * (ENNReal.ofReal (β_conf / 2) + BadP.indicator (fun _ => (1 : ℝ≥0∞)) P.val))
    fun P => mul_le_mul_right (by
    by_cases hP : P.val ∈ BadP
    · rw [Set.indicator_of_mem hP]
      exact ((lintegral_mono fun _ => Probability.PMF.toOuterMeasure_le_one _ _).trans_eq
        (by simp)).trans le_add_self
    · exact (lintegral_privateERM_oneWay_good_le D (ENat.natCast_le_natCast.mp
        ((OneWayPublicCoin.le_cost_of_mem_support P.property).trans hcost)) hα hβ hε hoptC
        ((iInf₂_le (P.val.run ⟨c, hcC⟩) (mem_oneWayHypClass_of_send P.val ⟨c, hcC⟩)).trans
          (lt_of_not_ge hP).le) hm_uc hm_dp).trans le_self_add) _).trans ?_
  rw [← tsum_mul_eq_tsum_support μ
      (fun P => ENNReal.ofReal (β_conf / 2) + BadP.indicator (fun _ => (1 : ℝ≥0∞)) P),
    Probability.PMF.tsum_mul_add_of_support μ (fun _ _ => rfl),
    show (∑' P, μ P * BadP.indicator (fun _ => (1 : ℝ≥0∞)) P) = μ.toOuterMeasure BadP from
      (Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator μ BadP).symm]
  exact (add_le_add_right hmarkov _).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

/-- Constant amplification factor turning a one-way protocol of worst-case error `γ < 1 / 2` into
one of error at most `α_err * β_conf / 4` via majority repetition (`1` when already
`4 * γ ≤ α_err * β_conf`). -/
@[expose] noncomputable def oneWayAmpFactor (γ α_err β_conf : ℝ) : ℕ :=
  if 4 * γ ≤ α_err * β_conf then 1
  else 2 * Nat.ceil (Real.log (4 / (α_err * β_conf)) / (-Real.log (4 * γ * (1 - γ))))

theorem oneWayAmpFactor_of_le {γ α_err β_conf : ℝ} (h : 4 * γ ≤ α_err * β_conf) :
    oneWayAmpFactor γ α_err β_conf = 1 := by
  simp [oneWayAmpFactor, h]

theorem oneWayAmpFactor_of_not_le {γ α_err β_conf : ℝ} (h : ¬4 * γ ≤ α_err * β_conf) :
    oneWayAmpFactor γ α_err β_conf =
      2 * Nat.ceil (Real.log (4 / (α_err * β_conf)) / (-Real.log (4 * γ * (1 - γ)))) := by
  simp [oneWayAmpFactor, h]

/-- **Short constant-error one-way protocol implies pure-DP PAC learnability**
([Vadhan2016, §8.3, Theorem 8.9, upper-bound direction for arbitrary `γ < 1 / 2`, pp. 71–72]):
if `OneWayPublicCoin.ecomplexityFun γ (fun c x => c.val x) ≤ k` for some `γ < 1 / 2`, then there
exists an `(α_err, β_conf)`-accurate, `(ε, 0)`-differentially private PAC learner for `C` over
`realizableDistributions C` at any sample size `m` meeting the linear-in-`k` uniform-convergence
and exponential-mechanism thresholds with amplification factor `oneWayAmpFactor γ α_err β_conf`. -/
theorem exists_isPrivatePACLearner_of_oneWayEcomplexity_le
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {C : ConceptClass α Bool} {γ : ℝ} (hγ : γ < 1 / 2) {k : ℕ}
    (hcc : OneWayPublicCoin.ecomplexityFun γ (fun (c : ↥C) (x : α) => c.val x) ≤ k)
    {m : ℕ} {α_err β_conf ε : ℝ} (hβ : 0 < β_conf) (hε : 0 ≤ ε)
    (hm_uc : 32 * (((oneWayAmpFactor γ α_err β_conf * k : ℕ) : ℝ) * Real.log 2 +
        Real.log (8 / β_conf)) ≤ α_err ^ 2 * (m : ℝ))
    (hm_dp : 8 * (((oneWayAmpFactor γ α_err β_conf * k : ℕ) : ℝ) * Real.log 2 +
        Real.log (4 / β_conf)) ≤ ε * α_err * (m : ℝ)) :
    ∃ L : LabeledSample α Bool m → PMF (α → Bool),
      IsPrivatePACLearner L C (realizableDistributions C) α_err β_conf ε 0 := by
  by_cases hsmall : 4 * γ ≤ α_err * β_conf
  · rw [oneWayAmpFactor_of_le hsmall, one_mul] at hm_uc hm_dp
    obtain ⟨μ, hsol, hcost⟩ := OneWayPublicCoin.ecomplexityFun_le_iff.mp hcc
    exact ⟨oneWayPrivateLearner μ m ε,
      isPrivatePACLearner_oneWayPrivateLearner hcost hsol hβ hε hsmall hm_uc hm_dp⟩
  · by_cases hβ1 : 1 ≤ β_conf
    · refine ⟨fun _ => PMF.pure (fun _ => false),
        DifferentiallyPrivate.of_apply_le fun _ _ _ h => le_mul_of_one_le_left zero_le
          (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)),
        fun D _ _ => ⟨(measurable_of_countable _).aemeasurable,
          ((lintegral_mono fun _ => Probability.PMF.toOuterMeasure_le_one _ _).trans_eq
            (by simp)).trans (ENNReal.one_le_ofReal.mpr hβ1)⟩⟩
    · have hα : 0 < α_err := by
        by_contra hα0
        have hlog4 : 0 < Real.log (4 / β_conf) := Real.log_pos ((one_lt_div hβ).mpr (by linarith))
        have hle := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hε (not_lt.mp hα0)) (Nat.cast_nonneg m)
        nlinarith [Real.log_pos one_lt_two]
      have hA := oneWayAmpFactor_of_not_le hsmall
      set r : ℕ := Nat.ceil (Real.log (4 / (α_err * β_conf)) / (-Real.log (4 * γ * (1 - γ))))
      have hγ_pos : 0 < γ := by
        have : α_err * β_conf < 4 * γ := lt_of_not_ge hsmall
        have : 0 < α_err * β_conf := mul_pos hα hβ
        linarith
      have hbase_pos : 0 < 4 * γ * (1 - γ) := by nlinarith
      have hbase_lt1 : 4 * γ * (1 - γ) < 1 := by
        nlinarith [sq_pos_of_pos (show 0 < 1 - 2 * γ by linarith)]
      have hneglog_pos : 0 < -Real.log (4 * γ * (1 - γ)) := by
        linarith [Real.log_neg hbase_pos hbase_lt1]
      have hamp_err : 4 * (4 * γ * (1 - γ)) ^ r ≤ α_err * β_conf := by
        have h1 : Real.log (4 / (α_err * β_conf)) ≤ (r : ℝ) * (-Real.log (4 * γ * (1 - γ))) :=
          (div_le_iff₀ hneglog_pos).mp (Nat.le_ceil _)
        have h2 : (r : ℝ) * Real.log (4 * γ * (1 - γ)) ≤ Real.log (α_err * β_conf / 4) := by
          rw [show α_err * β_conf / 4 = (4 / (α_err * β_conf))⁻¹ by field_simp, Real.log_inv]
          linarith
        have h3 : (4 * γ * (1 - γ)) ^ r ≤ α_err * β_conf / 4 := by
          rw [← Real.exp_log (pow_pos hbase_pos r), Real.log_pow]
          exact (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (by positivity))
        linarith
      have hcc_amp :
          OneWayPublicCoin.ecomplexityFun ((4 * γ * (1 - γ)) ^ r)
            (fun (c : ↥C) (x : α) => c.val x) ≤ (2 * r * k : ℕ) := by
        refine ((OneWayPublicCoin.ecomplexityFun_le_two_mul_mul hγ.le r).trans
          (mul_le_mul_right hcc _)).trans_eq ?_
        push_cast
        rfl
      obtain ⟨μ, hsol, hcost⟩ := OneWayPublicCoin.ecomplexityFun_le_iff.mp hcc_amp
      rw [hA] at hm_uc hm_dp
      exact ⟨oneWayPrivateLearner μ m ε,
        isPrivatePACLearner_oneWayPrivateLearner hcost hsol hβ hε hamp_err hm_uc hm_dp⟩

/-- **Distributional-supremum form of the pure-DP PAC upper bound** ([Vadhan2016, §8.3,
Theorem 8.9, pp. 71–72]): on a finite domain `α`, if every joint distribution `ν : PMF (↥C × α)`
has distributional one-way communication complexity at most `k` at error `γ < 1 / 2`, then Yao's
minimax principle and `exists_isPrivatePACLearner_of_oneWayEcomplexity_le` yield an `(ε, 0)`-DP
`(α_err, β_conf)`-PAC learner over `realizableDistributions C` at sample complexity linear in `k`.
-/
theorem exists_isPrivatePACLearner_of_forall_oneWayDistributionalComplexity_le
    {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {γ : ℝ} (hγ : γ < 1 / 2) {k : ℕ}
    (hdist : ∀ ν : PMF (↥C × α),
      OneWayProtocol.distributionalComplexity γ (fun (c : ↥C) (x : α) (b : Bool) => c.val x = b) ν ≤
        k)
    {m : ℕ} {α_err β_conf ε : ℝ} (hβ : 0 < β_conf) (hε : 0 ≤ ε)
    (hm_uc : 32 * (((oneWayAmpFactor γ α_err β_conf * k : ℕ) : ℝ) * Real.log 2 +
        Real.log (8 / β_conf)) ≤ α_err ^ 2 * (m : ℝ))
    (hm_dp : 8 * (((oneWayAmpFactor γ α_err β_conf * k : ℕ) : ℝ) * Real.log 2 +
        Real.log (4 / β_conf)) ≤ ε * α_err * (m : ℝ)) :
    ∃ L : LabeledSample α Bool m → PMF (α → Bool),
      IsPrivatePACLearner L C (realizableDistributions C) α_err β_conf ε 0 :=
  exists_isPrivatePACLearner_of_oneWayEcomplexity_le hγ
    (OneWayPublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le fun ν _ => hdist ν)
    hβ hε hm_uc hm_dp

end UpperBound

/-! ### Landmark corollary: `Ω(d / ε)` pure-DP PAC lower bound for 1D thresholds -/

section ThresholdLowerBound

/-- **Improper pure-DP PAC sample-complexity lower bound for 1D thresholds** ([Vadhan2016, §8.3,
p. 72]): for every `d : ℕ`, `0 ≤ α_err < 1 / 2`, and `0 ≤ β_conf < 1`, every `(ε, 0)`-DP (even
improper) `(α_err, β_conf)`-PAC learner for `thresholdClass (Fin (2 ^ d))` over
`realizableDistributions (thresholdClass (Fin (2 ^ d)))` with `m` samples satisfies
`(1 - 2 * α_err) ^ 2 / 8 * d - log 2 - log (max 1 (log (4 / (1 - 2 * α_err)) / (1 - β_conf))) ≤`
`m * ε`. In contrast, `vcDim (thresholdClass (Fin (2 ^ d))) = 1` for every `d ≥ 1`. -/
theorem thresholdClass_privatePAC_sample_lower_bound {d m : ℕ}
    {L : LabeledSample (Fin (2 ^ d)) Bool m → PMF (Fin (2 ^ d) → Bool)}
    {α_err β_conf ε : ℝ} (hα0 : 0 ≤ α_err) (hα1 : α_err < 1 / 2)
    (hβ0 : 0 ≤ β_conf) (hβ1 : β_conf < 1)
    (hL : IsPrivatePACLearner L (thresholdClass (Fin (2 ^ d)))
      (realizableDistributions (thresholdClass (Fin (2 ^ d)))) α_err β_conf ε 0) :
    (1 - 2 * α_err) ^ 2 / 8 * (d : ℝ) - Real.log 2 -
        Real.log (max 1 (Real.log (4 / (1 - 2 * α_err)) / (1 - β_conf))) ≤ (m : ℝ) * ε := by
  set η : ℝ := (1 / 2 - α_err) / 2 with hη_def
  have hη : 0 < η := by
    rw [hη_def]
    linarith
  have hγ_le : α_err + η ≤ 1 / 2 := by
    rw [hη_def]
    linarith
  have hgt_eq :
      greaterThan (X := Fin (2 ^ d)) =
        fun θ x => (⟨thresholdConcept θ, thresholdConcept_mem_thresholdClass θ⟩ :
          ↥(thresholdClass (Fin (2 ^ d)))).val (id x) := by
    funext θ x
    exact (thresholdConcept_apply θ x).symm
  have hgt_le :
      OneWayPublicCoin.ecomplexityFun (α_err + η) (greaterThan (X := Fin (2 ^ d))) ≤
        OneWayPublicCoin.ecomplexityFun (α_err + η)
          (fun (c : ↥(thresholdClass (Fin (2 ^ d)))) (x : Fin (2 ^ d)) => c.val x) := by
    rw [hgt_eq]
    exact OneWayPublicCoin.ecomplexityFun_comap_le
      (fun (c : ↥(thresholdClass (Fin (2 ^ d)))) (x : Fin (2 ^ d)) => c.val x)
      (fun θ => ⟨thresholdConcept θ, thresholdConcept_mem_thresholdClass θ⟩) id
  have hr : ENNReal.ofReal (2 * (1 / 2 - (α_err + η)) ^ 2 * (d : ℝ) / Real.log 2) ≤
      (OneWayPublicCoin.ecomplexityFun (α_err + η)
        (fun (c : ↥(thresholdClass (Fin (2 ^ d)))) (x : Fin (2 ^ d)) => c.val x) : ℝ≥0∞) :=
    (ecomplexityFun_greaterThan_lower_bound d hγ_le).trans (ENat.toENNReal_mono hgt_le)
  have hlb := sample_mul_eps_ge_of_isPrivatePACLearner hα0 hβ0 hβ1 hη hL hr
  have h1 : 1 / η = 4 / (1 - 2 * α_err) := by
    dsimp only [η]
    field_simp [show (1 - 2 * α_err : ℝ) ≠ 0 by linarith]
    ring
  have h2 : Real.log 2 * (2 * (1 / 2 - (α_err + η)) ^ 2 * (d : ℝ) / Real.log 2 - 1) =
      (1 - 2 * α_err) ^ 2 / 8 * (d : ℝ) - Real.log 2 := by
    dsimp only [η]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog2]
    ring
  rw [h1, h2] at hlb
  exact hlb

/-- **Standard-constant `Ω(d / ε)` pure-DP PAC lower bound for 1D thresholds** ([Vadhan2016, §8.3,
p. 72]): every `(ε, 0)`-DP (even improper) `(1 / 6, 1 / 3)`-PAC learner for
`thresholdClass (Fin (2 ^ d))` over `realizableDistributions (thresholdClass (Fin (2 ^ d)))` using
`m` samples satisfies `(1 / 18) * d - 2 ≤ m * ε`. -/
theorem thresholdClass_privatePAC_sample_lower_bound_std {d m : ℕ}
    {L : LabeledSample (Fin (2 ^ d)) Bool m → PMF (Fin (2 ^ d) → Bool)} {ε : ℝ}
    (hL : IsPrivatePACLearner L (thresholdClass (Fin (2 ^ d)))
      (realizableDistributions (thresholdClass (Fin (2 ^ d)))) (1 / 6) (1 / 3) ε 0) :
    (1 / 18 : ℝ) * (d : ℝ) - 2 ≤ (m : ℝ) * ε := by
  have hlb := thresholdClass_privatePAC_sample_lower_bound (d := d) (m := m) (α_err := 1 / 6)
    (β_conf := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    rw [← Real.exp_natCast_mul] at hsq
    norm_num at hsq ⊢
    linarith
  have hlog6 : Real.log 6 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
  have hmax : max (1 : ℝ) (Real.log (4 / (1 - 2 * (1 / 6))) / (1 - 1 / 3)) ≤ 3 := by
    rw [show (4 : ℝ) / (1 - 2 * (1 / 6)) = 6 by norm_num, show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]
    exact max_le (by norm_num) (by linarith)
  have hconst :
      Real.log 2 + Real.log (max (1 : ℝ) (Real.log (4 / (1 - 2 * (1 / 6))) / (1 - 1 / 3))) ≤ 2 := by
    have hpos : 0 < max (1 : ℝ) (Real.log (4 / (1 - 2 * (1 / 6))) / (1 - 1 / 3)) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    calc Real.log 2 + Real.log (max (1 : ℝ) (Real.log (4 / (1 - 2 * (1 / 6))) / (1 - 1 / 3)))
        ≤ Real.log 2 + Real.log 3 := add_le_add_right (Real.log_le_log hpos hmax) _
      _ = Real.log 6 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
      _ ≤ 2 := hlog6.le
  have hcoeff : (1 - 2 * (1 / 6 : ℝ)) ^ 2 / 8 = 1 / 18 := by norm_num
  linarith

end ThresholdLowerBound

/-! ### Concrete non-vacuous witnesses -/

/-- Witness 1 (separation): on `Fin (2 ^ 72)`, 1D thresholds have `vcDim = 1`, while every
`(1 / 10, 0)`-DP (even improper) `(1 / 6, 1 / 3)`-PAC learner requires at least `20` samples. -/
private example :
    vcDim (thresholdClass (Fin (2 ^ 72))) = 1 ∧
      ∀ (m : ℕ) (L : LabeledSample (Fin (2 ^ 72)) Bool m → PMF (Fin (2 ^ 72) → Bool)),
        IsPrivatePACLearner L (thresholdClass (Fin (2 ^ 72)))
          (realizableDistributions (thresholdClass (Fin (2 ^ 72)))) (1 / 6) (1 / 3) (1 / 10) 0 →
          20 ≤ m := by
  have : Nontrivial (Fin (2 ^ 72)) :=
    ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  refine ⟨vcDim_thresholdClass, fun m L hL => ?_⟩
  have hlb := thresholdClass_privatePAC_sample_lower_bound_std hL
  have hm : (20 : ℝ) ≤ (m : ℝ) := by
    norm_num at hlb
    linarith
  exact_mod_cast hm

/-- Witness 2 (positive construction on `Fin 2`): a 1-bit deterministic one-way protocol for
`thresholdClass (Fin 2)` yields an explicit `(1 / 4, 1 / 4)`-accurate `(1, 0)`-DP PAC learner via
`oneWayPrivateLearner` with `m = 3200` samples. -/
private example :
    ∃ (L : LabeledSample (Fin 2) Bool 3200 → PMF (Fin 2 → Bool)),
      IsPrivatePACLearner L (thresholdClass (Fin 2))
        (realizableDistributions (thresholdClass (Fin 2))) (1 / 4) (1 / 4) 1 0 := by
  let P : OneWayProtocol ↥(thresholdClass (Fin 2)) (Fin 2) Bool :=
    { bits := 1
      send := fun c _ => c.val 0
      decide := fun m x => if x = 0 then m 0 else false }
  let μ : OneWayPublicCoin ↥(thresholdClass (Fin 2)) (Fin 2) Bool := PMF.pure P
  have hrun (c : ↥(thresholdClass (Fin 2))) (x : Fin 2) : P.run c x = c.val x := by
    obtain ⟨θ, hθ⟩ := mem_thresholdClass.mp c.property
    fin_cases θ <;> fin_cases x <;> simp [P, OneWayProtocol.run, ← hθ]
  have hsol : μ.Solves 0 (fun (c : ↥(thresholdClass (Fin 2))) x b => c.val x = b)
      Set.univ := by
    intro q _
    change (OneWayProtocol.randomizedCost _ _ _).errorProb (PMF.pure P) _ q ≤ 0
    rw [RandomizedCost.errorProb_pure]
    simp [OneWayProtocol.randomizedCost, hrun]
  have hcost : μ.cost ≤ (1 : ℕ) := by
    rw [OneWayPublicCoin.cost, Probability.PMF.maxCost_pure]
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_one
  have hlog32 : Real.log 32 ≤ 5 := Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
  have hlog16 : Real.log 16 ≤ 4 := Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
  refine ⟨oneWayPrivateLearner μ 3200 1,
    isPrivatePACLearner_oneWayPrivateLearner (k := 1) (γ := 0) hcost hsol
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
  · rw [show (8 : ℝ) / (1 / 4) = 32 by norm_num]
    norm_num
    linarith
  · rw [show (4 : ℝ) / (1 / 4) = 16 by norm_num]
    norm_num
    linarith

/-- Witness 3 (degenerate boundary `d = 0`): on the singleton domain `Fin (2 ^ 0)`, `greaterThan`
is constant `false`, so its one-way complexity is `0`, matching the zero lower bound at `d = 0`. -/
private example :
    OneWayPublicCoin.ecomplexityFun (1 / 3) (greaterThan (X := Fin (2 ^ 0))) = 0 := by
  let P : OneWayProtocol (Fin (2 ^ 0)) (Fin (2 ^ 0)) Bool :=
    { bits := 0, send := fun _ => Fin.elim0, decide := fun _ _ => false }
  refine le_antisymm ?_ zero_le
  refine (OneWayPublicCoin.ecomplexity_le_cost (μ := PMF.pure P) ?_).trans ?_
  · intro q _
    rw [RandomizedCost.errorProb_pure]
    have hq_eq : q.1 = q.2 := Fin.ext (by
      have h1 := q.1.isLt
      have h2 := q.2.isLt
      omega)
    have hq : greaterThan q.1 q.2 = false := by
      rw [hq_eq]
      simp [greaterThan]
    simp [OneWayProtocol.randomizedCost, P, OneWayProtocol.run, hq]
  · rw [OneWayPublicCoin.cost, Probability.PMF.maxCost_pure]
    rfl

end Cslib.Privacy
