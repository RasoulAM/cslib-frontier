/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Pointwise

/-!
# Smoothed, mixture, and TV-proximity characterizations of approximate differential privacy

This module formalizes approximate `(ε, δ)`-differential privacy as smoothed differential privacy
[Vadhan2016, §1.6, Lemma 1.5], together with the `ε = 0` statistical-distance remark
(`DifferentiallyPrivate.zero_iff_closeTo`, [Vadhan2016, §1.6, p. 9]), and companion structural
characterizations not stated in [Vadhan2016, §1.6]:

1. **One-directional smoothed differential privacy** (`hockeyStick_le_iff_exists_smoothed_oneSided`,
   `DifferentiallyPrivate.iff_exists_smoothed_oneSided`) [Vadhan2016, §1.6, Lemma 1.5]: on printed
   p. 9, [Vadhan2016] defines `(ε, δ)`-indistinguishability of `Y` and `Y'` by the one-directional
   inequality `Pr[Y ∈ T] ≤ exp ε · Pr[Y' ∈ T] + δ` and states Lemma 1.5 using that notion on both
   sides. For `0 ≤ ε` and `δ < 1`, `hockeyStick (exp ε) P Q ≤ δ` holds if and only if there exist
   joint distributions `J₁, J₂ : PMF (Bool × α)` with second marginals `P, Q`, `true`-event
   probabilities at least `1 - δ`, and `conditionalSnd J₁ true a ≤ exp ε * conditionalSnd J₂ true a`
   for all `a`. Because discrete atoms cannot be split by deterministic subsets `S ⊆ α` (for
   example `(3/4, 1/4)` vs `(1/4, 3/4)` at `ε = 0, δ = 1/2`), events are modeled as randomized
   Boolean couplings `Bool × α`; `δ < 1` ensures `Pr[fst = true] ≥ 1 - δ > 0` so conditioning is
   genuinely supported and excludes disjoint point masses at `δ = 1`.
2. **Symmetric (two-directional) smoothed DP and `(1 - δ)`-mixture characterizations** (companion
   results not stated in [Vadhan2016, §1.6]): for `0 ≤ ε` and `δ ≤ 1`, symmetric hockey-stick
   divergence at most `δ` holds if and only if `P` and `Q` decompose as `(1 - δ)`-mixtures
   `P = (1 - δ) P₀ + δ P₁`, `Q = (1 - δ) Q₀ + δ Q₁` with two-sided `(ε, 0)`-indistinguishable core
   components `P₀, Q₀` (`hockeyStick_le_iff_exists_mixture`,
   `DifferentiallyPrivate.iff_exists_mixture`), specializing at `ε = 0` to common-component TV
   mixtures (`closeTo_iff_exists_mixture`). For `δ < 1`, this yields the symmetric two-directional
   smoothed-DP equivalence (`hockeyStick_le_iff_exists_smoothed`,
   `DifferentiallyPrivate.iff_exists_smoothed`) supplying a single pair `(J₁, J₂)` that satisfies
   both directions simultaneously.
3. **Single `δ`-TV-close intermediate distribution** (companion characterization not stated in
   [Vadhan2016, §1.6], related to the single-distribution intermediate form of [DworkRoth2014]
   in the two-sided ratio setting): for `0 ≤ ε` and any `δ : ℝ≥0∞`, there exists `P' : PMF α` with
   `CloseTo P P' δ` and two-sided `(ε, 0)`-indistinguishable from `Q` if and only if
   `hockeyStick (exp ε) P Q ≤ δ` and `hockeyStick (exp ε) Q P ≤ exp ε * δ`
   (`hockeyStick_le_iff_exists_closeTo`, with mechanism-level symmetric forward corollary
   `DifferentiallyPrivate.exists_closeTo`). The asymmetric reverse slack `exp ε * δ` is exact
   (attained by `P = pure true`, `Q = (1/3, 2/3)`, `ε = log 2`, `δ = 1/3`).

## Main results

* `Cslib.Privacy.hockeyStick_le_iff_exists_smoothed_oneSided`,
  `Cslib.Privacy.DifferentiallyPrivate.iff_exists_smoothed_oneSided`: one-directional smoothed-DP
  randomized-event conditioning characterization for `0 ≤ ε`, `δ < 1` [Vadhan2016, §1.6, Lemma 1.5].
* `Cslib.Privacy.hockeyStick_le_iff_exists_smoothed`,
  `Cslib.Privacy.DifferentiallyPrivate.iff_exists_smoothed`: symmetric (two-directional) smoothed-DP
  variant supplying a single coupling pair for both directions simultaneously (`0 ≤ ε`, `δ < 1`).
* `Cslib.Privacy.hockeyStick_le_iff_exists_mixture`,
  `Cslib.Privacy.DifferentiallyPrivate.iff_exists_mixture`,
  `Cslib.Privacy.closeTo_iff_exists_mixture`: companion `(1 - δ)`-mixture characterizations for
  `0 ≤ ε`, `δ ≤ 1` and its `ε = 0` total-variation specialization.
* `Cslib.Privacy.hockeyStick_le_iff_exists_closeTo`,
  `Cslib.Privacy.DifferentiallyPrivate.exists_closeTo`: companion exact asymmetric characterization
  and mechanism-level symmetric forward corollary via a single `δ`-TV-close distribution.

## References

* [DworkRoth2014]
* [Vadhan2016]
-/

open scoped ENNReal unitInterval

public section

namespace Cslib.Privacy

variable {α : Type*}

/-! ### Helper constructors -/

/-- Pointwise mixture bound: if `P = (1 - δ) P₀ + δ P₁`, `Q = (1 - δ) Q₀ + δ Q₁`, and
`P₀ ≤ c * Q₀`, then `hockeyStick c P Q ≤ δ`. -/
private theorem hockeyStick_le_of_mixture {P Q P₀ Q₀ P₁ Q₁ : PMF α} {c δ : ℝ≥0∞}
    (hP : ∀ a, P a = (1 - δ) * P₀ a + δ * P₁ a)
    (hQ : ∀ a, Q a = (1 - δ) * Q₀ a + δ * Q₁ a)
    (h0 : ∀ a, P₀ a ≤ c * Q₀ a) :
    Probability.PMF.hockeyStick c P Q ≤ δ := by
  have h := Probability.PMF.hockeyStick_le_of_one_sub_mul_le c δ
    (fun a => (hP a).symm ▸ le_self_add) (fun a => (hQ a).symm ▸ le_self_add)
  rwa [(Probability.PMF.hockeyStick_eq_zero_iff c P₀ Q₀).mpr h0, mul_zero, add_zero] at h

/-- From a sub-probability weight `p ≤ P` with `∑' p = 1 - δ` (`δ < 1`), build the normalized core
`P₀` (`P₀ a = (1 - δ)⁻¹ * p a`) and residual `P₁` such that `P = (1 - δ) * P₀ + δ * P₁`. -/
private theorem exists_mixture_of_subprob (P : PMF α) {p : α → ℝ≥0∞} {δ : ℝ≥0∞}
    (hδ : δ < 1) (hpP : ∀ a, p a ≤ P a) (hsum : ∑' a, p a = 1 - δ) :
    ∃ P₀ P₁ : PMF α, (∀ a, P₀ a = (1 - δ)⁻¹ * p a) ∧
      ∀ a, P a = (1 - δ) * P₀ a + δ * P₁ a := by
  have h1δ0 : 1 - δ ≠ 0 := (tsub_pos_of_lt hδ).ne'
  have h1δ_top : 1 - δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  let P₀ : PMF α := PMF.normalize p (hsum ▸ h1δ0) (hsum ▸ h1δ_top)
  have hP₀ : ∀ a, P₀ a = (1 - δ)⁻¹ * p a := fun a => by
    rw [PMF.normalize_apply, hsum, mul_comm]
  have h1δP₀ (a : α) : (1 - δ) * P₀ a = p a := by
    rw [hP₀, ← mul_assoc, ENNReal.mul_inv_cancel h1δ0 h1δ_top, one_mul]
  rcases eq_or_ne δ 0 with rfl | hδ0
  · let P' : PMF α := ⟨p, (hsum.trans (tsub_zero 1)) ▸ CompleteLattice.summable.hasSum⟩
    have hPeq : P' = P := Probability.PMF.eq_of_le hpP
    exact ⟨P₀, P, hP₀, fun a => by rw [h1δP₀, zero_mul, add_zero, ← hPeq]; rfl⟩
  · have hδ_top : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ.le
    have hrsum : ∑' a, (P a - p a) = δ := by
      have hadd : (1 - δ) + ∑' a, (P a - p a) = (1 - δ) + δ := by
        calc (1 - δ) + ∑' a, (P a - p a)
            = ∑' a, p a + ∑' a, (P a - p a) := by rw [hsum]
          _ = ∑' a, P a := by
              rw [← tsum_add]; exact tsum_congr fun a => add_tsub_cancel_of_le (hpP a)
          _ = 1 := P.tsum_coe
          _ = (1 - δ) + δ := (tsub_add_cancel_of_le hδ.le).symm
      exact (ENNReal.add_right_inj h1δ_top).mp hadd
    refine ⟨P₀, PMF.normalize (fun a => P a - p a) (hrsum ▸ hδ0) (hrsum ▸ hδ_top), hP₀,
      fun a => ?_⟩
    rw [h1δP₀, PMF.normalize_apply, hrsum, mul_left_comm, ENNReal.mul_inv_cancel hδ0 hδ_top,
      mul_one, add_tsub_cancel_of_le (hpP a)]

/-- Package a `(1 - δ)`-mixture `P = (1 - δ) P₀ + δ P₁` with `δ < 1` as a randomized-event coupling
`J : PMF (Bool × α)` with second marginal `P`, `Pr[fst = true] = 1 - δ`, and conditioned law
`conditionalSnd J true = P₀`. -/
private theorem exists_coupling_of_mixture {P P₀ P₁ : PMF α} {δ : ℝ≥0∞} (hδ : δ < 1)
    (hP : ∀ a, P a = (1 - δ) * P₀ a + δ * P₁ a) :
    ∃ J : PMF (Bool × α), J.map Prod.snd = P ∧ (J.map Prod.fst) true = 1 - δ ∧
      Probability.PMF.conditionalSnd J true = P₀ := by
  have h1δ_top : 1 - δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  let q : I := ⟨(1 - δ).toReal, ENNReal.toReal_nonneg,
    by simpa using (ENNReal.toReal_le_toReal h1δ_top ENNReal.one_ne_top).mpr tsub_le_self⟩
  have hq_true : Probability.PMF.coin q true = 1 - δ := by
    simp [Probability.PMF.coin_apply, q, ENNReal.ofReal_toReal h1δ_top]
  have hq_false : Probability.PMF.coin q false = δ := by
    have hsum := Probability.PMF.apply_true_add_apply_false (Probability.PMF.coin q)
    rw [hq_true] at hsum
    exact (ENNReal.add_right_inj h1δ_top).mp (hsum.trans (tsub_add_cancel_of_le hδ.le).symm)
  have htrue_supp : true ∈ (Probability.PMF.coin q).support := by
    rw [PMF.mem_support_iff, hq_true]; exact (tsub_pos_of_lt hδ).ne'
  refine ⟨(Probability.PMF.coin q).bind fun b => (if b then P₀ else P₁).map (b, ·),
    PMF.ext fun a => ?_, ?_, ?_⟩
  · rw [Probability.PMF.map_snd_bind_pair, Probability.PMF.bind_bool_apply]
    simp [hq_true, hq_false, hP a]
  · rw [Probability.PMF.map_fst_bind_pair, hq_true]
  · rw [Probability.PMF.conditionalSnd_bind_pair _ _ true htrue_supp]; rfl

/-- Backward direction of smoothed DP: if `J₁, J₂ : PMF (Bool × α)` have second marginals `P, Q`,
`true`-event probabilities at least `1 - δ`, and `c`-bounded conditional second marginals given
`true`, then `hockeyStick c P Q ≤ δ`. -/
private theorem hockeyStick_le_of_smoothed {P Q : PMF α} {J₁ J₂ : PMF (Bool × α)} {c δ : ℝ≥0∞}
    (hJ₁ : J₁.map Prod.snd = P) (hJ₂ : J₂.map Prod.snd = Q)
    (hE₁ : 1 - δ ≤ (J₁.map Prod.fst) true) (hE₂ : 1 - δ ≤ (J₂.map Prod.fst) true)
    (hcond : ∀ a, Probability.PMF.conditionalSnd J₁ true a ≤
      c * Probability.PMF.conditionalSnd J₂ true a) :
    Probability.PMF.hockeyStick c P Q ≤ δ := by
  have hbound (J : PMF (Bool × α)) (hE : 1 - δ ≤ (J.map Prod.fst) true) (a : α) :
      (1 - δ) * Probability.PMF.conditionalSnd J true a ≤ (J.map Prod.snd) a :=
    calc (1 - δ) * Probability.PMF.conditionalSnd J true a
        ≤ (J.map Prod.fst) true * Probability.PMF.conditionalSnd J true a := mul_le_mul' hE le_rfl
      _ = J (true, a) := Probability.PMF.marginal_mul_conditionalSnd J true a
      _ ≤ (J.map Prod.snd) a := Probability.PMF.le_map_apply J Prod.snd (true, a)
  have h := Probability.PMF.hockeyStick_le_of_one_sub_mul_le c δ
    (fun a => hJ₁ ▸ hbound J₁ hE₁ a) (fun a => hJ₂ ▸ hbound J₂ hE₂ a)
  rwa [(Probability.PMF.hockeyStick_eq_zero_iff c _ _).mpr hcond, mul_zero, add_zero] at h

/-! ### Mixture characterization -/

/-- **Mixture characterization of symmetric approximate differential privacy** (companion result not
stated in [Vadhan2016, §1.6]): for `0 ≤ ε` and `δ ≤ 1`, two distributions `P, Q : PMF α` have
symmetric hockey-stick divergence at most `δ` at factor `exp ε` if and only if they decompose as
`(1 - δ)`-mixtures `P = (1 - δ) P₀ + δ P₁` and `Q = (1 - δ) Q₀ + δ Q₁` whose core components
`P₀, Q₀` are two-sided `(ε, 0)`-indistinguishable. -/
theorem hockeyStick_le_iff_exists_mixture (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) P Q ≤ δ ∧
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) Q P ≤ δ ↔
      ∃ P₀ Q₀ P₁ Q₁ : PMF α,
        (∀ a, P a = (1 - δ) * P₀ a + δ * P₁ a) ∧
        (∀ a, Q a = (1 - δ) * Q₀ a + δ * Q₁ a) ∧
        (∀ a, P₀ a ≤ ENNReal.ofReal (Real.exp ε) * Q₀ a) ∧
        (∀ a, Q₀ a ≤ ENNReal.ofReal (Real.exp ε) * P₀ a) := by
  set c := ENNReal.ofReal (Real.exp ε)
  have hc : 1 ≤ c := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  refine ⟨fun ⟨hPQ, hQP⟩ => ?_, fun ⟨P₀, Q₀, P₁, Q₁, hP, hQ, h0, h0'⟩ =>
    ⟨hockeyStick_le_of_mixture hP hQ h0, hockeyStick_le_of_mixture hQ hP h0'⟩⟩
  rcases eq_or_lt_of_le hδ with rfl | hδ1
  · exact ⟨P, P, P, Q, fun a => by simp, fun a => by simp,
      fun a => le_mul_of_one_le_left' hc, fun a => le_mul_of_one_le_left' hc⟩
  obtain ⟨p, q, hpP, hqQ, hpq, hqp, hp_sum, hq_sum⟩ :=
    Probability.PMF.exists_subprob_of_hockeyStick_le_eq P Q hc hPQ hQP
  obtain ⟨P₀, P₁, hP₀, hP⟩ := exists_mixture_of_subprob P hδ1 hpP hp_sum
  obtain ⟨Q₀, Q₁, hQ₀, hQ⟩ := exists_mixture_of_subprob Q hδ1 hqQ hq_sum
  refine ⟨P₀, Q₀, P₁, Q₁, hP, hQ, fun a => ?_, fun a => ?_⟩
  · rw [hP₀, hQ₀, mul_left_comm]; exact mul_le_mul_right (hpq a) _
  · rw [hP₀, hQ₀, mul_left_comm]; exact mul_le_mul_right (hqp a) _

/-! ### Smoothed DP: randomized-event conditioning characterizations (Vadhan 2016, Lemma 1.5) -/

/-- **Approximate DP as smoothed DP (one-directional)** [Vadhan2016, §1.6, Lemma 1.5]: for `0 ≤ ε`
and `δ < 1`, two distributions `P, Q : PMF α` satisfy `hockeyStick (exp ε) P Q ≤ δ` if and only if
there exist randomized-event couplings `J₁, J₂ : PMF (Bool × α)` with second marginals `P, Q`,
`true`-event probabilities at least `1 - δ`, and `conditionalSnd J₁ true a ≤ exp ε * conditionalSnd
J₂ true a` for all `a`. This matches the one-directional notion of `(ε, δ)`-indistinguishability
displayed on printed p. 9 of [Vadhan2016] (with randomized Boolean events and the `δ < 1`
positive-event-probability guard for discrete `PMF` conditioning). -/
theorem hockeyStick_le_iff_exists_smoothed_oneSided (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) P Q ≤ δ ↔
      ∃ J₁ J₂ : PMF (Bool × α),
        J₁.map Prod.snd = P ∧ J₂.map Prod.snd = Q ∧
        1 - δ ≤ (J₁.map Prod.fst) true ∧ 1 - δ ≤ (J₂.map Prod.fst) true ∧
        ∀ a, Probability.PMF.conditionalSnd J₁ true a ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₂ true a := by
  refine ⟨fun hPQ => ?_, fun ⟨J₁, J₂, hJ₁, hJ₂, hE₁, hE₂, h12⟩ =>
    hockeyStick_le_of_smoothed hJ₁ hJ₂ hE₁ hE₂ h12⟩
  set c := ENNReal.ofReal (Real.exp ε)
  have hc1 : 1 ≤ c := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  have hc0 : c ≠ 0 := (lt_of_lt_of_le zero_lt_one hc1).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set p₀ : α → ℝ≥0∞ := fun a => min (P a) (c * Q a)
  have hp₀_ge : 1 - δ ≤ ∑' a, p₀ a := tsub_le_iff_right.mpr <| by
    calc (1 : ℝ≥0∞) = ∑' a, P a := P.tsum_coe.symm
      _ = Probability.PMF.hockeyStick c P Q + ∑' a, p₀ a := by
          rw [Probability.PMF.hockeyStick_def, ← tsum_add]
          exact tsum_congr fun a => tsub_add_min.symm
      _ ≤ ∑' a, p₀ a + δ := by rw [add_comm]; gcongr
  have hp₀_ne0 : ∑' a, p₀ a ≠ 0 := (lt_of_lt_of_le (tsub_pos_of_lt hδ) hp₀_ge).ne'
  have hp₀_top : ∑' a, p₀ a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((tsum_le_tsum fun a => min_le_left _ _).trans P.tsum_coe.le)
  set s := (1 - δ) / ∑' a, p₀ a
  have hs1 : s ≤ 1 :=
    (ENNReal.div_le_iff_le_mul (Or.inl hp₀_ne0) (Or.inl hp₀_top)).mpr (by simpa only [one_mul])
  set p : α → ℝ≥0∞ := fun a => s * p₀ a
  have hpP : ∀ a, p a ≤ P a := fun a => (mul_le_mul' hs1 (min_le_left _ _)).trans_eq (one_mul _)
  have hp_sum : ∑' a, p a = 1 - δ := by
    rw [ENNReal.tsum_mul_left, ENNReal.div_mul_cancel hp₀_ne0 hp₀_top]
  have hinv_le : ∀ a, c⁻¹ * p a ≤ Q a := fun a => by
    calc c⁻¹ * (s * p₀ a) ≤ c⁻¹ * (1 * (c * Q a)) := by gcongr; exact min_le_right _ _
      _ = Q a := by rw [one_mul, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
  have hinv_sum : ∑' a, c⁻¹ * p a ≤ 1 - δ := by
    rw [ENNReal.tsum_mul_left, hp_sum]
    exact mul_le_of_le_one_left' (ENNReal.inv_le_one.mpr hc1)
  obtain ⟨q, hinv_q, hqQ, hq_sum⟩ := Probability.exists_weight_between_tsum_eq hinv_le hinv_sum
    (Q.tsum_coe.symm ▸ tsub_le_self)
  obtain ⟨P₀, P₁, hP₀, hP⟩ := exists_mixture_of_subprob P hδ hpP hp_sum
  obtain ⟨Q₀, Q₁, hQ₀, hQ⟩ := exists_mixture_of_subprob Q hδ hqQ hq_sum
  obtain ⟨J₁, hJ₁, hE₁, hC₁⟩ := exists_coupling_of_mixture hδ hP
  obtain ⟨J₂, hJ₂, hE₂, hC₂⟩ := exists_coupling_of_mixture hδ hQ
  refine ⟨J₁, J₂, hJ₁, hJ₂, hE₁.ge, hE₂.ge, fun a => ?_⟩
  rw [hC₁, hC₂, hP₀, hQ₀, mul_left_comm c]
  exact mul_le_mul_right (by
    calc p a = c * (c⁻¹ * p a) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
      _ ≤ c * q a := mul_le_mul_right (hinv_q a) c) (1 - δ)⁻¹

/-- **Symmetric (two-directional) smoothed DP**: companion symmetric variant of
[Vadhan2016, §1.6, Lemma 1.5] (whose printed statement is one-directional; see
`hockeyStick_le_iff_exists_smoothed_oneSided`). For `0 ≤ ε` and `δ < 1`, symmetric hockey-stick
divergence at most `δ` holds if and only if there exists a single pair of randomized-event couplings
`J₁, J₂ : PMF (Bool × α)` with second marginals `P, Q`, event probabilities
`Pr[fst = true] ≥ 1 - δ`, and two-sided `(ε, 0)`-indistinguishable conditioned distributions
`conditionalSnd J₁ true`, `conditionalSnd J₂ true`. -/
theorem hockeyStick_le_iff_exists_smoothed (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) P Q ≤ δ ∧
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) Q P ≤ δ ↔
      ∃ J₁ J₂ : PMF (Bool × α),
        J₁.map Prod.snd = P ∧ J₂.map Prod.snd = Q ∧
        1 - δ ≤ (J₁.map Prod.fst) true ∧ 1 - δ ≤ (J₂.map Prod.fst) true ∧
        (∀ a, Probability.PMF.conditionalSnd J₁ true a ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₂ true a) ∧
        (∀ a, Probability.PMF.conditionalSnd J₂ true a ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₁ true a) := by
  refine ⟨fun h => ?_, fun ⟨J₁, J₂, hJ₁, hJ₂, hE₁, hE₂, h12, h21⟩ =>
    ⟨hockeyStick_le_of_smoothed hJ₁ hJ₂ hE₁ hE₂ h12,
      hockeyStick_le_of_smoothed hJ₂ hJ₁ hE₂ hE₁ h21⟩⟩
  obtain ⟨P₀, Q₀, P₁, Q₁, hP, hQ, h0, h0'⟩ :=
    (hockeyStick_le_iff_exists_mixture P Q hε hδ.le).mp h
  obtain ⟨J₁, hJ₁, hE₁, hC₁⟩ := exists_coupling_of_mixture hδ hP
  obtain ⟨J₂, hJ₂, hE₂, hC₂⟩ := exists_coupling_of_mixture hδ hQ
  exact ⟨J₁, J₂, hJ₁, hJ₂, hE₁.ge, hE₂.ge,
    fun a => by rw [hC₁, hC₂]; exact h0 a, fun a => by rw [hC₁, hC₂]; exact h0' a⟩

/-! ### Single `δ`-TV-close intermediate distribution characterization -/

/-- **Single `δ`-TV-close distribution characterization** (companion result not stated in
[Vadhan2016, §1.6], related to the single-distribution intermediate form of [DworkRoth2014] in the
two-sided ratio setting): for `0 ≤ ε` and any `δ : ℝ≥0∞`, there exists `P' : PMF α` within total
variation distance `δ` of `P` and two-sided `(ε, 0)`-indistinguishable from `Q` if and only if
`hockeyStick (exp ε) P Q ≤ δ` and `hockeyStick (exp ε) Q P ≤ exp ε * δ`. The asymmetric `exp ε * δ`
bound in the reverse direction is sharp. -/
theorem hockeyStick_le_iff_exists_closeTo (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ≥0∞) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) P Q ≤ δ ∧
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) Q P ≤
        ENNReal.ofReal (Real.exp ε) * δ ↔
      ∃ P' : PMF α, Probability.CloseTo P P' δ ∧
        (∀ a, P' a ≤ ENNReal.ofReal (Real.exp ε) * Q a) ∧
        (∀ a, Q a ≤ ENNReal.ofReal (Real.exp ε) * P' a) := by
  set c := ENNReal.ofReal (Real.exp ε)
  have hc1 : 1 ≤ c := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  have hc0 : c ≠ 0 := (lt_of_lt_of_le zero_lt_one hc1).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul_inv (x : ℝ≥0∞) : c * (c⁻¹ * x) = x := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
  have hinv_mul (x : ℝ≥0∞) : c⁻¹ * (c * x) = x := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
  constructor
  · rintro ⟨hPQ, hQP⟩
    set w : α → ℝ≥0∞ := fun a => min (max (P a) (c⁻¹ * Q a)) (c * Q a)
    have hlow : ∀ a, c⁻¹ * Q a ≤ w a := fun a =>
      le_min (le_max_right _ _) (mul_le_mul_left ((ENNReal.inv_le_one.mpr hc1).trans hc1) (Q a))
    have hhigh : ∀ a, w a ≤ c * Q a := fun a => min_le_right _ _
    have hPw : ∀ a, P a - w a = P a - c * Q a := fun a => by
      rcases le_or_gt (P a) (c * Q a) with h | h
      · rw [tsub_eq_zero_of_le (le_min (le_max_left _ _) h), tsub_eq_zero_of_le h]
      · simp only [w, min_eq_right (h.le.trans (le_max_left _ _))]
    have hwP : ∀ a, w a - P a = c⁻¹ * (Q a - c * P a) := fun a => by
      rcases le_or_gt (c⁻¹ * Q a) (P a) with h | h
      · rw [tsub_eq_zero_of_le ((min_le_left _ _).trans (max_le le_rfl h)),
          tsub_eq_zero_of_le (hmul_inv (Q a) ▸ mul_le_mul_right h c), mul_zero]
      · have hwa : w a = c⁻¹ * Q a :=
          le_antisymm ((min_le_left _ _).trans (max_le h.le le_rfl)) (hlow a)
        rw [hwa, ENNReal.mul_sub (fun _ _ => ENNReal.inv_ne_top.mpr hc0), hinv_mul]
    have hscale (r : ℝ≥0∞) : ∑' a, r * Q a = r :=
      (ENNReal.tsum_mul_left).trans (by rw [Q.tsum_coe, mul_one])
    rcases le_total (∑' a, w a) 1 with hM | hM
    · obtain ⟨w', hwP', hP'c, hsum⟩ := Probability.exists_weight_between_tsum_eq hhigh hM
        (hc1.trans_eq (hscale c).symm)
      refine ⟨⟨w', hsum ▸ CompleteLattice.summable.hasSum⟩,
        Probability.closeTo_iff_tsum_tsub_le.mpr ?_, hP'c,
        fun a => hmul_inv (Q a) ▸ mul_le_mul_right ((hlow a).trans (hwP' a)) c⟩
      exact (tsum_le_tsum fun a => tsub_le_tsub_left (hwP' a) (P a)).trans
        ((tsum_congr hPw).trans_le hPQ)
    · obtain ⟨w', hinvP', hP'w, hsum⟩ := Probability.exists_weight_between_tsum_eq hlow
        ((hscale c⁻¹).trans_le (ENNReal.inv_le_one.mpr hc1)) hM
      refine ⟨⟨w', hsum ▸ CompleteLattice.summable.hasSum⟩,
        (Probability.closeTo_iff_tsum_tsub_le.mpr ?_).symm,
        fun a => (hP'w a).trans (hhigh a),
        fun a => hmul_inv (Q a) ▸ mul_le_mul_right (hinvP' a) c⟩
      calc ∑' a, (w' a - P a) ≤ ∑' a, (w a - P a) :=
            tsum_le_tsum fun a => tsub_le_tsub_right (hP'w a) (P a)
        _ = c⁻¹ * Probability.PMF.hockeyStick c Q P :=
            (tsum_congr hwP).trans ENNReal.tsum_mul_left
        _ ≤ δ := (mul_le_mul_right hQP c⁻¹).trans_eq (hinv_mul δ)
  · rintro ⟨P', hclose, hP'Q, hQP'⟩
    refine ⟨?_, ?_⟩
    · simpa only [one_mul, (Probability.PMF.hockeyStick_eq_zero_iff c P' Q).mpr hP'Q, add_zero]
        using (Probability.PMF.hockeyStick_mul_le 1 c P P' Q).trans
          (add_le_add ((Probability.PMF.hockeyStick_one_le_iff_closeTo P P' δ).mpr hclose) le_rfl)
    · simpa only [mul_one, (Probability.PMF.hockeyStick_eq_zero_iff c Q P').mpr hQP', zero_add]
        using (Probability.PMF.hockeyStick_mul_le c 1 Q P' P).trans
          (add_le_add le_rfl (mul_le_mul_right
            ((Probability.PMF.hockeyStick_one_le_iff_closeTo P' P δ).mpr hclose.symm) c))

/-! ### `ε = 0` total-variation specialization -/

/-- Total-variation (`ε = 0`) specialization of `hockeyStick_le_iff_exists_mixture` (companion
result not stated in [Vadhan2016, §1.6]): for `δ ≤ 1`, `CloseTo P Q δ` holds if and only if `P` and
`Q` share a common `(1 - δ)` mixture component `P₀`. -/
theorem closeTo_iff_exists_mixture (P Q : PMF α) {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    Probability.CloseTo P Q δ ↔
      ∃ P₀ P₁ Q₁ : PMF α,
        (∀ a, P a = (1 - δ) * P₀ a + δ * P₁ a) ∧
        (∀ a, Q a = (1 - δ) * P₀ a + δ * Q₁ a) := by
  have hhs : Probability.CloseTo P Q δ ↔
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp 0)) P Q ≤ δ ∧
        Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp 0)) Q P ≤ δ := by
    rw [Real.exp_zero, ENNReal.ofReal_one, Probability.PMF.hockeyStick_one_comm Q P, and_self,
      Probability.PMF.hockeyStick_one_le_iff_closeTo]
  rw [hhs, hockeyStick_le_iff_exists_mixture P Q le_rfl hδ]
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul]
  constructor
  · rintro ⟨P₀, Q₀, P₁, Q₁, hP, hQ, hPQ, hQP⟩
    have hEq : Q₀ = P₀ := PMF.ext fun a => le_antisymm (hQP a) (hPQ a)
    exact ⟨P₀, P₁, Q₁, hP, hEq ▸ hQ⟩
  · rintro ⟨P₀, P₁, Q₁, hP, hQ⟩
    exact ⟨P₀, P₀, P₁, Q₁, hP, hQ, fun _ => le_rfl, fun _ => le_rfl⟩

/-! ### Mechanism-level wrappers -/

namespace DifferentiallyPrivate

variable {D R : Type*}

/-- Setting `ε = 0` in approximate differential privacy is equivalent to statistical closeness
`CloseTo (M x) (M y) δ` on adjacent datasets [Vadhan2016, §1.6, p. 9]. -/
theorem zero_iff_closeTo {Adj : D → D → Prop} {M : D → PMF R} {δ : ℝ≥0∞} :
    DifferentiallyPrivate Adj M 0 δ ↔
      ∀ ⦃x y⦄, Adj x y → Probability.CloseTo (M x) (M y) δ := by
  simp only [DifferentiallyPrivate, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    Probability.CloseTo]

/-- Mechanism-level one-directional smoothed-DP characterization [Vadhan2016, §1.6, Lemma 1.5]:
for `0 ≤ ε` and `δ < 1`, `M` is `(ε, δ)`-differentially private (with respect to any adjacency
relation `Adj`, not necessarily symmetric) if and only if for every adjacent pair `x, y`, there
exist randomized-event couplings `J₁, J₂ : PMF (Bool × R)` with second marginals `M x, M y`,
event probabilities at least `1 - δ`, and `conditionalSnd J₁ true r ≤ exp ε * conditionalSnd J₂
true r` for all `r`. -/
theorem iff_exists_smoothed_oneSided {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    DifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y⦄, Adj x y → ∃ J₁ J₂ : PMF (Bool × R),
        J₁.map Prod.snd = M x ∧ J₂.map Prod.snd = M y ∧
        1 - δ ≤ (J₁.map Prod.fst) true ∧ 1 - δ ≤ (J₂.map Prod.fst) true ∧
        ∀ r, Probability.PMF.conditionalSnd J₁ true r ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₂ true r := by
  rw [iff_hockeyStick_le]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    hockeyStick_le_iff_exists_smoothed_oneSided _ _ hε hδ

/-- Mechanism-level mixture characterization (companion result not stated in [Vadhan2016, §1.6]):
under symmetric adjacency, `0 ≤ ε`, and `δ ≤ 1`, `M` is `(ε, δ)`-differentially private if and only
if adjacent output laws decompose as `(1 - δ)`-mixtures with two-sided `(ε, 0)`-indistinguishable
core components. -/
theorem iff_exists_mixture {Adj : D → D → Prop} (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → PMF R} {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    DifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y⦄, Adj x y → ∃ P₀ Q₀ P₁ Q₁ : PMF R,
        (∀ r, M x r = (1 - δ) * P₀ r + δ * P₁ r) ∧
        (∀ r, M y r = (1 - δ) * Q₀ r + δ * Q₁ r) ∧
        (∀ r, P₀ r ≤ ENNReal.ofReal (Real.exp ε) * Q₀ r) ∧
        (∀ r, Q₀ r ≤ ENNReal.ofReal (Real.exp ε) * P₀ r) := by
  rw [iff_hockeyStick_le]
  exact ⟨fun h x y hxy => (hockeyStick_le_iff_exists_mixture (M x) (M y) hε hδ).mp
      ⟨h hxy, h (hAdj hxy)⟩,
    fun h x y hxy => ((hockeyStick_le_iff_exists_mixture (M x) (M y) hε hδ).mpr (h hxy)).1⟩

/-- Mechanism-level symmetric (two-directional) smoothed-DP characterization (companion symmetric
variant of [Vadhan2016, §1.6, Lemma 1.5]; see `iff_exists_smoothed_oneSided` for the
one-directional statement): under symmetric adjacency, `0 ≤ ε`, and `δ < 1`, `M` is
`(ε, δ)`-differentially private if and only if for every adjacent pair `x, y`, there exists a
single pair of randomized-event couplings `J₁, J₂ : PMF (Bool × R)` with second marginals
`M x, M y`, event probabilities at least `1 - δ`, and two-sided `(ε, 0)`-indistinguishable
conditioned laws given `true`. -/
theorem iff_exists_smoothed {Adj : D → D → Prop} (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → PMF R} {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδ : δ < 1) :
    DifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y⦄, Adj x y → ∃ J₁ J₂ : PMF (Bool × R),
        J₁.map Prod.snd = M x ∧ J₂.map Prod.snd = M y ∧
        1 - δ ≤ (J₁.map Prod.fst) true ∧ 1 - δ ≤ (J₂.map Prod.fst) true ∧
        (∀ r, Probability.PMF.conditionalSnd J₁ true r ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₂ true r) ∧
        (∀ r, Probability.PMF.conditionalSnd J₂ true r ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₁ true r) := by
  rw [iff_hockeyStick_le]
  exact ⟨fun h x y hxy => (hockeyStick_le_iff_exists_smoothed (M x) (M y) hε hδ).mp
      ⟨h hxy, h (hAdj hxy)⟩,
    fun h x y hxy => ((hockeyStick_le_iff_exists_smoothed (M x) (M y) hε hδ).mpr (h hxy)).1⟩

/-- Mechanism-level single-`δ`-TV-close corollary (companion result not stated in
[Vadhan2016, §1.6]): if `M` is `(ε, δ)`-differentially private with `0 ≤ ε`, then for any mutually
adjacent datasets `x, y`, there exists `P' : PMF R` within total variation distance `δ` of `M x`
and two-sided `(ε, 0)`-indistinguishable from `M y`. -/
theorem exists_closeTo {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate Adj M ε δ) (hε : 0 ≤ ε)
    {x y : D} (hxy : Adj x y) (hyx : Adj y x) :
    ∃ P' : PMF R, Probability.CloseTo (M x) P' δ ∧
      (∀ r, P' r ≤ ENNReal.ofReal (Real.exp ε) * M y r) ∧
      (∀ r, M y r ≤ ENNReal.ofReal (Real.exp ε) * P' r) :=
  (hockeyStick_le_iff_exists_closeTo (M x) (M y) hε δ).mp
    ⟨iff_hockeyStick_le.mp hM hxy,
      (iff_hockeyStick_le.mp hM hyx).trans
        (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)))⟩

end DifferentiallyPrivate

end Cslib.Privacy
