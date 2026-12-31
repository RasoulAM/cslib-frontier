/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Online.TwoLinkRouting.Basic
public import Mathlib.Probability.Notation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Online routing over two links: the lower bound

With `ρ = 1 / ν`, no online rule for the two-link model has a competitive ratio below
`(1 - ρ) * (e / (e - 1))`, not even on bursts of unknown length `T`. The bound also holds for
randomized rules, which are probability spaces of causal rules.

Let `Y t` be the flow sent to the slow link up to time `t` while the burst lasts. The cost on a
burst of length `T` is at least `∫ t in 0..T, (t - Y t) + Y T`. If `T` has density `exp (-T)`, the
expected value of this expression is exactly `1` for every `Y`, while the expected optimum without
the final drain of the queue is `1 - exp (-1)`. The drain costs the factor `1 - ρ`. For a randomized
rule the expected split takes the place of `Y`.

The constant `e / (e - 1)` is the one of randomized ski rental
(`CslibFrontier.DataStructure.Online.SkiRental.Continuous`, [KarlinManasseMcGeochOwicki1994]). A
flow can be split, so deterministic and randomized rules have the same bound here. The theorems are
original to this development.

## Main results

* `Cslib.DataStructure.Online.TwoLinkRouting.le_of_competitiveOnBursts`: **the lower bound for
  online rules**.
* `Cslib.DataStructure.Online.TwoLinkRouting.le_of_competitive_random`: **the lower bound for
  randomized online rules**.
* `Cslib.DataStructure.Online.TwoLinkRouting.competitive_thr_random`: the hypotheses for randomized
  rules can hold.

## References

* [KarlinManasseMcGeochOwicki1994]
-/

public section

namespace Cslib.DataStructure.Online.TwoLinkRouting

open Real MeasureTheory Set intervalIntegral Filter Topology

noncomputable section

/-! ### The burst length with density `exp (-T)` -/

/-- If `p` grows at least as fast as itself, then `exp (-T) * p T` is nondecreasing. -/
private lemma monotoneOn_exp_neg_mul {p p' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hp : ∀ T, HasDerivAt p (p' T) T) (hle : ∀ T ∈ D, p T ≤ p' T) :
    MonotoneOn (fun T => exp (-T) * p T) D := by
  have hw : ∀ T, HasDerivAt (fun T => exp (-T)) (-exp (-T)) T := fun T =>
    ((hasDerivAt_neg T).exp).congr_deriv (by ring)
  have hder : ∀ T, HasDerivAt (fun T => exp (-T) * p T) (exp (-T) * (p' T - p T)) T := fun T =>
    ((hw T).mul (hp T)).congr_deriv (by ring)
  exact monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun T _ => (hder T).continuousAt.continuousWithinAt) (fun T _ => (hder T).hasDerivWithinAt)
    fun T hT => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hle T (interior_subset hT)))

/-- The comparison behind the lower bound. If the burst length `T` has density `exp (-T)`, then the
expected value of `g T + T - g' T` is `1`, while `T ^ 2 / 2` for `T ≤ 1` and `T - 1 / 2` for `1 ≤ T`
have the expected value `1 - exp (-1)`. -/
private lemma exp_div_le_of_head_tail {c : ℝ} (hc : 0 ≤ c) {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ T, HasDerivAt g (g' T) T) (hq : ∀ T, 0 ≤ T → g T ≤ T ^ 2 / 2)
    (hhead : ∀ T ∈ Icc (0 : ℝ) 1, g T + T - c * T ^ 2 / 2 ≤ g' T)
    (htail : ∀ T, 1 ≤ T → g T - ((c - 1) * T - c / 2) ≤ g' T) :
    exp 1 / (exp 1 - 1) ≤ c := by
  have hsq : ∀ T : ℝ, HasDerivAt (fun T : ℝ => T ^ 2 / 2) T T := fun T =>
    ((hasDerivAt_pow 2 T).div_const 2).congr_deriv (by norm_num)
  have h1 := monotoneOn_exp_neg_mul (p := fun T => g T + T + 1 - c * (T ^ 2 / 2 + T + 1))
    (p' := fun T => g' T + 1 - c * (T + 1)) (convex_Icc 0 1)
    (fun T => (((hd T).add (hasDerivAt_id' T)).add_const 1).sub
      ((((hsq T).add (hasDerivAt_id' T)).add_const 1).const_mul c))
    (fun T hT => by linarith [hhead T hT])
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h2 : ∀ N : ℝ, 1 ≤ N → exp (-1) * (g 1 + 1 + 1 - c * (1 + 1 / 2)) ≤
      exp (-N) * (g N + N + 1 - c * (N + 1 / 2)) := fun N hN =>
    monotoneOn_exp_neg_mul (p := fun T => g T + T + 1 - c * (T + 1 / 2))
      (p' := fun T => g' T + 1 - c * 1) (convex_Ici 1)
      (fun T => (((hd T).add (hasDerivAt_id' T)).add_const 1).sub
        (((hasDerivAt_id' T).add_const (1 / 2)).const_mul c))
      (fun T hT => by linarith [htail T hT]) self_mem_Ici hN hN
  dsimp only at h1
  rw [hg0, neg_zero, exp_zero] at h1
  have hbound : ∀ N : ℝ, 1 ≤ N → 1 - c + c * exp (-1) ≤ exp (-N) * (N ^ 2 / 2 + N + 1) := by
    intro N hN
    have h3 : exp (-N) * (g N + N + 1 - c * (N + 1 / 2)) ≤ exp (-N) * (N ^ 2 / 2 + N + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hq N (by linarith)]) (exp_pos _).le
    linarith [h2 N hN]
  have hlim : Tendsto (fun N : ℝ => exp (-N) * (N ^ 2 / 2 + N + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).div_const 2).add
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).add (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
    rw [zero_div, add_zero, add_zero] at h
    exact h.congr fun N => by ring
  have h4 : 1 - c + c * exp (-1) ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)
  have he : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h5 : exp 1 * (1 - c + c * exp (-1)) = exp 1 - c * (exp 1 - 1) := by
    linear_combination c * he
  rw [div_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr one_pos))]
  linarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos 1).le h4]

/-! ### The path of an online rule on the burst that never ends -/

/-- Inflow of the burst that never ends. -/
@[expose] def burstInf (ν : ℝ) (_t : ℝ) : ℝ := ν + 1

/-- Rate on link 2 of the rule `r` on the burst that never ends, set to zero up to time 0. -/
private def pathZ (ν : ℝ) (r : (ℝ → ℝ) → ℝ → ℝ) (s : ℝ) : ℝ := if 0 < s then r (burstInf ν) s else 0

/-- Flow on link 2 up to time `t` of the rule `r` on the burst that never ends. -/
private def pathY (ν : ℝ) (r : (ℝ → ℝ) → ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, pathZ ν r s

section Path

variable {ν : ℝ} {r : (ℝ → ℝ) → ℝ → ℝ}

/-- Up to time `T`, an online rule does the same on the burst of length `T` and on the burst that
never ends. -/
private lemma pathZ_eqOn (hr : Causal r) (T : ℝ) :
    EqOn (pathZ ν r) (r (burst ν T)) (Ioc 0 T) := by
  intro s hs
  simp only [pathZ, ite_eq_left hs.1]
  exact hr _ _ T (fun q hq => by simp [burst, burstInf, hq]) s hs.2

private lemma pathZ_mem (hν : 1 < ν) (hr : Causal r)
    (hF : ∀ T, 0 ≤ T → Feasible ν (burst ν T) (r (burst ν T))) (s : ℝ) :
    pathZ ν r s ∈ Icc 0 (ν + 1) := by
  by_cases hs : 0 < s
  · rw [pathZ_eqOn hr s ⟨hs, le_rfl⟩]
    have h := (hF s hs.le).le_inflow s
    simp only [burst, ite_eq_left le_rfl] at h
    exact ⟨(hF s hs.le).nonneg s, h⟩
  · simp only [pathZ, ite_eq_right hs]
    exact ⟨le_rfl, by linarith⟩

private lemma intervalIntegrable_pathZ (hr : Causal r)
    (hF : ∀ T, 0 ≤ T → Feasible ν (burst ν T) (r (burst ν T))) (p q : ℝ) :
    IntervalIntegrable (pathZ ν r) volume p q := by
  have h0 (q : ℝ) : IntervalIntegrable (pathZ ν r) volume 0 q := by
    rcases le_total 0 q with hq | hq
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq]
      have h : IntegrableOn (r (burst ν q)) (Ioc 0 q) :=
        (hF q hq).int_detour.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)
      exact h.congr_fun (pathZ_eqOn hr q).symm measurableSet_Ioc
    · refine IntervalIntegrable.symm ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq]
      exact integrableOn_zero.congr_fun
        (fun s hs => by simp only [pathZ, ite_eq_right (not_lt.mpr hs.2)]) measurableSet_Ioc
  exact (h0 p).symm.trans (h0 q)

private lemma continuous_pathY (hr : Causal r)
    (hF : ∀ T, 0 ≤ T → Feasible ν (burst ν T) (r (burst ν T))) : Continuous (pathY ν r) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_pathZ hr hF) 0

private lemma pathY_mono (hν : 1 < ν) (hr : Causal r)
    (hF : ∀ T, 0 ≤ T → Feasible ν (burst ν T) (r (burst ν T))) : Monotone (pathY ν r) := by
  intro t T htT
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pathZ hr hF 0 t) (intervalIntegrable_pathZ hr hF t T)
  have h2 : 0 ≤ ∫ s in t..T, pathZ ν r s :=
    intervalIntegral.integral_nonneg htT fun s _ => (pathZ_mem hν hr hF s).1
  simp only [pathY]
  linarith

private lemma pathY_zero : pathY ν r 0 = 0 := intervalIntegral.integral_same

/-- The queue of the rule on the burst of length `T` is at least `t - Y t` until the burst ends. -/
private lemma sub_pathY_le_queue (hr : Causal r)
    (hF : ∀ T, 0 ≤ T → Feasible ν (burst ν T) (r (burst ν T))) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    t - pathY ν r t ≤ queue ν (burst ν T) (r (burst ν T)) t := by
  refine le_trans (le_of_eq ?_) (netIn_le_queue ν _ _ t)
  unfold netIn
  rw [intervalIntegral.integral_congr_ae (g := fun s => 1 - pathZ ν r s)
    (ae_of_all _ fun s hs => ?_)]
  · rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegrable_pathZ hr hF 0 t)]
    simp [pathY]
  · rw [uIoc_of_le ht.1] at hs
    have hsT : s ≤ T := hs.2.trans ht.2
    rw [pathZ_eqOn hr T ⟨hs.1, hsT⟩]
    simp only [burst, ite_eq_left hsT]
    ring

/-- The cost of the rule on the burst of length `T` is at least `∫₀ᵀ (t - Y t) dt + Y T`. -/
private lemma integral_add_pathY_le_cost (hr : Causal r)
    (hF : ∀ T, 0 ≤ T → Feasible ν (burst ν T) (r (burst ν T))) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, (t - pathY ν r t)) + pathY ν r T ≤ cost ν (burst ν T) (r (burst ν T)) := by
  have hFT := hF T hT
  have h1 : ∫ t in Icc 0 T, queue ν (burst ν T) (r (burst ν T)) t ≤
      ∫ t in Ici 0, queue ν (burst ν T) (r (burst ν T)) t :=
    setIntegral_mono_set hFT.int_queue ((ae_restrict_iff' measurableSet_Ici).mpr
      (ae_of_all _ fun _ ht => queue_nonneg_burst hFT ht))
      (ae_of_all _ fun _ hx => Icc_subset_Ici_self hx)
  have h2 : ∫ t in Icc 0 T, r (burst ν T) t ≤ ∫ t in Ici 0, r (burst ν T) t :=
    setIntegral_mono_set hFT.int_detour (ae_of_all _ hFT.nonneg)
      (ae_of_all _ fun _ hx => Icc_subset_Ici_self hx)
  have h3 : ∫ t in Icc 0 T, r (burst ν T) t = pathY ν r T := by
    rw [integral_Icc_eq_integral_Ioc, pathY, intervalIntegral.integral_of_le hT]
    exact setIntegral_congr_fun measurableSet_Ioc (pathZ_eqOn hr T).symm
  have h4 : ∫ t in (0 : ℝ)..T, (t - pathY ν r t) ≤
      ∫ t in Icc 0 T, queue ν (burst ν T) (r (burst ν T)) t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    exact intervalIntegral.integral_mono_on hT
      ((continuous_id'.sub (continuous_pathY hr hF)).intervalIntegrable _ _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (hFT.int_queue.mono_set Icc_subset_Ici_self)) fun _ => sub_pathY_le_queue hr hF
  unfold cost
  linarith

end Path

/-! ### The lower bound -/

private lemma witCost_of_le_one {ν T : ℝ} (hν : 1 < ν) (hT : T ≤ 1) :
    witCost ν T = ν / (ν - 1) * (T ^ 2 / 2) := by
  have hne : ν - 1 ≠ 0 := by linarith
  rw [witCost, min_eq_left hT]
  field_simp
  ring

private lemma witCost_le_of_one_le {ν T : ℝ} (hν : 1 < ν) (hT : 1 ≤ T) :
    witCost ν T ≤ ν / (ν - 1) * (T - 1 / 2) := by
  have hne : ν - 1 ≠ 0 := by linarith
  have h1 : 0 ≤ (T - 1) / (ν - 1) := div_nonneg (by linarith) (by linarith)
  have h2 : ν / (ν - 1) * (T - 1 / 2) = witCost ν T + (T - 1) / (ν - 1) := by
    rw [witCost, min_eq_right hT]
    field_simp
    ring
  linarith

/-- A continuous nondecreasing path `Y ≥ 0` with
`∫₀ᵀ (t - Y t) dt + Y T ≤ c · opt` on every burst forces `c ≥ (1 - 1/ν) e/(e - 1)`. -/
private theorem lower_core {ν c : ℝ} (hν : 1 < ν) {Y : ℝ → ℝ} (hYc : Continuous Y)
    (hY0 : 0 ≤ Y 0) (hY : Monotone Y)
    (hineq : ∀ T, 0 ≤ T → (∫ t in (0 : ℝ)..T, (t - Y t)) + Y T ≤ c * opt ν (burst ν T)) :
    (1 - 1 / ν) * (exp 1 / (exp 1 - 1)) ≤ c := by
  have hν0 : 0 < ν - 1 := by linarith
  have hX : Continuous fun t => t - Y t := continuous_id'.sub hYc
  have hG : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, (t - Y t) ≤ T ^ 2 / 2 := by
    intro T hT
    have h1 : ∫ t in (0 : ℝ)..T, (t - Y t) ≤ ∫ t in (0 : ℝ)..T, t :=
      intervalIntegral.integral_mono_on hT (hX.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _) fun t ht => sub_le_self t (hY0.trans (hY ht.1))
    rw [integral_id] at h1
    linarith
  have hc0 : 0 ≤ c := by
    have h1 : ∫ t in (0 : ℝ)..1, (t - Y 1) ≤ ∫ t in (0 : ℝ)..1, (t - Y t) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_id'.sub continuous_const).intervalIntegrable _ _)
        (hX.intervalIntegrable _ _) fun t ht => sub_le_sub_left (hY ht.2) t
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul] at h1
    by_contra! hneg
    linarith [hineq 1 zero_le_one, mul_nonpos_of_nonpos_of_nonneg hneg.le (opt_nonneg ν 1)]
  have hupper : ∀ T, 0 ≤ T → (∫ t in (0 : ℝ)..T, (t - Y t)) + Y T ≤ c * witCost ν T := fun T hT =>
    (hineq T hT).trans (mul_le_mul_of_nonneg_left (opt_le_witCost hν hT) hc0)
  have h := exp_div_le_of_head_tail (c := c * (ν / (ν - 1)))
    (g := fun T => ∫ t in (0 : ℝ)..T, (t - Y t)) (g' := fun T => T - Y T)
    (mul_nonneg hc0 (div_nonneg (by linarith) hν0.le)) intervalIntegral.integral_same
    (fun T => (hX.integral_hasStrictDerivAt 0 T).hasDerivAt) hG
    (fun T hT => by
      have h1 := hupper T hT.1
      rw [witCost_of_le_one hν hT.2] at h1
      linarith)
    (fun T hT => by
      have h1 := hupper T (by linarith)
      have h2 := mul_le_mul_of_nonneg_left (witCost_le_of_one_le hν hT) hc0
      linarith)
  have hρ : 1 / ν ≤ 1 := (div_le_one (by linarith)).mpr hν.le
  refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hρ)).trans_eq ?_
  have hne : ν ≠ 0 := by linarith
  field_simp

/-- Every online rule with competitive ratio `c` on the bursts has
`c ≥ (1 - ρ) e/(e - 1)`, where `ρ = 1/ν`. -/
theorem le_of_competitiveOnBursts {ν : ℝ} (hν : 1 < ν) (rule : (ℝ → ℝ) → ℝ → ℝ)
    (hcausal : Causal rule) (c : ℝ) (hc : CompetitiveOnBursts ν c rule) :
    (1 - 1 / ν) * (exp 1 / (exp 1 - 1)) ≤ c :=
  have hF := fun T hT => (hc T hT).1
  lower_core hν (continuous_pathY hcausal hF) pathY_zero.ge (pathY_mono hν hcausal hF) fun T hT =>
    (integral_add_pathY_le_cost hcausal hF hT).trans (hc T hT).2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of a family of continuous paths with a common linear bound is continuous. -/
private lemma continuous_integral_of_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ → Ω → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ t, Measurable (u t)) (hc : ∀ ω, Continuous fun t => u t ω)
    (hb : ∀ t ω, ‖u t ω‖ ≤ C * |t|) : Continuous fun t => ∫ ω, u t ω ∂P := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine continuousAt_of_dominated (bound := fun _ => C * (|x| + 1))
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) ?_ (integrable_const _)
    (ae_of_all _ fun ω => (hc ω).continuousAt)
  refine eventually_of_mem (Metric.ball_mem_nhds x one_pos) fun t ht => ae_of_all _ fun ω => ?_
  refine (hb t ω).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Metric.mem_ball, Real.dist_eq] at ht
  linarith [abs_sub_abs_le_abs_sub t x]

/-- Paths that are continuous in time and measurable in the seed, with a common linear bound, are
integrable over a bounded time and the seed. -/
private lemma integrable_uncurry_of_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ → Ω → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ t, Measurable (u t)) (hc : ∀ ω, Continuous fun t => u t ω)
    (hb : ∀ t ω, ‖u t ω‖ ≤ C * |t|) (T : ℝ) :
    Integrable (Function.uncurry u) ((volume.restrict (uIoc 0 T)).prod P) := by
  have hu : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  have : IsFiniteMeasure (volume.restrict (uIoc 0 T)) := by
    rw [uIoc]
    infer_instance
  refine .of_bound hu.aestronglyMeasurable (C * |T|) ?_
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hu.norm measurable_const)]
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht => ae_of_all _ fun ω => ?_)
  refine (hb t ω).trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)

/-- A randomized online rule with expected competitive ratio `c` on
the bursts has `c ≥ (1 - ρ) e/(e - 1)`, where `ρ = 1/ν`. -/
theorem le_of_competitive_random {ν : ℝ} (hν : 1 < ν) (P : Measure Ω) [IsProbabilityMeasure P]
    (rule : Ω → (ℝ → ℝ) → ℝ → ℝ) (hcausal : ∀ ω, Causal (rule ω))
    (hmeas : Measurable fun p : Ω × ℝ => rule p.1 (burstInf ν) p.2) (c : ℝ)
    (hc : ∀ T, 0 ≤ T → (∀ ω, Feasible ν (burst ν T) (rule ω (burst ν T))) ∧
      Integrable (fun ω => cost ν (burst ν T) (rule ω (burst ν T))) P ∧
      ∫ ω, cost ν (burst ν T) (rule ω (burst ν T)) ∂P ≤ c * opt ν (burst ν T)) :
    (1 - 1 / ν) * (exp 1 / (exp 1 - 1)) ≤ c := by
  have hF := fun ω T hT => (hc T hT).1 ω
  have hν0 : 0 ≤ ν + 1 := by linarith
  have hZm : Measurable fun p : Ω × ℝ => pathZ ν (rule p.1) p.2 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) hmeas measurable_const
  have hm : ∀ t, Measurable fun ω => pathY ν (rule ω) t := fun t =>
    (hZm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 t))).measurable.sub
      (hZm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc t 0))).measurable
  have hb : ∀ t ω, ‖pathY ν (rule ω) t‖ ≤ (ν + 1) * |t| := by
    intro t ω
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ν + 1)
      (f := pathZ ν (rule ω)) fun s _ => by
        have hs := pathZ_mem hν (hcausal ω) (hF ω) s
        rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact hs.2
    simpa [pathY] using h
  have hint : ∀ t, Integrable (fun ω => pathY ν (rule ω) t) P := fun t =>
    .of_bound (hm t).aestronglyMeasurable ((ν + 1) * |t|) (ae_of_all _ (hb t))
  have hcont : ∀ ω, Continuous (pathY ν (rule ω)) := fun ω => continuous_pathY (hcausal ω) (hF ω)
  have hY := continuous_integral_of_le (P := P) hν0 hm hcont hb
  refine lower_core hν hY (integral_nonneg fun ω => pathY_zero.ge)
    (fun t T htT => integral_mono (hint t) (hint T) fun ω =>
      pathY_mono hν (hcausal ω) (hF ω) htT) fun T hT => le_trans ?_ (hc T hT).2.2
  have hprod := integrable_uncurry_of_le (P := P) hν0 hm hcont hb T
  have hI : Integrable (fun ω => ∫ t in (0 : ℝ)..T, pathY ν (rule ω) t) P := by
    simpa only [intervalIntegral.integral_of_le hT, uIoc_of_le hT, Function.uncurry_apply_pair]
      using hprod.integral_prod_right
  have hsub {y : ℝ → ℝ} (hy : Continuous y) :
      ∫ t in (0 : ℝ)..T, (t - y t) = T ^ 2 / 2 - ∫ t in (0 : ℝ)..T, y t := by
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (hy.intervalIntegrable _ _), integral_id]
    ring
  have h := integral_mono (((integrable_const (T ^ 2 / 2)).sub hI).add (hint T)) (hc T hT).2.1
    fun ω => by
      have h1 := integral_add_pathY_le_cost (hcausal ω) (hF ω) hT
      rwa [hsub (hcont ω)] at h1
  rw [MeasureTheory.integral_add' ((integrable_const _).sub hI) (hint T),
    MeasureTheory.integral_sub' (integrable_const _) hI,
    MeasureTheory.integral_const, probReal_univ, one_smul] at h
  rwa [hsub hY, intervalIntegral_integral_swap hprod]

/-- The hypotheses of `le_of_competitive_random` can hold: the threshold rule, with a trivial
seed. -/
theorem competitive_thr_random {ν : ℝ} (hν : 1 < ν) :
    (∀ _ : Unit, Causal (thr ν)) ∧ Measurable (fun p : Unit × ℝ => thr ν (burstInf ν) p.2) ∧
      ∀ T, 0 ≤ T → (∀ _ : Unit, Feasible ν (burst ν T) (thr ν (burst ν T))) ∧
        Integrable (fun _ : Unit => cost ν (burst ν T) (thr ν (burst ν T))) (Measure.dirac ()) ∧
        ∫ _ : Unit, cost ν (burst ν T) (thr ν (burst ν T)) ∂(Measure.dirac ()) ≤
          (16 + 4 / (ν - 1)) * opt ν (burst ν T) := by
  refine ⟨fun _ => causal_thr ν, ?_, fun T hT => ?_⟩
  · simp only [thr, burstInf, show ν < ν + 1 by linarith, and_true]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
      measurable_const
  · obtain ⟨hF, hc⟩ := competitive_thr hν T hT
    refine ⟨fun _ => hF, integrable_const _, ?_⟩
    rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    exact hc

end

end Cslib.DataStructure.Online.TwoLinkRouting
