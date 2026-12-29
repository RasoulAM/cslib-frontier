/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Online routing over two links: the model

Traffic arrives at rate `u t` and is split between two links. The fast link has capacity `ν` and a
point queue at its entrance. The slow link has no queue and costs one unit per unit of flow. A
routing sends the rate `y t` with `0 ≤ y t ≤ u t` to the slow link. Its cost is the integral of the
queue plus the integral of `y`, over all times `t ≥ 0`. The queue is the net inflow into the fast
link, reflected at zero.

An online rule maps inflows to routings and is **causal**: inflows that agree up to time `t` get
routings that agree up to time `t`. The test inflows are the bursts `burst ν T`, with rate `ν + 1`
up to time `T` and rate `1` afterwards. The rule does not know `T`. As in continuous ski rental
([KarlinManasseMcGeochOwicki1994]), waiting is cheap if the burst ends soon and expensive if not.

This file also gives a causal rule with a finite competitive ratio on all bursts, so
`CompetitiveOnBursts` can hold. The model and the results are original to this development.

## Main definitions

* `Cslib.DataStructure.Online.TwoLinkRouting.netIn`,
  `Cslib.DataStructure.Online.TwoLinkRouting.queue`: net inflow and queue of the fast link.
* `Cslib.DataStructure.Online.TwoLinkRouting.Feasible`,
  `Cslib.DataStructure.Online.TwoLinkRouting.cost`: routings with finite cost.
* `Cslib.DataStructure.Online.TwoLinkRouting.opt`: the infimum of the cost over all feasible
  routings of an inflow.
* `Cslib.DataStructure.Online.TwoLinkRouting.Causal`: online rules.
* `Cslib.DataStructure.Online.TwoLinkRouting.burst`: the inflow of a burst of length `T`.
* `Cslib.DataStructure.Online.TwoLinkRouting.CompetitiveOnBursts`: competitive ratio `c` on all
  bursts.
* `Cslib.DataStructure.Online.TwoLinkRouting.thr`: the rule that lets the excess wait up to time `1`
  and then sends it to the slow link.

## Main results

* `Cslib.DataStructure.Online.TwoLinkRouting.opt_le_witCost`: an upper bound on the optimum of every
  burst.
* `Cslib.DataStructure.Online.TwoLinkRouting.competitive_thr`: the rule `thr` has the ratio
  `16 + 4 / (ν - 1)` on bursts.

## References

* [KarlinManasseMcGeochOwicki1994]
-/

public section

namespace Cslib.DataStructure.Online.TwoLinkRouting

open Real MeasureTheory Set intervalIntegral

noncomputable section

/-- Inflow of the burst of length `T`. -/
@[expose] def burst (ν T t : ℝ) : ℝ := if t ≤ T then ν + 1 else 1

/-- Net inflow into link 1 up to time `t`. -/
@[expose] def netIn (ν : ℝ) (u y : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (u s - y s - ν)

/-- Point queue of link 1: the reflection of the net inflow at zero. -/
@[expose] def queue (ν : ℝ) (u y : ℝ → ℝ) (t : ℝ) : ℝ :=
  netIn ν u y t - min 0 (sInf (netIn ν u y '' Icc 0 t))

/-- A feasible routing of the inflow `u`: a measurable rate `0 ≤ y ≤ u` on link 2 with finite cost.
-/
structure Feasible (ν : ℝ) (u y : ℝ → ℝ) : Prop where
  meas : Measurable y
  nonneg : ∀ t, 0 ≤ y t
  le_inflow : ∀ t, y t ≤ u t
  int_queue : IntegrableOn (queue ν u y) (Ici 0)
  int_detour : IntegrableOn y (Ici 0)

/-- Total excess travel time: waiting in the queue of link 1 plus the detour on link 2. -/
@[expose] def cost (ν : ℝ) (u y : ℝ → ℝ) : ℝ := (∫ t in Ici 0, queue ν u y t) + ∫ t in Ici 0, y t

/-- Clairvoyant optimum. -/
@[expose] def opt (ν : ℝ) (u : ℝ → ℝ) : ℝ := sInf (cost ν u '' {y | Feasible ν u y})

/-- Online rule: inflows that agree up to time `t` get routings that agree up to time `t`. -/
@[expose] def Causal (rule : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ u₁ u₂ : ℝ → ℝ, ∀ t, (∀ s ≤ t, u₁ s = u₂ s) → ∀ s ≤ t, rule u₁ s = rule u₂ s

/-- Competitive ratio `c` on all bursts. -/
@[expose] def CompetitiveOnBursts (ν c : ℝ) (rule : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ T, 0 ≤ T → Feasible ν (burst ν T) (rule (burst ν T)) ∧
    cost ν (burst ν T) (rule (burst ν T)) ≤ c * opt ν (burst ν T)

/-! ### Queue facts -/

/-- The queue is at least the net inflow. -/
lemma netIn_le_queue (ν : ℝ) (u y : ℝ → ℝ) (t : ℝ) : netIn ν u y t ≤ queue ν u y t := by
  unfold queue; linarith [min_le_left (0 : ℝ) (sInf (netIn ν u y '' Icc 0 t))]

private lemma continuousOn_netIn {ν : ℝ} {u y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntegrableOn (fun s => u s - y s - ν) (Icc 0 t)) :
    ContinuousOn (netIn ν u y) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
    (f := fun s => u s - y s - ν) (by rwa [uIcc_of_le ht])
  rw [uIcc_of_le ht] at this
  exact this

private lemma queue_nonneg {ν : ℝ} {u y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntegrableOn (fun s => u s - y s - ν) (Icc 0 t)) : 0 ≤ queue ν u y t := by
  have hb : BddBelow (netIn ν u y '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_netIn ht hi)).bddBelow
  have h1 : sInf (netIn ν u y '' Icc 0 t) ≤ netIn ν u y t := csInf_le hb ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  unfold queue; linarith [min_le_right (0 : ℝ) (sInf (netIn ν u y '' Icc 0 t))]

private lemma measurable_burst (ν T : ℝ) : Measurable (burst ν T) := by
  unfold burst; exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma abs_burst_le (ν T s : ℝ) : |burst ν T s| ≤ |ν| + 1 := by
  unfold burst; split_ifs
  · exact abs_le.mpr ⟨by linarith [neg_abs_le ν], by linarith [le_abs_self ν]⟩
  · rw [abs_one]; linarith [abs_nonneg ν]

private lemma integrableOn_burst (ν T a b : ℝ) : IntegrableOn (burst ν T) (Icc a b) :=
  Measure.integrableOn_of_bounded (M := |ν| + 1) measure_Icc_lt_top.ne
    (measurable_burst ν T).aestronglyMeasurable
    (ae_of_all _ fun s => (Real.norm_eq_abs _).trans_le (abs_burst_le ν T s))

private lemma integrand_integrableOn {ν T : ℝ} {y : ℝ → ℝ} (hF : Feasible ν (burst ν T) y) (t : ℝ) :
    IntegrableOn (fun s => burst ν T s - y s - ν) (Icc 0 t) :=
  ((integrableOn_burst ν T 0 t).sub (hF.int_detour.mono_set Icc_subset_Ici_self)).sub
    (integrableOn_const (s := Icc 0 t) (C := ν) (μ := volume) measure_Icc_lt_top.ne)

/-- The queue of a feasible routing of a burst is nonnegative. -/
lemma queue_nonneg_burst {ν T : ℝ} {y : ℝ → ℝ} (hF : Feasible ν (burst ν T) y) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ queue ν (burst ν T) y t :=
  queue_nonneg ht (integrand_integrableOn hF t)

private lemma cost_nonneg {ν T : ℝ} {y : ℝ → ℝ} (hF : Feasible ν (burst ν T) y) :
    0 ≤ cost ν (burst ν T) y :=
  add_nonneg (setIntegral_nonneg measurableSet_Ici fun _ ht => queue_nonneg_burst hF ht)
    (setIntegral_nonneg measurableSet_Ici fun t _ => hF.nonneg t)

/-- Reflected queue of a net inflow that is nonnegative up to `T` and falls afterwards. -/
private lemma queue_eq_max {ν : ℝ} {u y F : ℝ → ℝ} {T : ℝ}
    (hF : ∀ t, 0 ≤ t → netIn ν u y t = F t) (hF0 : F 0 = 0)
    (hnn : ∀ s, 0 ≤ s → s ≤ T → 0 ≤ F s) (hanti : ∀ s t, T < s → s ≤ t → F t ≤ F s)
    {t : ℝ} (ht : 0 ≤ t) : queue ν u y t = max 0 (F t) := by
  have himg : netIn ν u y '' Icc 0 t = F '' Icc 0 t := image_congr fun s hs => hF s hs.1
  have hinf : sInf (F '' Icc 0 t) = min 0 (F t) := by
    apply IsLeast.csInf_eq
    constructor
    · rcases le_total 0 (F t) with h | h
      · rw [min_eq_left h]; exact ⟨0, ⟨le_rfl, ht⟩, hF0⟩
      · rw [min_eq_right h]; exact ⟨t, ⟨ht, le_rfl⟩, rfl⟩
    · rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
      by_cases hsT : s ≤ T
      · exact le_trans (min_le_left _ _) (hnn s hs0 hsT)
      · push Not at hsT
        exact le_trans (min_le_right _ _) (hanti s t hsT hst)
  unfold queue
  rw [himg, hinf, hF t ht]
  rcases le_total 0 (F t) with h | h
  · rw [min_eq_left h, max_eq_right h]; simp
  · rw [min_eq_right h, min_eq_right h, max_eq_left h]; ring

/-! ### Routings that use link 2 in one time window -/

/-- Routing that sends the excess of a burst to link 2 during `(p, q]`. -/
private def win (p q s : ℝ) : ℝ := if p < s ∧ s ≤ q then 1 else 0

private lemma win_eq (p q : ℝ) : win p q = (Ioc p q).indicator fun _ => (1 : ℝ) := by
  funext s; simp only [win, indicator_apply, mem_Ioc]

private lemma integrable_win (p q : ℝ) : Integrable (win p q) := by
  rw [win_eq, integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const measure_Ioc_lt_top.ne

private lemma integral_win {p q t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, win p q s = max (min t q - p) 0 := by
  rw [intervalIntegral.integral_of_le ht, win_eq, setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc, sup_eq_right.mpr hp, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul,
    mul_one]

private lemma integral_Ici_win {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫ s in Ici 0, win p q s = q - p := by
  have hsub : Ioc p q ⊆ Ici 0 := fun s hs => hp.trans hs.1.le
  rw [win_eq, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub, setIntegral_const,
    Real.volume_real_Ioc_of_le hpq, smul_eq_mul, mul_one]

/-- Net inflow for the routing `win p q`, in closed form. -/
private def winX (ν T p q t : ℝ) : ℝ := t - max (min t q - p) 0 - ν * max 0 (t - T)

private lemma netIn_win {ν T p q t : ℝ} (hT : 0 ≤ T) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    netIn ν (burst ν T) (win p q) t = winX ν T p q t := by
  have hi : ∀ a b, IntervalIntegrable (win a b) volume 0 t := fun a b =>
    (integrable_win a b).intervalIntegrable
  have hb : ∫ s in (0 : ℝ)..t, (burst ν T s - win p q s - ν) =
      ∫ s in (0 : ℝ)..t, ((1 - ν) + ν * win 0 T s - win p q s) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le ht] at hs
    by_cases h : s ≤ T
    · simp only [burst, win, h, hs.1, and_self, ↓reduceIte]; ring
    · simp only [burst, win, h, and_false, ↓reduceIte]; ring
  unfold netIn winX
  rw [hb, intervalIntegral.integral_sub (f := fun s => (1 - ν) + ν * win 0 T s) (g := win p q)
      (intervalIntegrable_const.add ((hi 0 T).const_mul ν)) (hi p q),
    intervalIntegral.integral_add (f := fun _ => 1 - ν) (g := fun s => ν * win 0 T s)
      intervalIntegrable_const ((hi 0 T).const_mul ν),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_win le_rfl ht,
    integral_win hp ht, smul_eq_mul]
  simp only [sub_zero]
  rcases le_total t T with h | h
  · rw [min_eq_left h, max_eq_left ht, max_eq_left (by linarith : t - T ≤ 0)]; ring
  · rw [min_eq_right h, max_eq_left hT, max_eq_right (by linarith : 0 ≤ t - T)]; ring

private lemma winX_nonneg {ν T p q s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hsT : s ≤ T) :
    0 ≤ winX ν T p q s := by
  have h : max (min s q - p) 0 ≤ s := max_le (by linarith [min_le_left s q]) hs
  unfold winX
  rw [max_eq_left (by linarith : s - T ≤ 0), mul_zero]
  linarith

private lemma winX_of_ge {ν T p q s : ℝ} (hpq : p ≤ q) (hqT : q ≤ T) (hs : T ≤ s) :
    winX ν T p q s = T - (q - p) - (ν - 1) * (s - T) := by
  unfold winX
  rw [min_eq_right (hqT.trans hs), max_eq_left (by linarith : 0 ≤ q - p),
    max_eq_right (by linarith : 0 ≤ s - T)]
  ring

private lemma queue_win {ν T p q t : ℝ} (hν : 1 < ν) (hp : 0 ≤ p) (hpq : p ≤ q) (hqT : q ≤ T)
    (ht : 0 ≤ t) : queue ν (burst ν T) (win p q) t = max 0 (winX ν T p q t) := by
  have hT : 0 ≤ T := hp.trans (hpq.trans hqT)
  refine queue_eq_max (T := T) (fun s hs => netIn_win hT hp hs) ?_
    (fun s hs hsT => winX_nonneg hp hs hsT) (fun s r hs hsr => ?_) ht
  · unfold winX
    rw [max_eq_right (by linarith [min_le_left (0 : ℝ) q] : min 0 q - p ≤ 0),
      max_eq_left (by linarith : 0 - T ≤ 0)]
    ring
  · rw [winX_of_ge hpq hqT hs.le, winX_of_ge hpq hqT (hs.le.trans hsr)]
    nlinarith

private lemma integral_eq_of_linear {g : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, g t = α + β * t) :
    ∫ t in a..b, g t = (b - a) * (α + β * (a + b) / 2) := by
  rw [intervalIntegral.integral_congr (g := fun t => α + β * t)
      fun t ht => h t (by rwa [uIcc_of_le hab] at ht),
    intervalIntegral.integral_add (f := fun _ => α) (g := fun t => β * t) intervalIntegrable_const
      ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- The queue for the routing `win p q` up to time `T + d`, when it is empty again. -/
private lemma integral_queue_win {ν T p q d : ℝ} (hν : 1 < ν) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hqT : q ≤ T) (hd0 : 0 ≤ d) (hd : (ν - 1) * d = T - (q - p)) :
    ∫ t in (0 : ℝ)..(T + d), max 0 (winX ν T p q t) =
      p * (q - p) + (T - (q - p)) ^ 2 / 2 + (T - (q - p)) * d / 2 := by
  have hT : 0 ≤ T := hp.trans (hpq.trans hqT)
  have hc : Continuous fun t => max 0 (winX ν T p q t) := by unfold winX; fun_prop
  have hi : ∀ a b, IntervalIntegrable (fun t => max 0 (winX ν T p q t)) volume a b := fun a b =>
    hc.intervalIntegrable a b
  have hX : ∀ t, 0 ≤ t → t ≤ T → max 0 (winX ν T p q t) = t - max (min t q - p) 0 :=
    fun t h0 h1 => by
      rw [max_eq_right (winX_nonneg hp h0 h1)]
      unfold winX
      rw [max_eq_left (by linarith : t - T ≤ 0)]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T + d)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 q) (hi q T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 p) (hi p q),
    integral_eq_of_linear (a := 0) (b := p) (α := 0) (β := 1) hp fun t ht => ?_,
    integral_eq_of_linear (a := p) (b := q) (α := p) (β := 0) hpq fun t ht => ?_,
    integral_eq_of_linear (a := q) (b := T) (α := -(q - p)) (β := 1) hqT fun t ht => ?_,
    integral_eq_of_linear (a := T) (b := T + d) (α := T - (q - p) + (ν - 1) * T) (β := -(ν - 1))
      (by linarith) fun t ht => ?_]
  · linear_combination (-(d / 2)) * hd
  · rw [winX_of_ge hpq hqT ht.1, max_eq_right (by nlinarith [ht.2])]; ring
  · rw [hX t (by linarith [ht.1]) ht.2, min_eq_right ht.1,
      max_eq_left (by linarith : 0 ≤ q - p)]; ring
  · rw [hX t (hp.trans ht.1) (ht.2.trans hqT), min_eq_left ht.2,
      max_eq_left (by linarith [ht.1] : 0 ≤ t - p)]; ring
  · rw [hX t ht.1 (by linarith [ht.2]),
      max_eq_right (by linarith [min_le_left t q, ht.2] : min t q - p ≤ 0)]; ring

private lemma feasible_cost_win {ν T p q : ℝ} (hν : 1 < ν) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hqT : q ≤ T) : Feasible ν (burst ν T) (win p q) ∧ cost ν (burst ν T) (win p q) =
      (p + 1) * (q - p) + (T - (q - p)) ^ 2 / 2 + (T - (q - p)) ^ 2 / (2 * (ν - 1)) := by
  have hν0 : 0 < ν - 1 := by linarith
  have hL : 0 ≤ T - (q - p) := by linarith
  obtain ⟨d, hd0, hd⟩ : ∃ d, 0 ≤ d ∧ (ν - 1) * d = T - (q - p) :=
    ⟨(T - (q - p)) / (ν - 1), div_nonneg hL hν0.le, mul_div_cancel₀ _ hν0.ne'⟩
  have hTd : 0 ≤ T + d := by linarith
  have hqg : EqOn (queue ν (burst ν T) (win p q)) (fun t => max 0 (winX ν T p q t)) (Ici 0) :=
    fun t ht => queue_win hν hp hpq hqT ht
  have h0 : ∀ t ∈ Ici (0 : ℝ) \ Icc 0 (T + d), max 0 (winX ν T p q t) = 0 := fun t ht => by
    have htd : T + d < t := by
      by_contra h; exact ht.2 ⟨ht.1, not_lt.mp h⟩
    rw [winX_of_ge hpq hqT (by linarith)]
    exact max_eq_left (by nlinarith)
  have hc : Continuous fun t => max 0 (winX ν T p q t) := by unfold winX; fun_prop
  have hint : IntegrableOn (fun t => max 0 (winX ν T p q t)) (Ici 0) :=
    hc.integrableOn_Icc.of_forall_sdiff_eq_zero measurableSet_Ici h0
  have hmeas : Measurable (win p q) := by
    rw [win_eq]; exact measurable_const.indicator measurableSet_Ioc
  refine ⟨⟨hmeas, fun t => by unfold win; split_ifs <;> norm_num, fun t => ?_,
    hint.congr_fun hqg.symm measurableSet_Ici, (integrable_win p q).integrableOn⟩, ?_⟩
  · unfold win burst; split_ifs <;> linarith
  · unfold cost
    rw [setIntegral_congr_fun measurableSet_Ici hqg,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self h0,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTd,
      integral_queue_win hν hp hpq hqT hd0 hd, integral_Ici_win hp hpq, ← hd]
    field_simp
    ring

/-! ### The offline witness -/

/-- Offline routing for the burst of length `T`: the excess goes to link 2 until `T - min T 1` and
is queued afterwards. -/
private def wit (T : ℝ) : ℝ → ℝ := win 0 (T - min T 1)

/-- Cost of the witness. -/
@[expose] def witCost (ν T : ℝ) : ℝ :=
  (T - min T 1) + (min T 1) ^ 2 / 2 + (min T 1) ^ 2 / (2 * (ν - 1))

private lemma wit_feasible_cost {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) :
    Feasible ν (burst ν T) (wit T) ∧ cost ν (burst ν T) (wit T) = witCost ν T := by
  have h := feasible_cost_win (T := T) hν le_rfl (sub_nonneg.mpr (min_le_left T 1))
    (by linarith [le_min hT zero_le_one])
  refine ⟨h.1, h.2.trans ?_⟩
  unfold witCost; ring

/-- The optimum of a burst costs at most as much as the offline routing with cost `witCost`. -/
lemma opt_le_witCost {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) : opt ν (burst ν T) ≤ witCost ν T := by
  obtain ⟨hF, hc⟩ := wit_feasible_cost hν hT
  rw [← hc]
  exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact cost_nonneg hy⟩ ⟨wit T, hF, rfl⟩

/-- The optimum of a burst is nonnegative. -/
lemma opt_nonneg (ν T : ℝ) : 0 ≤ opt ν (burst ν T) :=
  Real.sInf_nonneg (by rintro _ ⟨y, hy, rfl⟩; exact cost_nonneg hy)

/-! ### A lower bound on the optimum -/

/-- Every feasible routing of the burst of length `T` costs at least `3T²/8 - T Y/2 + Y` and at
least `Y`, where `Y` is its flow on link 2 up to time `T`. -/
private lemma cost_ge {ν T : ℝ} (hT : 0 ≤ T) {y : ℝ → ℝ} (hF : Feasible ν (burst ν T) y) :
    3 * T ^ 2 / 8 - T * (∫ s in (0 : ℝ)..T, y s) / 2 + (∫ s in (0 : ℝ)..T, y s) ≤ cost ν (burst ν
        T) y ∧
    (∫ s in (0 : ℝ)..T, y s) ≤ cost ν (burst ν T) y ∧ 0 ≤ ∫ s in (0 : ℝ)..T, y s := by
  set Yv := ∫ s in (0 : ℝ)..T, y s with hYv
  have hyi : ∀ t, 0 ≤ t → IntervalIntegrable y volume 0 t := fun t ht =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (hF.int_detour.mono_set Icc_subset_Ici_self)
  have hY0 : 0 ≤ Yv := intervalIntegral.integral_nonneg hT fun s _ => hF.nonneg s
  have hQnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ queue ν (burst ν T) y t := fun t ht => queue_nonneg_burst hF ht
  have hQ0 : 0 ≤ ∫ t in Ici 0, queue ν (burst ν T) y t := setIntegral_nonneg measurableSet_Ici hQnn
  have hdet : Yv ≤ ∫ t in Ici 0, y t := by
    have h := setIntegral_mono_set hF.int_detour (ae_of_all _ fun t => hF.nonneg t)
      (ae_of_all _ fun x (hx : x ∈ Icc 0 T) => (Icc_subset_Ici_self hx : x ∈ Ici 0))
    rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT] at h
  have hT2 : 0 ≤ T / 2 := by linarith
  have hQ : 3 * T ^ 2 / 8 - T * Yv / 2 ≤ ∫ t in Ici 0, queue ν (burst ν T) y t := by
    have h1 := setIntegral_mono_set hF.int_queue
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hQnn))
      (ae_of_all _ fun x (hx : x ∈ Icc (T / 2) T) => (show x ∈ Ici 0 from le_trans hT2 hx.1))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at h1
    have h2 : ∫ t in (T / 2)..T, (t - Yv) ≤ ∫ t in (T / 2)..T, queue ν (burst ν T) y t := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_id'.sub continuous_const).intervalIntegrable _ _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
          (hF.int_queue.mono_set fun x hx => le_trans hT2 hx.1)) fun t ht => ?_
      have ht0 : 0 ≤ t := le_trans hT2 ht.1
      refine le_trans ?_ (netIn_le_queue ν _ _ t)
      have hnet : netIn ν (burst ν T) y t = t - ∫ s in (0 : ℝ)..t, y s := by
        unfold netIn
        rw [intervalIntegral.integral_congr_ae (g := fun s => 1 - y s) (ae_of_all _ fun s hs => ?_)]
        · show ∫ s in (0 : ℝ)..t, (1 - y s) = _
          rw [intervalIntegral.integral_sub intervalIntegrable_const (hyi t ht0)]; simp
        · rw [uIoc_of_le ht0] at hs
          have hsT : s ≤ T := hs.2.trans ht.2
          simp only [burst, ite_eq_left hsT]; ring
      have hle : ∫ s in (0 : ℝ)..t, y s ≤ Yv := by
        have := intervalIntegral.integral_add_adjacent_intervals (hyi t ht0)
          ((hyi t ht0).symm.trans (hyi T hT))
        have h3 : 0 ≤ ∫ s in t..T, y s := intervalIntegral.integral_nonneg ht.2 fun s _
            => hF.nonneg s
        rw [hYv]; linarith
      rw [hnet]; linarith
    have h3 : ∫ t in (T / 2)..T, (t - Yv) = 3 * T ^ 2 / 8 - T * Yv / 2 := by
      rw [intervalIntegral.integral_sub
          (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  unfold cost
  exact ⟨by linarith, by linarith, hY0⟩

/-- Lower bound on the optimum of the burst of length `T`. -/
private def optLow (T : ℝ) : ℝ := if T ≤ 2 then 3 * T ^ 2 / 8 else T / 4

private lemma opt_ge {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) : optLow T ≤ opt ν (burst ν T) := by
  unfold opt
  refine le_csInf ⟨cost ν (burst ν T) (wit T), wit T, (wit_feasible_cost hν hT).1, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨h1, h2, h3⟩ := cost_ge hT hy
  set Yv := ∫ s in (0 : ℝ)..T, y s
  unfold optLow
  split_ifs with h
  · nlinarith [mul_nonneg h3 (by linarith : (0 : ℝ) ≤ 2 - T)]
  · push Not at h
    by_cases hY : T / 4 ≤ Yv
    · linarith
    · push Not at hY
      nlinarith [mul_le_mul_of_nonneg_left hY.le hT, mul_nonneg hT (by linarith : (0 : ℝ) ≤ T - 1)]

/-! ### The threshold rule -/

/-- Online rule: queue the excess up to time 1 and send it to link 2 afterwards. -/
@[expose] def thr (ν : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ := if 1 < s ∧ ν < u s then u s - ν else 0

/-- The threshold rule is an online rule. -/
lemma causal_thr (ν : ℝ) : Causal (thr ν) := by
  intro u₁ u₂ t h s hs
  simp only [thr, h s hs]

private lemma thr_burst {ν T : ℝ} (hν : 1 < ν) : thr ν (burst ν T) = win (min T 1) T := by
  funext s
  have h1 : ν < ν + 1 := by linarith
  have h2 : ¬ ν < 1 := not_lt.mpr hν.le
  by_cases h : s ≤ T
  · rcases le_total T 1 with hT | hT
    · simp [thr, win, min_eq_left hT, not_lt.mpr h, not_lt.mpr (h.trans hT)]
    · simp [thr, win, burst, h, h1, min_eq_right hT]
  · simp [thr, win, burst, h, h2]

/-- Cost of the threshold rule. -/
private def thrCost (ν T : ℝ) : ℝ :=
  (min T 1) ^ 2 / 2 + min T 1 * (T - min T 1) + (min T 1) ^ 2 / (2 * (ν - 1)) + (T - min T 1)

private lemma thr_feasible_cost {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) :
    Feasible ν (burst ν T) (thr ν (burst ν T)) ∧
      cost ν (burst ν T) (thr ν (burst ν T)) = thrCost ν T := by
  have h := feasible_cost_win (T := T) hν (le_min hT zero_le_one) (min_le_left T 1) le_rfl
  rw [thr_burst hν]
  refine ⟨h.1, h.2.trans ?_⟩
  unfold thrCost; ring

/-- The threshold rule has the competitive ratio `16 + 4 / (ν - 1)` on bursts. -/
lemma competitive_thr {ν : ℝ} (hν : 1 < ν) : CompetitiveOnBursts ν (16 + 4 / (ν - 1)) (thr ν) := by
  intro T hT
  obtain ⟨hF, hc⟩ := thr_feasible_cost hν hT
  refine ⟨hF, ?_⟩
  have hν0 : 0 < ν - 1 := by linarith
  set k := 1 / (ν - 1) with hk
  have hk0 : 0 < k := by positivity
  have hc4 : 16 + 4 / (ν - 1) = 16 + 4 * k := by rw [hk]; ring
  have hlow := opt_ge hν hT
  have hcpos : 0 ≤ 16 + 4 / (ν - 1) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hcpos)
  rw [hc, hc4]
  unfold thrCost optLow
  have hsq : ∀ x : ℝ, x ^ 2 / (2 * (ν - 1)) = x ^ 2 * k / 2 := fun x => by
    rw [hk]; field_simp
  rw [hsq]
  rcases le_total T 1 with h1 | h1
  · rw [min_eq_left h1, ite_eq_left (by linarith)]; nlinarith [sq_nonneg T, mul_nonneg hk0.le
      (sq_nonneg T)]
  · rw [min_eq_right h1]
    split_ifs with h2
    · nlinarith [mul_nonneg (mul_nonneg hk0.le (by linarith : (0 : ℝ) ≤ T - 1)) (by linarith :
        (0 : ℝ) ≤ T + 1)]
    · push Not at h2; nlinarith [mul_nonneg hk0.le (by linarith : (0 : ℝ) ≤ T - 1 / 2)]

/-- Some online rule has a finite competitive ratio on all bursts. -/
theorem exists_causal_competitiveOnBursts {ν : ℝ} (hν : 1 < ν) :
    ∃ c rule, Causal rule ∧ CompetitiveOnBursts ν c rule :=
  ⟨_, thr ν, causal_thr ν, competitive_thr hν⟩

end

end Cslib.DataStructure.Online.TwoLinkRouting
