/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.PMF.RealExpect
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Positive and Symmetric Triangular Discrimination on Discrete Distributions

This module develops positive triangular discrimination $\Lambda(\mu, \nu)$ and symmetric
triangular discrimination $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$ on discrete
probability mass functions (`PMF α`), under standard Lean axioms.

Given discrete probability distributions $\mu, \nu$ on $\alpha$, the positive triangular
discrimination is
$$\Lambda(\mu, \nu) = \sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}
  = \sum_x \frac{\max(0, \mu(x) - \nu(x))^2}{\mu(x) + \nu(x)},$$
and $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)
= \sum_x \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}$ is symmetric triangular discrimination
(also known as Le Cam's divergence / squared Le Cam distance; see [LeCam1973], [Tsybakov2009],
Section 2.4, and [SasonVerdu2016], §II-B).

Identifying `posTriangularDiscr` with a Csiszár `f`-divergence (`ofReal_posTriangularDiscr_eq_efDiv`
with generator `t ↦ max 0 (t - 1) ^ 2 / (t + 1)` and recession slope `1`, routing through
`CslibFrontier.Probability.FDivergence` after [Csiszar1967], [PolyanskiyWu2025], §7.1–§7.2) yields
joint convexity over arbitrary mixtures (`posTriangularDiscr_bind_mixture_le`), Markov-kernel and
deterministic data processing (`posTriangularDiscr_bind_le`, `posTriangularDiscr_map_le`), and
injective invariance (`posTriangularDiscr_map_of_injective`) without finiteness restrictions.
The asymmetric positive half `posTriangularDiscr` and the expectation-transfer inequality
$\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) M + 6\,\mathbb{E}_\nu[f]$
(`expect_le_posTriangularDiscr_mul_add_six_mul`) are library-native derivations.

## Main definitions

* `Cslib.Probability.PMF.posTriangularDiscr`: the positive triangular discrimination
  $\Lambda(\mu, \nu)$.
* `Cslib.Probability.PMF.triangularDiscr`: symmetric triangular discrimination
  $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$.

## Main results

* `Cslib.Probability.PMF.ofReal_posTriangularDiscr_eq_efDiv`: identification as a Csiszár
  `f`-divergence.
* `Cslib.Probability.PMF.dist_sq_div_two_le_posTriangularDiscr`,
  `Cslib.Probability.PMF.posTriangularDiscr_le_dist`,
  `Cslib.Probability.PMF.posTriangularDiscr_bounds`,
  `Cslib.Probability.PMF.tvDist_sq_div_eight_le_posTriangularDiscr`,
  `Cslib.Probability.PMF.posTriangularDiscr_le_tvDist_div_two`: two-sided total-variation
  sandwich bounds in terms of half-`L¹` `dist` and full-`L¹` `MeasureTheory.tvDist`.
* `Cslib.Probability.PMF.expect_le_posTriangularDiscr_mul_add_six_mul` and
  `Cslib.Probability.PMF.expect_le_posTriangularDiscr_mul_sup_add_six_mul`: expectation
  transfer inequality $\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) M + 6\,\mathbb{E}_\nu[f]$
  for nonnegative bounded functions $f$.
* `Cslib.Probability.PMF.posTriangularDiscr_bind_mixture_le`,
  `Cslib.Probability.PMF.posTriangularDiscr_bind_le`,
  `Cslib.Probability.PMF.posTriangularDiscr_map_le`,
  `Cslib.Probability.PMF.posTriangularDiscr_map_of_injective`: joint convexity over mixtures,
  Markov-kernel and deterministic data processing, and injective invariance on arbitrary types.

## References

* [L. Le Cam, *Convergence of Estimates Under Dimensionality Restrictions*][LeCam1973]
* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], Section 2.4
* [I. Csiszár, *Information-Type Measures of Difference of Probability Distributions and Indirect
  Observations*][Csiszar1967]
* [I. Sason, S. Verdú, *$f$-Divergence Inequalities*][SasonVerdu2016], §II-B
* [Y. Polyanskiy, Y. Wu, *Information Theory: From Coding to Learning*][PolyanskiyWu2025], §7.1–§7.2
-/

public section

open scoped BigOperators Cslib.Probability.PMF ENNReal

namespace Cslib.Probability.PMF

section Pointwise

private noncomputable def posDiscrTerm (u v : ℝ) : ℝ :=
  max 0 (u - v) ^ 2 / (u + v)

private lemma posDiscrTerm_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ posDiscrTerm u v :=
  div_nonneg (sq_nonneg _) (add_nonneg hu hv)

private lemma posDiscrTerm_le_max_sub {u v : ℝ} (hv : 0 ≤ v) :
    posDiscrTerm u v ≤ max 0 (u - v) := by
  rcases le_or_gt u v with h | h
  · simp [posDiscrTerm, max_eq_left (sub_nonpos.mpr h)]
  · rw [posDiscrTerm, max_eq_right (sub_nonneg.mpr h.le), sq, mul_div_assoc]
    exact mul_le_of_le_one_right (sub_nonneg.mpr h.le) <|
      (div_le_one (add_pos_of_pos_of_nonneg (hv.trans_lt h) hv)).mpr
        ((sub_le_self u hv).trans (le_add_of_nonneg_right hv))

private lemma posDiscrTerm_smul {c u v : ℝ} (hc : 0 ≤ c) :
    posDiscrTerm (c * u) (c * v) = c * posDiscrTerm u v := by
  unfold posDiscrTerm
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · rw [show max 0 (c * u - c * v) = c * max 0 (u - v) by
        simpa only [mul_zero, mul_sub] using (mul_max_of_nonneg 0 (u - v) hc).symm,
      ← mul_add, mul_pow, sq c, mul_assoc, mul_div_mul_left _ _ hcpos.ne', mul_div_assoc]

private lemma max_sub_eq_zero_of_add_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + v = 0) : max 0 (u - v) = 0 := by
  obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg_left hu hv).mp h
  simp

private lemma sum_sq_le_sum_div_mul_sum {ι : Type*} (s : Finset ι) (a d : ι → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hd : ∀ x ∈ s, 0 ≤ d x) (hz : ∀ x ∈ s, d x = 0 → a x = 0) :
    (∑ x ∈ s, a x) ^ 2 ≤ (∑ x ∈ s, a x ^ 2 / d x) * ∑ x ∈ s, d x := by
  have hrew (x : ι) (hx : x ∈ s) : a x = Real.sqrt (a x ^ 2 / d x) * Real.sqrt (d x) := by
    rcases (hd x hx).eq_or_lt with h0 | hpos
    · simp [← h0, hz x hx h0.symm]
    · rw [← Real.sqrt_mul (div_nonneg (sq_nonneg _) hpos.le),
        div_mul_cancel₀ _ hpos.ne', Real.sqrt_sq (ha x hx)]
  rw [Finset.sum_congr rfl hrew]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans_eq <| congrArg₂ (· * ·)
    (Finset.sum_congr rfl fun x hx => Real.sq_sqrt (div_nonneg (sq_nonneg _) (hd x hx)))
    (Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hd x hx))

private lemma posDiscrTerm_add_le {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) :
    posDiscrTerm (u₁ + u₂) (v₁ + v₂) ≤ posDiscrTerm u₁ v₁ + posDiscrTerm u₂ v₂ := by
  have hcs := sum_sq_le_sum_div_mul_sum (Finset.univ : Finset Bool)
    (fun b => cond b (max 0 (u₁ - v₁)) (max 0 (u₂ - v₂)))
    (fun b => cond b (u₁ + v₁) (u₂ + v₂))
    (fun b _ => by cases b <;> exact le_max_left _ _)
    (fun b _ => by cases b <;> exact add_nonneg ‹_› ‹_›)
    (fun b _ => by cases b <;> exact max_sub_eq_zero_of_add_eq_zero ‹_› ‹_›)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at hcs
  unfold posDiscrTerm
  rw [add_add_add_comm]
  rcases (add_nonneg (add_nonneg hu₁ hv₁) (add_nonneg hu₂ hv₂)).eq_or_lt with hd | hd
  · rw [← hd, div_zero]
    exact add_nonneg (posDiscrTerm_nonneg hu₁ hv₁) (posDiscrTerm_nonneg hu₂ hv₂)
  · refine (div_le_iff₀ hd).mpr <| (pow_le_pow_left₀ (le_max_left _ _) ?_ 2).trans hcs
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) <|
      (sub_add_sub_comm u₁ v₁ u₂ v₂).symm ▸ add_le_add (le_max_right _ _) (le_max_right _ _)

private lemma isFDivGen_posTriangularGen :
    IsFDivGen (fun t => max 0 (t - 1) ^ 2 / (t + 1)) 1 := by
  rw [← ENNReal.ofReal_one]
  refine IsFDivGen.of_sub_le zero_le_one ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    (fun _ ht => div_nonneg (sq_nonneg _) (add_nonneg ht zero_le_one)) fun _ h ht hh => ?_
  · simp only [smul_eq_mul]
    exact (show max 0 (a * x + b * y - 1) ^ 2 / (a * x + b * y + 1) =
        posDiscrTerm (a * x + b * y) (a * 1 + b * 1) by simp only [posDiscrTerm, mul_one, hab]) ▸
      (posDiscrTerm_add_le (mul_nonneg ha hx) (mul_nonneg ha zero_le_one)
        (mul_nonneg hb hy) (mul_nonneg hb zero_le_one)).trans_eq <| by
          rw [posDiscrTerm_smul ha, posDiscrTerm_smul hb]
          rfl
  · rw [one_mul]
    simpa only [posDiscrTerm, add_zero, sub_zero, max_eq_right hh] using
      (posDiscrTerm_add_le ht zero_le_one hh le_rfl).trans
        (add_le_add_right (posDiscrTerm_le_max_sub le_rfl) _)

private lemma le_posDiscrTerm_add_three_mul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ≤ posDiscrTerm u v + 3 * v := by
  have h3v : v ≤ 3 * v := le_mul_of_one_le_left hv (by exact_mod_cast (by decide : 1 ≤ 3))
  rcases le_or_gt u v with h | h
  · exact (h.trans h3v).trans (le_add_of_nonneg_left (posDiscrTerm_nonneg hu hv))
  · rw [← sub_le_iff_le_add, posDiscrTerm, max_eq_right (sub_nonneg.mpr h.le),
      le_div_iff₀ (add_pos_of_pos_of_nonneg (hv.trans_lt h) hv)]
    have h1 : u - 3 * v = (u - v) - 2 * v := by
      rw [show (3 : ℝ) = 1 + 2 by exact_mod_cast (rfl : 3 = 1 + 2), add_mul, one_mul,
        sub_add_eq_sub_sub]
    have h2 : u + v = (u - v) + 2 * v := by rw [two_mul, ← add_assoc, sub_add_cancel]
    rw [h1, h2, mul_comm, ← sq_sub_sq]
    exact sub_le_self _ (sq_nonneg _)

end Pointwise

section Definitions

variable {α β : Type*}

private lemma summable_max_sub (μ ν : PMF α) :
    Summable (fun x ↦ max 0 ((μ x).toReal - (ν x).toReal)) :=
  Summable.of_nonneg_of_le (fun _ ↦ le_max_left _ _)
    (fun _ ↦ max_le ENNReal.toReal_nonneg (sub_le_self _ ENNReal.toReal_nonneg))
    (summable_toReal μ)

private lemma summable_posDiscrTerm (μ ν : PMF α) :
    Summable (fun x ↦ posDiscrTerm (μ x).toReal (ν x).toReal) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ ↦ posDiscrTerm_le_max_sub ENNReal.toReal_nonneg)
    (summable_max_sub μ ν)

/-- Positive triangular discrimination
$\Lambda(\mu, \nu) = \sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}$
between two discrete probability mass functions. -/
@[expose] noncomputable def posTriangularDiscr (μ ν : PMF α) : ℝ :=
  ∑' x, max 0 ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal)

/-- Symmetric triangular discrimination $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$
between two discrete probability mass functions. -/
@[expose] noncomputable def triangularDiscr (μ ν : PMF α) : ℝ :=
  posTriangularDiscr μ ν + posTriangularDiscr ν μ

/-- Finite-sum formula for `posTriangularDiscr` on a `Fintype`. -/
theorem posTriangularDiscr_eq_sum [Fintype α] (μ ν : PMF α) :
    posTriangularDiscr μ ν =
      ∑ x, max 0 ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal) :=
  tsum_fintype _

/-- Filtered finite-sum formula matching the classical definition
$\sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}$. -/
theorem posTriangularDiscr_eq_sum_filter [Fintype α] (μ ν : PMF α) :
    posTriangularDiscr μ ν =
      ∑ x ∈ Finset.univ.filter (fun x ↦ (ν x).toReal < (μ x).toReal),
        ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal) := by
  rw [posTriangularDiscr_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
  · simp [max_eq_left (sub_nonpos.mpr (not_lt.mp h))]

/-- Positive triangular discrimination is nonnegative. -/
theorem posTriangularDiscr_nonneg (μ ν : PMF α) : 0 ≤ posTriangularDiscr μ ν :=
  tsum_nonneg fun _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `posTriangularDiscr μ μ = 0`. -/
@[simp]
theorem posTriangularDiscr_self (μ : PMF α) : posTriangularDiscr μ μ = 0 := by
  simp [posTriangularDiscr]

/-- Symmetric triangular discrimination is nonnegative. -/
theorem triangularDiscr_nonneg (μ ν : PMF α) : 0 ≤ triangularDiscr μ ν :=
  add_nonneg (posTriangularDiscr_nonneg μ ν) (posTriangularDiscr_nonneg ν μ)

/-- Symmetric triangular discrimination is symmetric. -/
theorem triangularDiscr_symm (μ ν : PMF α) : triangularDiscr μ ν = triangularDiscr ν μ :=
  add_comm _ _

/-- `triangularDiscr μ μ = 0`. -/
@[simp]
theorem triangularDiscr_self (μ : PMF α) : triangularDiscr μ μ = 0 := by
  simp [triangularDiscr]

/-! ### Identification as a Csiszár `f`-divergence -/

/-- Identification of positive triangular discrimination as a Csiszár `f`-divergence with
generator `t ↦ max 0 (t - 1) ^ 2 / (t + 1)` and recession slope `1`. -/
theorem ofReal_posTriangularDiscr_eq_efDiv (μ ν : PMF α) :
    ENNReal.ofReal (posTriangularDiscr μ ν) =
      efDiv (fun t => max 0 (t - 1) ^ 2 / (t + 1)) 1 μ ν := by
  change ENNReal.ofReal (∑' x, posDiscrTerm (μ x).toReal (ν x).toReal) = _
  rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ => posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (summable_posDiscrTerm μ ν),
    efDiv_eq_tsum]
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (ν x) 0 with hν | hν
  · simp only [posDiscrTerm, hν, ENNReal.toReal_zero, sub_zero, add_zero, efDivTerm_zero_right,
      one_mul, max_eq_right (ENNReal.toReal_nonneg (a := μ x))]
    rcases eq_or_ne (μ x) 0 with hμ | hμ
    · simp [hμ]
    · rw [sq, mul_div_cancel_right₀ _ (ENNReal.toReal_pos hμ (μ.apply_ne_top x)).ne',
        ENNReal.ofReal_toReal (μ.apply_ne_top x)]
  · have hνpos : 0 < (ν x).toReal := ENNReal.toReal_pos hν (ν.apply_ne_top x)
    rw [efDivTerm_of_ne_zero _ _ hν, ← ENNReal.ofReal_toReal (ν.apply_ne_top x),
      ← ENNReal.ofReal_mul hνpos.le, ENNReal.toReal_ofReal hνpos.le]
    exact congrArg ENNReal.ofReal <| by
      simpa only [posDiscrTerm, mul_div_cancel₀ _ hνpos.ne', mul_one] using
        posDiscrTerm_smul (u := (μ x).toReal / (ν x).toReal) (v := 1) hνpos.le

/-! ### Total-Variation Sandwich Bounds (`dist` and `tvDist`) -/

private lemma ofReal_tsum_max_sub_eq_tsum_tsub (μ ν : PMF α) :
    ENNReal.ofReal (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) = ∑' x, (μ x - ν x) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_left _ _) (summable_max_sub μ ν)]
  refine tsum_congr fun x => ?_
  rcases le_total (μ x) (ν x) with h | h
  · rw [tsub_eq_zero_of_le h,
      max_eq_left (sub_nonpos.mpr (ENNReal.toReal_mono (ν.apply_ne_top x) h)), ENNReal.ofReal_zero]
  · rw [max_eq_right (sub_nonneg.mpr (ENNReal.toReal_mono (μ.apply_ne_top x) h)),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top x),
      ENNReal.ofReal_toReal (ν.apply_ne_top x)]

private lemma posTriangularDiscr_le_tsum_max_sub (μ ν : PMF α) :
    posTriangularDiscr μ ν ≤ ∑' x, max 0 ((μ x).toReal - (ν x).toReal) :=
  Summable.tsum_le_tsum (fun _ ↦ posDiscrTerm_le_max_sub ENNReal.toReal_nonneg)
    (summable_posDiscrTerm μ ν) (summable_max_sub μ ν)

private lemma tsum_max_sub_sq_div_two_le_posTriangularDiscr (μ ν : PMF α) :
    (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) ^ 2 / 2 ≤ posTriangularDiscr μ ν := by
  have hfin (s : Finset α) :
      ∑ x ∈ s, max 0 ((μ x).toReal - (ν x).toReal) ≤ Real.sqrt (2 * posTriangularDiscr μ ν) :=
    Real.le_sqrt_of_sq_le <| (sum_sq_le_sum_div_mul_sum s
      (fun x => max 0 ((μ x).toReal - (ν x).toReal)) (fun x => (μ x).toReal + (ν x).toReal)
      (fun _ _ => le_max_left _ _)
      (fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ _ => max_sub_eq_zero_of_add_eq_zero ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans
      <| (mul_le_mul
        (Summable.sum_le_tsum s
          (fun _ _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (summable_posDiscrTerm μ ν))
        ((Summable.sum_le_tsum s (fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ((summable_toReal μ).add (summable_toReal ν))).trans_eq <| by
            rw [Summable.tsum_add (summable_toReal μ) (summable_toReal ν), tsum_toReal μ,
              tsum_toReal ν, one_add_one_eq_two])
        (Finset.sum_nonneg fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (posTriangularDiscr_nonneg μ ν)).trans_eq (mul_comm _ _)
  exact (div_le_iff₀ zero_lt_two).mpr <|
    (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ le_max_left _ _)
      (Summable.tsum_le_of_sum_le (summable_max_sub μ ν) hfin) 2).trans_eq <| by
        rw [Real.sq_sqrt (mul_nonneg zero_le_two (posTriangularDiscr_nonneg μ ν)), mul_comm]

private lemma tsum_max_sub_eq_dist [Fintype α] (μ ν : PMF α) :
    (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) = dist μ ν :=
  (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => le_max_left _ _) dist_nonneg).mp
    ((ofReal_tsum_max_sub_eq_tsum_tsub μ ν).trans (ofReal_dist μ ν).symm)

private lemma tsum_max_sub_eq_tvDist_div_two [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) =
      MeasureTheory.tvDist μ.toMeasure ν.toMeasure / 2 := by
  have hnn : 0 ≤ ∑' x, max 0 ((μ x).toReal - (ν x).toReal) := tsum_nonneg fun _ => le_max_left _ _
  rw [MeasureTheory.tvDist, etvDist_toMeasure, ← ofReal_tsum_max_sub_eq_tsum_tsub,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two hnn), mul_div_cancel_left₀ _ two_ne_zero]

/-- Upper bound $\Lambda(\mu, \nu) \le 1$ on any type `α`. -/
theorem posTriangularDiscr_le_one (μ ν : PMF α) : posTriangularDiscr μ ν ≤ 1 :=
  (posTriangularDiscr_le_tsum_max_sub μ ν).trans <|
    (Summable.tsum_le_tsum
      (fun _ ↦ max_le ENNReal.toReal_nonneg (sub_le_self _ ENNReal.toReal_nonneg))
      (summable_max_sub μ ν) (summable_toReal μ)).trans_eq (tsum_toReal μ)

/-- Upper bound in terms of half-`L¹` statistical distance:
$\Lambda(\mu, \nu) \le \mathrm{dist}(\mu, \nu)$. -/
theorem posTriangularDiscr_le_dist [Fintype α] (μ ν : PMF α) :
    posTriangularDiscr μ ν ≤ dist μ ν :=
  tsum_max_sub_eq_dist μ ν ▸ posTriangularDiscr_le_tsum_max_sub μ ν

/-- Upper bound for symmetric triangular discrimination:
$\Delta(\mu, \nu) \le 2\,\mathrm{dist}(\mu, \nu)$. -/
theorem triangularDiscr_le_two_mul_dist [Fintype α] (μ ν : PMF α) :
    triangularDiscr μ ν ≤ 2 * dist μ ν :=
  (add_le_add (posTriangularDiscr_le_dist μ ν)
    ((posTriangularDiscr_le_dist ν μ).trans_eq (dist_comm ν μ))).trans_eq (two_mul _).symm

/-- Cauchy–Schwarz lower bound in terms of half-`L¹` statistical distance:
$\mathrm{dist}(\mu, \nu)^2 / 2 \le \Lambda(\mu, \nu)$. -/
theorem dist_sq_div_two_le_posTriangularDiscr [Fintype α] (μ ν : PMF α) :
    dist μ ν ^ 2 / 2 ≤ posTriangularDiscr μ ν :=
  tsum_max_sub_eq_dist μ ν ▸ tsum_max_sub_sq_div_two_le_posTriangularDiscr μ ν

/-- Complete two-sided sandwich in terms of half-`L¹` statistical distance:
$0 \le \mathrm{dist}(\mu, \nu)^2 / 2 \le \Lambda(\mu, \nu) \le \mathrm{dist}(\mu, \nu) \le 1$. -/
theorem posTriangularDiscr_bounds [Fintype α] (μ ν : PMF α) :
    0 ≤ dist μ ν ^ 2 / 2 ∧
      dist μ ν ^ 2 / 2 ≤ posTriangularDiscr μ ν ∧
      posTriangularDiscr μ ν ≤ dist μ ν ∧
      dist μ ν ≤ 1 :=
  ⟨div_nonneg (sq_nonneg _) zero_le_two, dist_sq_div_two_le_posTriangularDiscr μ ν,
    posTriangularDiscr_le_dist μ ν, dist_le_one μ ν⟩

/-- Upper bound in terms of Mathlib's full-`L¹` total variation distance on an arbitrary type:
$\Lambda(\mu, \nu) \le \mathrm{tvDist}(\mu, \nu) / 2$. -/
theorem posTriangularDiscr_le_tvDist_div_two [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    posTriangularDiscr μ ν ≤ MeasureTheory.tvDist μ.toMeasure ν.toMeasure / 2 :=
  tsum_max_sub_eq_tvDist_div_two μ ν ▸ posTriangularDiscr_le_tsum_max_sub μ ν

/-- Lower bound in terms of Mathlib's full-`L¹` total variation distance on an arbitrary type:
$\mathrm{tvDist}(\mu, \nu)^2 / 8 \le \Lambda(\mu, \nu)$. -/
theorem tvDist_sq_div_eight_le_posTriangularDiscr [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    MeasureTheory.tvDist μ.toMeasure ν.toMeasure ^ 2 / 8 ≤ posTriangularDiscr μ ν := by
  have h8 : (2 : ℝ) ^ 2 * 2 = 8 := by exact_mod_cast (rfl : 2 ^ 2 * 2 = 8)
  simpa only [tsum_max_sub_eq_tvDist_div_two, div_pow, div_div, h8] using
    tsum_max_sub_sq_div_two_le_posTriangularDiscr μ ν

/-- Upper bound for symmetric triangular discrimination in terms of Mathlib's full-`L¹`
total variation distance on an arbitrary type: $\Delta(\mu, \nu) \le \mathrm{tvDist}(\mu, \nu)$. -/
theorem triangularDiscr_le_tvDist [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    triangularDiscr μ ν ≤ MeasureTheory.tvDist μ.toMeasure ν.toMeasure :=
  (add_le_add (posTriangularDiscr_le_tvDist_div_two μ ν)
    ((posTriangularDiscr_le_tvDist_div_two ν μ).trans_eq
      (congrArg (· / 2) (MeasureTheory.tvDist_comm ν.toMeasure μ.toMeasure)))).trans_eq
    (add_halves _)

/-! ### Expectation Transfer Inequality -/

/-- Expectation transfer inequality for positive triangular discrimination: for any
nonnegative function $f : \alpha \to [0, M]$ on a finite type,
$\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) \cdot M + 6\,\mathbb{E}_\nu[f]$. -/
theorem expect_le_posTriangularDiscr_mul_add_six_mul [Fintype α] (μ ν : PMF α)
    {f : α → ℝ} {M : ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    expect μ f ≤ posTriangularDiscr μ ν * M + 6 * expect ν f := by
  have h36 : (3 : ℝ) ≤ 6 := by exact_mod_cast (by decide : 3 ≤ 6)
  rw [expect, expect, posTriangularDiscr_eq_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc
    (μ x).toReal * f x ≤ (posDiscrTerm (μ x).toReal (ν x).toReal + 3 * (ν x).toReal) * f x :=
      mul_le_mul_of_nonneg_right
        (le_posDiscrTerm_add_three_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hf0 x)
    _ ≤ posDiscrTerm (μ x).toReal (ν x).toReal * M + 6 * ((ν x).toReal * f x) := by
      rw [add_mul, mul_assoc]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hfM x)
          (posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (mul_le_mul_of_nonneg_right h36 (mul_nonneg ENNReal.toReal_nonneg (hf0 x)))

/-- Expectation transfer inequality in `sup'` form on a nonempty finite type:
$\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) \cdot \max_{x} f(x) + 6\,\mathbb{E}_\nu[f]$. -/
theorem expect_le_posTriangularDiscr_mul_sup_add_six_mul [Fintype α] [Nonempty α]
    (μ ν : PMF α) {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    expect μ f ≤
      posTriangularDiscr μ ν * Finset.univ.sup' Finset.univ_nonempty f + 6 * expect ν f :=
  expect_le_posTriangularDiscr_mul_add_six_mul μ ν hf0
    fun x ↦ Finset.le_sup' f (Finset.mem_univ x)

/-! ### Joint Convexity, Data Processing, and Injective Invariance -/

/-- Joint convexity of positive triangular discrimination over arbitrary mixtures (`PMF.bind`),
derived from `efDiv_bind_mixture_le`:
$\Lambda(\sum_a w(a)\mu_a, \sum_a w(a)\nu_a) \le \sum_a w(a) \Lambda(\mu_a, \nu_a)$. -/
theorem posTriangularDiscr_bind_mixture_le (w : PMF α) (μ ν : α → PMF β) :
    posTriangularDiscr (w.bind μ) (w.bind ν) ≤
      ∑' a, (w a).toReal * posTriangularDiscr (μ a) (ν a) := by
  have hnn (a : α) : 0 ≤ (w a).toReal * posTriangularDiscr (μ a) (ν a) :=
    mul_nonneg ENNReal.toReal_nonneg (posTriangularDiscr_nonneg _ _)
  have hle := efDiv_bind_mixture_le isFDivGen_posTriangularGen w μ ν
  rw [← ofReal_posTriangularDiscr_eq_efDiv] at hle
  refine (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).mp (hle.trans_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg hnn <| Summable.of_nonneg_of_le hnn
    (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (posTriangularDiscr_le_one _ _))
    (summable_toReal w)]
  exact tsum_congr fun a => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (w.apply_ne_top a),
      ofReal_posTriangularDiscr_eq_efDiv]

/-- Markov-kernel data-processing inequality for positive triangular discrimination on arbitrary
types, derived from `efDiv_bind_le`. -/
theorem posTriangularDiscr_bind_le (μ ν : PMF α) (kernel : α → PMF β) :
    posTriangularDiscr (μ.bind kernel) (ν.bind kernel) ≤ posTriangularDiscr μ ν := by
  have h := efDiv_bind_le isFDivGen_posTriangularGen μ ν kernel
  rw [← ofReal_posTriangularDiscr_eq_efDiv, ← ofReal_posTriangularDiscr_eq_efDiv] at h
  exact (ENNReal.ofReal_le_ofReal_iff (posTriangularDiscr_nonneg μ ν)).mp h

/-- Data-processing inequality for positive triangular discrimination under deterministic maps
(`PMF.map`) on arbitrary types. -/
theorem posTriangularDiscr_map_le (μ ν : PMF α) (g : α → β) :
    posTriangularDiscr (_root_.PMF.map g μ) (_root_.PMF.map g ν) ≤ posTriangularDiscr μ ν := by
  simpa only [_root_.PMF.map, Function.comp_def] using
    posTriangularDiscr_bind_le μ ν (fun a => _root_.PMF.pure (g a))

/-- Injective relabeling preserves positive triangular discrimination on arbitrary types. -/
theorem posTriangularDiscr_map_of_injective (μ ν : PMF α) {g : α → β} (hg : Function.Injective g) :
    posTriangularDiscr (_root_.PMF.map g μ) (_root_.PMF.map g ν) = posTriangularDiscr μ ν := by
  have h := efDiv_map_of_injective (fun t => max 0 (t - 1) ^ 2 / (t + 1)) 1 μ ν hg
  rw [← ofReal_posTriangularDiscr_eq_efDiv, ← ofReal_posTriangularDiscr_eq_efDiv] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (posTriangularDiscr_nonneg _ _)
    (posTriangularDiscr_nonneg _ _)).mp h

private example :
    posTriangularDiscr (PMF.pure (0 : Fin 3)) (PMF.pure (1 : Fin 3)) = 1 := by
  rw [posTriangularDiscr_eq_sum, Fin.sum_univ_three]
  simp [PMF.pure_apply]

private example :
    posTriangularDiscr (uniformOfFintype Bool) (PMF.pure true) = 1 / 2 ∧
      posTriangularDiscr (PMF.pure true) (uniformOfFintype Bool) = 1 / 6 := by
  have hhalf_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := inv_nonneg.mpr zero_le_two
  have h1sub : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [sub_eq_iff_eq_add, ← two_mul, mul_inv_cancel₀ two_ne_zero]
  constructor
  · simp only [posTriangularDiscr_eq_sum, Fintype.sum_bool, uniformOfFintype_apply, PMF.pure_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte,
      Bool.false_eq_true, ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero, add_zero,
      max_eq_left (sub_nonpos.mpr (inv_le_one_of_one_le₀ (one_le_two (α := ℝ)))),
      max_eq_right hhalf_pos, sq, zero_mul, zero_div, zero_add, one_div]
    exact mul_div_cancel_right₀ (2 : ℝ)⁻¹ (inv_ne_zero (two_ne_zero (α := ℝ)))
  · simp only [posTriangularDiscr_eq_sum, Fintype.sum_bool, uniformOfFintype_apply, PMF.pure_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte,
      Bool.false_eq_true, ENNReal.toReal_one, ENNReal.toReal_zero, zero_sub, h1sub,
      max_eq_left (neg_nonpos.mpr hhalf_pos), max_eq_right hhalf_pos, sq, div_eq_mul_inv,
      zero_mul, add_zero, one_mul]
    have h21 : (2 : ℝ) + 1 = 3 := by exact_mod_cast (rfl : 2 + 1 = 3)
    have h23 : (2 : ℝ) * 3 = 6 := by exact_mod_cast (rfl : 2 * 3 = 6)
    rw [show (1 : ℝ) + (2 : ℝ)⁻¹ = 3 * (2 : ℝ)⁻¹ by
        rw [← h21, add_mul, mul_inv_cancel₀ two_ne_zero, one_mul],
      mul_inv, inv_inv, mul_comm (3 : ℝ)⁻¹, ← mul_assoc, mul_assoc (2 : ℝ)⁻¹,
      inv_mul_cancel₀ (two_ne_zero (α := ℝ)), mul_one, ← mul_inv, h23]

end Definitions

end Cslib.Probability.PMF
