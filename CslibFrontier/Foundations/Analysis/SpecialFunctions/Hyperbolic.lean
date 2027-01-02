/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Elementary bounds for hyperbolic functions

These are companions of Mathlib's `Real.cosh_le_exp_half_sq`, proved the same way by comparing
power series term by term.

## Main results

* `Real.sinh_le_mul_exp_half_sq`: `sinh x ≤ x · exp (x² / 2)` for `x ≥ 0`.
* `Real.cosh_add_mul_sinh_le_exp`: `cosh s + m · sinh s ≤ exp (m s + s² / 2)` for `m, s ≥ 0`.
* `Cslib.ForMathlib.Real.exp_abs_div_two_le_cosh`: `exp |x| / 2 ≤ cosh x`.
* `Cslib.ForMathlib.Real.tendsto_tanh_atTop`: `tanh x → 1` as `x → ∞`.
* `Cslib.ForMathlib.Real.tanh_nonneg_iff`: `0 ≤ tanh x ↔ 0 ≤ x`.
* `Real.sinh_le_mul_cosh`, `Cslib.ForMathlib.Real.tanh_le_self`: `sinh x ≤ x · cosh x` and
  `tanh x ≤ x` for `x ≥ 0`.
* `Real.tanh_half_eq_exp_sub_one_div`: `tanh (x / 2) = (exp x - 1) / (exp x + 1)`.
* `Real.tanh_half_le_exp_sub_one`: `tanh (x / 2) ≤ exp x - 1` for `x ≥ 0`.
* `Cslib.ForMathlib.Real.cosh_mul_div_cosh_le`: for `|b| ≤ |a|`, the even ratio
  `cosh (a · x) / cosh (b · x)` is nondecreasing in `|x|`.
* `Cslib.ForMathlib.Real.hasDerivAt_tanh`, `Cslib.ForMathlib.Real.continuous_tanh`: derivative
  and continuity of `Real.tanh`.
* `Cslib.ForMathlib.Real.tanh_ge_sub_cube_div_three`: `x - x³ / 3 ≤ tanh x` for `x ≥ 0`.
* `Cslib.ForMathlib.Real.log_cosh_ge_sq_div_two_sub_quartic`:
  `x² / 2 - x⁴ / 12 ≤ log (cosh x)`.
* `Cslib.ForMathlib.Real.tanh_lt_self_of_pos`, `Cslib.ForMathlib.Real.log_cosh_lt_sq_div_two`:
  strict hyperbolic inequalities.
* `Cslib.ForMathlib.Real.strictAntiOn_tanh_div_self`: `z ↦ tanh z / z` is strictly antitone on
  `(0, ∞)`.
* `Cslib.ForMathlib.Real.strictConcaveOn_log_cosh_sqrt`: `s ↦ log (cosh √(c s))` is strictly
  concave on `[0, ∞)` for `c > 0`.
-/

public section

namespace Real

/-- `sinh x ≤ x · exp (x² / 2)` for `x ≥ 0`, the odd companion of `Real.cosh_le_exp_half_sq`. -/
theorem sinh_le_mul_exp_half_sq {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * exp (x ^ 2 / 2) := by
  rw [sinh_eq_tsum, exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]
  refine x.hasSum_sinh.summable.tsum_le_tsum (fun i ↦ ?_)
    ((NormedSpace.expSeries_summable' (x ^ 2 / 2)).mul_left x)
  have hfac : ((2 ^ i * i.factorial : ℕ) : ℝ) ≤ ((2 * i + 1).factorial : ℕ) := by
    norm_cast
    calc 2 ^ i * i.factorial ≤ (2 * i).factorial :=
          Nat.two_pow_mul_factorial_le_factorial_two_mul _
      _ ≤ (2 * i + 1).factorial := Nat.factorial_le (Nat.le_succ _)
  have hpos : (0 : ℝ) < ((2 ^ i * i.factorial : ℕ) : ℝ) := by positivity
  rw [smul_eq_mul, div_pow, pow_succ, ← pow_mul]
  push_cast at hfac hpos ⊢
  rw [show x * ((i.factorial : ℝ)⁻¹ * (x ^ (2 * i) / 2 ^ i)) =
    x ^ (2 * i) * x / (2 ^ i * i.factorial) by field_simp]
  gcongr

/-- `cosh s + m · sinh s ≤ exp (m s + s² / 2)` for `m, s ≥ 0`. -/
theorem cosh_add_mul_sinh_le_exp {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) :
    cosh s + m * sinh s ≤ exp (m * s + s ^ 2 / 2) := by
  calc cosh s + m * sinh s ≤ exp (s ^ 2 / 2) + m * (s * exp (s ^ 2 / 2)) :=
        add_le_add (cosh_le_exp_half_sq s)
          (mul_le_mul_of_nonneg_left (sinh_le_mul_exp_half_sq hs) hm)
    _ = (1 + m * s) * exp (s ^ 2 / 2) := by ring
    _ ≤ exp (m * s) * exp (s ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (m * s)]) (exp_nonneg _)
    _ = exp (m * s + s ^ 2 / 2) := (exp_add _ _).symm

/-- `sinh x ≤ x · cosh x` for `x ≥ 0`. -/
theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  rw [sinh_eq_tsum, cosh_eq_tsum, ← tsum_mul_left]
  refine x.hasSum_sinh.summable.tsum_le_tsum (fun i ↦ ?_) (x.hasSum_cosh.summable.mul_left x)
  have hfac : ((2 * i).factorial : ℝ) ≤ ((2 * i + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ _)
  have hpos : (0 : ℝ) < ((2 * i).factorial : ℝ) := by positivity
  rw [pow_succ, mul_div_assoc', mul_comm x]
  gcongr

end Real

open Real

namespace Cslib.ForMathlib.Real

/-- `tanh x` is nonnegative exactly when `x` is. -/
theorem tanh_nonneg_iff {x : ℝ} : 0 ≤ tanh x ↔ 0 ≤ x := by
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos x), zero_mul, sinh_eq, le_div_iff₀ two_pos,
    zero_mul, sub_nonneg, exp_le_exp]
  constructor <;> intro h <;> linarith

/-- `tanh x ≤ x` for `x ≥ 0`. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos x)]
  exact sinh_le_mul_cosh hx

/-- `exp |x| / 2 ≤ cosh x` for every `x : ℝ`. -/
theorem exp_abs_div_two_le_cosh (x : ℝ) : exp |x| / 2 ≤ cosh x := by
  rw [← cosh_abs, cosh_eq]
  linarith [exp_pos (-|x|)]

end Cslib.ForMathlib.Real

namespace Real

/-- `tanh (x / 2) = (exp x - 1) / (exp x + 1)`. -/
theorem tanh_half_eq_exp_sub_one_div (x : ℝ) : tanh (x / 2) = (exp x - 1) / (exp x + 1) := by
  have h : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add, add_halves]
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, h, exp_neg]
  field_simp

/-- `tanh (x / 2) ≤ exp x - 1` for `x ≥ 0`. -/
theorem tanh_half_le_exp_sub_one {x : ℝ} (hx : 0 ≤ x) : tanh (x / 2) ≤ exp x - 1 := by
  rw [tanh_half_eq_exp_sub_one_div]
  exact div_le_self (by linarith [one_le_exp hx]) (by linarith [exp_pos x])

end Real

namespace Cslib.ForMathlib.Real

/-- `tanh x` tends to `1` as `x → ∞`. -/
theorem tendsto_tanh_atTop : Filter.Tendsto tanh Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto
      (fun x : ℝ => (1 - exp (-(2 * x))) / (1 + exp (-(2 * x)))) Filter.atTop (nhds 1) := by
    have hexp : Filter.Tendsto (fun x : ℝ => exp (-(2 * x))) Filter.atTop (nhds 0) :=
      tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr
        (Filter.tendsto_id.const_mul_atTop zero_lt_two))
    simpa [Pi.div_def] using (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp)
      (show (1 + 0 : ℝ) ≠ 0 by simp)
  refine hlim.congr fun x => ?_
  simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), exp_neg] using
    (show (1 - (exp (2 * x))⁻¹) / (1 + (exp (2 * x))⁻¹) =
        (exp (2 * x) - 1) / (exp (2 * x) + 1) by
      field_simp [(exp_pos (2 * x)).ne']).trans (tanh_half_eq_exp_sub_one_div (2 * x)).symm

/-- For `|b| ≤ |a|`, the even ratio `cosh (a · x) / cosh (b · x)` is nondecreasing in `|x|`. -/
theorem cosh_mul_div_cosh_le {a b u v : ℝ} (hba : |b| ≤ |a|) (huv : |u| ≤ |v|) :
    cosh (a * u) / cosh (b * u) ≤ cosh (a * v) / cosh (b * v) := by
  have hcosh (x y : ℝ) (hxy : |x| ≤ |y|) : cosh x ≤ cosh y := by
    rw [← cosh_abs x, ← cosh_abs y, cosh_eq, cosh_eq]
    have hprod : 0 ≤ (exp |y| - exp |x|) * (1 - exp (-(|x| + |y|))) :=
      mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hxy))
        (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [abs_nonneg x, abs_nonneg y])))
    have h1 : exp |y| * exp (-(|x| + |y|)) = exp (-|x|) := by
      rw [← exp_add]
      congr 1
      ring
    have h2 : exp |x| * exp (-(|x| + |y|)) = exp (-|y|) := by
      rw [← exp_add]
      congr 1
      ring
    linarith
  have habs (c x : ℝ) : cosh (c * x) = cosh (|c| * x) := by
    rcases le_or_gt 0 c with hc | hc
    · rw [abs_of_nonneg hc]
    · rw [abs_of_neg hc, neg_mul, cosh_neg]
  rw [habs a u, habs b u, habs a v, habs b v,
    ← cosh_abs (|a| * v), ← cosh_abs (|b| * v), abs_mul, abs_mul,
    abs_of_nonneg (abs_nonneg a), abs_of_nonneg (abs_nonneg b),
    div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
  have hprod (x y : ℝ) : cosh x * cosh y = (cosh (x + y) + cosh (x - y)) / 2 := by
    rw [cosh_add, cosh_sub]
    ring
  rw [hprod, hprod]
  have ⟨hu1, hu2⟩ := abs_le.mp huv
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have h1 : |(|a|) * u + |b| * (|v|)| ≤ |(|a|) * (|v|) + |b| * u| :=
    (abs_le.mpr ⟨by nlinarith, by nlinarith⟩).trans (le_abs_self _)
  have h2 : |(|a|) * u - |b| * (|v|)| ≤ |(|a|) * (|v|) - |b| * u| :=
    (abs_le.mpr ⟨by nlinarith, by nlinarith⟩).trans (le_abs_self _)
  gcongr
  · exact hcosh _ _ h1
  · exact hcosh _ _ h2

/-- The derivative of `Real.tanh` is `(cosh t)⁻¹ ^ 2`. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt tanh ((cosh t)⁻¹ ^ 2) t := by
  have hfun : tanh = fun s => sinh s / cosh s := funext tanh_eq_sinh_div_cosh
  rw [hfun]
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  refine ((hasDerivAt_sinh t).div (hasDerivAt_cosh t) hc).congr_deriv ?_
  have hcs := cosh_sq_sub_sinh_sq t
  field_simp [hc]
  linarith

/-- `Real.tanh` is continuous. -/
theorem continuous_tanh : Continuous tanh :=
  (show Differentiable ℝ tanh from fun t => (hasDerivAt_tanh t).differentiableAt).continuous

/-- Third-order lower bound `x - x³ / 3 ≤ tanh x` for `x ≥ 0`. -/
theorem tanh_ge_sub_cube_div_three {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ tanh x := by
  let g : ℝ → ℝ := fun t => tanh t - (t - t ^ 3 / 3)
  have hderiv (t : ℝ) : HasDerivAt g (t ^ 2 - tanh t ^ 2) t := by
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 3) (1 - t ^ 2) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const (3 : ℝ))).congr_deriv (by ring)
    refine ((hasDerivAt_tanh t).sub h2).congr_deriv ?_
    have hc : cosh t ≠ 0 := (cosh_pos t).ne'
    rw [tanh_eq_sinh_div_cosh]
    have hcs := cosh_sq_sub_sinh_sq t
    field_simp [hc]
    linarith
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_tanh.sub (continuous_id.sub ((continuous_pow 3).div_const 3))).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have hlt := tanh_le_self ht.le
    have hnn := tanh_nonneg_iff.mpr ht.le
    nlinarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [g, tanh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h
  linarith

/-- Fourth-order lower bound `x² / 2 - x⁴ / 12 ≤ log (cosh x)` for every `x : ℝ`. -/
theorem log_cosh_ge_sq_div_two_sub_quartic (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 12 ≤ log (cosh x) := by
  let g : ℝ → ℝ := fun t => log (cosh t) - (t ^ 2 / 2 - t ^ 4 / 12)
  have hderiv (t : ℝ) : HasDerivAt g (tanh t - (t - t ^ 3 / 3)) t := by
    have h1 : HasDerivAt (fun s => log (cosh s)) (tanh t) t := by
      rw [tanh_eq_sinh_div_cosh]
      exact (hasDerivAt_cosh t).log (cosh_pos t).ne'
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s ^ 4 / 12) (t - t ^ 3 / 3) t :=
      (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 12)).congr_deriv
        (by ring)
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_cosh.log fun t => (cosh_pos t).ne').sub
        (((continuous_pow 2).div_const 2).sub ((continuous_pow 4).div_const 12))).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    linarith [tanh_ge_sub_cube_div_three ht.le]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  have h4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  simp only [g, cosh_zero, log_one, cosh_abs, sq_abs, h4,
    zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_self] at h
  linarith

/-- For every `x : ℝ`, `Real.cosh x ≤ Real.exp |x|`. -/
theorem cosh_le_exp_abs (x : ℝ) : cosh x ≤ exp |x| := by
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self x), exp_le_exp.mpr (neg_le_abs x)]

/-- For every `z > 0`, `tanh z < z`. -/
theorem tanh_lt_self_of_pos {z : ℝ} (hz : 0 < z) : tanh z < z := by
  let f : ℝ → ℝ := fun t => t - tanh t
  have hcont : ContinuousOn f (Set.Ici 0) := (continuous_id.sub continuous_tanh).continuousOn
  have hpos : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    have hd : HasDerivAt f (1 - (cosh x)⁻¹ ^ 2) x :=
      (hasDerivAt_id x).fun_sub (hasDerivAt_tanh x)
    rw [hd.deriv, inv_pow, sub_pos, inv_lt_one_iff₀]
    exact Or.inr (by nlinarith [Real.one_lt_cosh.mpr hx.ne'])
  have h := (strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hpos)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz.le) hz
  simp only [f, tanh_zero, sub_zero] at h
  linarith

/-- For every `z ≠ 0`, `log (cosh z) < z² / 2`. -/
theorem log_cosh_lt_sq_div_two {z : ℝ} (hz : z ≠ 0) : log (cosh z) < z ^ 2 / 2 := by
  have hpos : ∀ w : ℝ, 0 < w → log (cosh w) < w ^ 2 / 2 := by
    intro w hw
    let g : ℝ → ℝ := fun t => t ^ 2 / 2 - log (cosh t)
    have hcont : ContinuousOn g (Set.Ici 0) :=
      (((continuous_pow 2).div_const 2).sub
        (continuous_cosh.log fun t => (cosh_pos t).ne')).continuousOn
    have hderiv_pos : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g x := by
      intro x hx
      rw [interior_Ici] at hx
      have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have hd2 : HasDerivAt (fun t : ℝ => log (cosh t)) (tanh x) x := by
        simpa [tanh_eq_sinh_div_cosh] using (hasDerivAt_cosh x).log (cosh_pos x).ne'
      rw [(hd1.fun_sub hd2).deriv]
      linarith [tanh_lt_self_of_pos hx]
    have h := (strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hderiv_pos)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw.le) hw
    simp only [g, zero_pow two_ne_zero, zero_div, cosh_zero, log_one, sub_zero] at h
    linarith
  rcases lt_or_gt_of_ne hz with hneg | hgt
  · simpa [cosh_neg, neg_sq] using hpos (-z) (neg_pos.mpr hneg)
  · exact hpos z hgt

/-- `z ↦ tanh z / z` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_tanh_div_self :
    StrictAntiOn (fun z : ℝ => tanh z / z) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun z : ℝ => tanh z / z) (Set.Ioi 0) :=
    continuous_tanh.continuousOn.div continuous_id.continuousOn fun z hz => (Set.mem_Ioi.mp hz).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun z hz => ?_
  rw [interior_Ioi] at hz
  have hz0 : 0 < z := hz
  have hc : cosh z ≠ 0 := (cosh_pos z).ne'
  rw [((hasDerivAt_tanh z).fun_div (hasDerivAt_id' z) hz0.ne').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hz0.ne')
  have hnum : (cosh z)⁻¹ ^ 2 * z - tanh z * 1 =
      (z - sinh z * cosh z) / cosh z ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp [hc]
  rw [hnum]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hc)
  have h2 : sinh (2 * z) = 2 * sinh z * cosh z := sinh_two_mul z
  linarith [Real.self_lt_sinh_iff.mpr (show 0 < 2 * z by linarith)]

/-- For `c > 0`, `s ↦ log (cosh √(c s))` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_log_cosh_sqrt {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun s : ℝ => log (cosh (sqrt (c * s)))) := by
  let η : ℝ → ℝ := fun s => log (cosh (sqrt (c * s)))
  have hcont : ContinuousOn η (Set.Ici 0) :=
    ((continuous_cosh.comp
      (continuous_sqrt.comp (continuous_const.mul continuous_id))).log
      (fun _ => (cosh_pos _).ne')).continuousOn
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv η s = (c / 2) * (tanh (sqrt (c * s)) / sqrt (c * s)) := by
    intro s hs
    have hcs : 0 < c * s := mul_pos hc hs
    have h1 : HasDerivAt (fun t : ℝ => c * t) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have h2 : HasDerivAt (fun t : ℝ => sqrt (c * t)) (c / (2 * sqrt (c * s))) s :=
      ((hasDerivAt_sqrt hcs.ne').comp s h1).congr_deriv (by ring)
    have h4 : HasDerivAt η
        (sinh (sqrt (c * s)) * (c / (2 * sqrt (c * s))) / cosh (sqrt (c * s))) s :=
      ((hasDerivAt_cosh _).comp s h2).log (cosh_pos _).ne'
    rw [h4.deriv, tanh_eq_sinh_div_cosh]
    have hsq : sqrt (c * s) ≠ 0 := (sqrt_pos.mpr hcs).ne'
    have hch : cosh (sqrt (c * s)) ≠ 0 := (cosh_pos _).ne'
    field_simp [hsq, hch]
  have hanti : StrictAntiOn (deriv η) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro s₁ hs₁ s₂ hs₂ hlt
    rw [hderiv s₁ hs₁, hderiv s₂ hs₂]
    refine mul_lt_mul_of_pos_left ?_ (half_pos hc)
    exact strictAntiOn_tanh_div_self (sqrt_pos.mpr (mul_pos hc hs₁))
      (sqrt_pos.mpr (mul_pos hc hs₂))
      (sqrt_lt_sqrt (mul_pos hc hs₁).le (mul_lt_mul_of_pos_left hlt hc))
  exact hanti.strictConcaveOn_of_deriv (convex_Ici 0) hcont

end Cslib.ForMathlib.Real
