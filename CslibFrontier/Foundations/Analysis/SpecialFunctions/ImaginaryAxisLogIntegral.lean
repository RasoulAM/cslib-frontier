/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Logarithmic integrals of polynomials along the imaginary axis

For complex polynomials `P` and `Q` of the same degree and the same leading coefficient,

  `∫_{-T}^{T} (log ‖P(iω)‖ - log ‖Q(iω)‖) dω → π (Σ_P |Re p| - Σ_Q |Re q|)` as `T → ∞`,

where the sums run over the roots with multiplicity
(`Polynomial.tendsto_integral_log_norm_sub`). If every root of `P` lies in the closed left
half-plane, Vieta's formula bounds the limit by `π Re ((P₁ - Q₁) / c)`, where `P₁` and `Q₁` are the
coefficients of degree `n - 1` and `c` is the common leading coefficient
(`Polynomial.sum_abs_re_roots_sub_le`).

The proof is elementary. Each root `p` contributes `½ log ((ω - Im p)² + (Re p)²)`, whose integral
over `[-T, T]` has a closed form through `arctan`. The `arctan` terms tend to `2π |Re p|`. The
remaining terms are `4 T log T - 4 T + o(1)` for every root, so they cancel between `P` and `Q`
because the two polynomials have the same number of roots. No contour integral is used.

This is the analytic core of the Bode–Fano limit for rational reflection coefficients
(#11354, milestone 2): with `ρ = Q / P`, the integrand `log (1 / |ρ(iω)|)` is
`log ‖P(iω)‖ - log ‖Q(iω)‖`.

The one-variable identity behind the `arctan` limit,
`∫_{-∞}^{∞} log ((ω² + a²) / ω²) dω = 2π |a|`, is checked by the inline example at the end
(`P = X + a`, `Q = X`).
-/

public section

open Real Filter Topology MeasureTheory intervalIntegral
open Complex (I)

namespace Polynomial

/-! ### The one-variable integral -/

/-- An antiderivative of `x ↦ log ((x - β)² + α²)`. For `α = 0` the `arctan` term vanishes, and the
formula is still an antiderivative away from `x = β` (`integral_log_sq_add_sq`). -/
private noncomputable def logPrim (α β x : ℝ) : ℝ :=
  (x - β) * log ((x - β) ^ 2 + α ^ 2) - 2 * (x - β) + 2 * α * arctan ((x - β) / α)

private theorem hasDerivAt_logPrim {α : ℝ} (hα : α ≠ 0) (β x : ℝ) :
    HasDerivAt (logPrim α β) (log ((x - β) ^ 2 + α ^ 2)) x := by
  have hα2 : 0 < α ^ 2 := by positivity
  have hpos : (x - β) ^ 2 + α ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x - β) 1 x := (hasDerivAt_id x).sub_const β
  have h2 : HasDerivAt (fun x : ℝ => (x - β) ^ 2 + α ^ 2) (2 * (x - β)) x := by
    convert (h1.pow 2).add_const (α ^ 2) using 1
    ring
  have h4 : HasDerivAt (fun x : ℝ => arctan ((x - β) / α))
      (1 / (1 + ((x - β) / α) ^ 2) * (1 / α)) x :=
    (hasDerivAt_arctan _).comp x (h1.div_const α)
  refine (((h1.mul (h2.log hpos)).sub (h1.const_mul 2)).add (h4.const_mul (2 * α))).congr_deriv ?_
  field_simp
  ring

private theorem integral_log_sq_add_sq (α β a b : ℝ) :
    ∫ x in a..b, log ((x - β) ^ 2 + α ^ 2) = logPrim α β b - logPrim α β a := by
  rcases eq_or_ne α 0 with rfl | hα
  · have h : ∀ x : ℝ, log ((x - β) ^ 2 + 0 ^ 2) = 2 * log (x - β) := fun x => by
      rw [zero_pow two_ne_zero, add_zero, Real.log_pow]
      push_cast
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun x => log x), integral_log]
    simp only [logPrim, h, mul_zero, zero_mul, add_zero]
    ring
  · have hc : Continuous fun x : ℝ => log ((x - β) ^ 2 + α ^ 2) :=
      (by fun_prop : Continuous fun x : ℝ => (x - β) ^ 2 + α ^ 2).log fun x => by positivity
    exact integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_logPrim hα β x)
      (hc.intervalIntegrable a b)

private theorem intervalIntegrable_log_sq_add_sq (α β a b : ℝ) :
    IntervalIntegrable (fun x => log ((x - β) ^ 2 + α ^ 2)) volume a b := by
  rcases eq_or_ne α 0 with rfl | hα
  · have h : (fun x : ℝ => log ((x - β) ^ 2 + 0 ^ 2)) = fun x => 2 * log (x - β) := by
      funext x
      rw [zero_pow two_ne_zero, add_zero, Real.log_pow]
      push_cast
      ring
    rw [h]
    simpa using ((intervalIntegrable_log' (a := a - β) (b := b - β)).comp_sub_right β).const_mul 2
  · exact ((by fun_prop : Continuous fun x : ℝ => (x - β) ^ 2 + α ^ 2).log
      fun x => by positivity).intervalIntegrable a b

/-! ### The limit of the closed form -/

private theorem tendsto_arctan_part (α β : ℝ) :
    Tendsto (fun T => 2 * α * (arctan ((T - β) / α) + arctan ((T + β) / α))) atTop
      (𝓝 (2 * π * |α|)) := by
  have hshift : ∀ c : ℝ, Tendsto (fun T : ℝ => T + c) atTop atTop := fun c =>
    tendsto_atTop_add_const_right _ c tendsto_id
  simp_rw [sub_eq_add_neg]
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · have h : ∀ c : ℝ, Tendsto (fun T => arctan ((T + c) / α)) atTop (𝓝 (-(π / 2))) := fun c =>
      (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        ((hshift c).atTop_div_const_of_neg hα)
    convert ((h (-β)).add (h β)).const_mul (2 * α) using 2
    rw [abs_of_neg hα]
    ring
  · simp
  · have h : ∀ c : ℝ, Tendsto (fun T => arctan ((T + c) / α)) atTop (𝓝 (π / 2)) := fun c =>
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ((hshift c).atTop_div_const hα)
    convert ((h (-β)).add (h β)).const_mul (2 * α) using 2
    rw [abs_of_pos hα]
    ring

private theorem hasDerivAt_scaledLog (α c : ℝ) :
    HasDerivAt (fun h : ℝ => (1 + c * h) * log ((1 + c * h) ^ 2 + (α * h) ^ 2)) (2 * c) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => 1 + c * h) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1
  have h2 : HasDerivAt (fun h : ℝ => (1 + c * h) ^ 2 + (α * h) ^ 2) (2 * c) 0 := by
    exact ((h1.pow 2).add (((hasDerivAt_id (0 : ℝ)).const_mul α).pow 2)).congr_deriv (by simp)
  convert h1.mul (h2.log (by simp)) using 1
  simp

/-- For large `T`, `(T + c) log ((T + c)² + α²)` splits off `2 (T + c) log T`. -/
private theorem log_sq_add_sq_eq {α c T : ℝ} (hT : |c| < T) :
    log ((T + c) ^ 2 + α ^ 2) = 2 * log T + log ((1 + c * T⁻¹) ^ 2 + (α * T⁻¹) ^ 2) := by
  have hT0 : 0 < T := (abs_nonneg c).trans_lt hT
  have hc : 0 < 1 + c * T⁻¹ := by
    have : 0 < T + c := by linarith [neg_abs_le c]
    rw [show 1 + c * T⁻¹ = (T + c) / T by field_simp]
    positivity
  have hX : 0 < (1 + c * T⁻¹) ^ 2 + (α * T⁻¹) ^ 2 := by positivity
  rw [show (T + c) ^ 2 + α ^ 2 = T ^ 2 * ((1 + c * T⁻¹) ^ 2 + (α * T⁻¹) ^ 2) by field_simp,
    Real.log_mul (by positivity) hX.ne', Real.log_pow]
  push_cast
  ring

private theorem tendsto_log_part (α β : ℝ) :
    Tendsto (fun T => (T - β) * log ((T - β) ^ 2 + α ^ 2) + (T + β) * log ((T + β) ^ 2 + α ^ 2)
      - 4 * T * log T) atTop (𝓝 0) := by
  set g : ℝ → ℝ := fun h => (1 + -β * h) * log ((1 + -β * h) ^ 2 + (α * h) ^ 2)
    + (1 + β * h) * log ((1 + β * h) ^ 2 + (α * h) ^ 2) with hg
  have hd : HasDerivAt g 0 0 := by
    convert (hasDerivAt_scaledLog α (-β)).add (hasDerivAt_scaledLog α β) using 1
    ring
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hlim := hs.comp (tendsto_inv_atTop_nhdsGT_zero.mono_right
    (nhdsWithin_mono _ fun x (hx : 0 < x) => hx.ne'))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop |β|] with T hT
  have hT0 : 0 < T := (abs_nonneg β).trans_lt hT
  simp only [Function.comp, slope_def_field, hg, mul_zero, add_zero, sub_zero, one_pow,
    zero_pow two_ne_zero, Real.log_one]
  rw [sub_eq_add_neg T β, log_sq_add_sq_eq (α := α) (c := -β) (T := T) (by rwa [abs_neg]),
    log_sq_add_sq_eq (α := α) (c := β) (T := T) hT]
  generalize log ((1 + -β * T⁻¹) ^ 2 + (α * T⁻¹) ^ 2) = A
  generalize log ((1 + β * T⁻¹) ^ 2 + (α * T⁻¹) ^ 2) = B
  field_simp
  ring

/-- The closed form over `[-T, T]` minus the root-independent growth `4 T log T - 4 T`. -/
private theorem tendsto_logPrim (α β : ℝ) :
    Tendsto (fun T => logPrim α β T - logPrim α β (-T) - (4 * T * log T - 4 * T)) atTop
      (𝓝 (2 * π * |α|)) := by
  convert (tendsto_log_part α β).add (tendsto_arctan_part α β) using 1
  · funext T
    simp only [logPrim]
    rw [show -T - β = -(T + β) by ring, neg_div, arctan_neg, neg_sq]
    ring
  · simp

/-! ### Polynomials along the imaginary axis -/

private theorem log_norm_prod_sub (z : ℂ) (s : Multiset ℂ) (hz : z ∉ s) :
    Real.log ‖(s.map (z - ·)).prod‖ = (s.map fun p => Real.log ‖z - p‖).sum := by
  induction s using Multiset.induction_on with
  | zero => simp
  | cons a s ih =>
    rw [Multiset.mem_cons, not_or] at hz
    have hp : (s.map (z - ·)).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
      obtain ⟨p, hp, hzp⟩ := Multiset.mem_map.mp h
      exact hz.2 (sub_eq_zero.mp hzp ▸ hp)
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.1)) (norm_ne_zero_iff.mpr hp),
      ih hz.2, Multiset.map_cons, Multiset.sum_cons]

private theorem log_norm_mul_I_sub (ω : ℝ) (p : ℂ) :
    Real.log ‖(ω : ℂ) * I - p‖ = log ((ω - p.im) ^ 2 + p.re ^ 2) / 2 := by
  rw [show Real.log ‖(ω : ℂ) * I - p‖ = Real.log (‖(ω : ℂ) * I - p‖ ^ 2) / 2 by
    rw [Real.log_pow]; push_cast; ring, Complex.sq_norm, Complex.normSq_apply]
  congr 2
  simp
  ring

/-- `log ‖P(iω)‖` as `log ‖c‖` plus one term per root, away from the roots on the axis. -/
private theorem log_norm_eval_mul_I {P : ℂ[X]} (hP : P ≠ 0) {ω : ℝ} (hω : (ω : ℂ) * I ∉ P.roots) :
    Real.log ‖P.eval ((ω : ℂ) * I)‖ = Real.log ‖P.leadingCoeff‖
      + (P.roots.map fun p => log ((ω - p.im) ^ 2 + p.re ^ 2) / 2).sum := by
  have hp : (P.roots.map ((ω : ℂ) * I - ·)).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨p, hp, hzp⟩ := Multiset.mem_map.mp h
    exact hω (sub_eq_zero.mp hzp ▸ hp)
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hP)) (norm_ne_zero_iff.mpr hp),
    log_norm_prod_sub _ _ hω]
  simp_rw [log_norm_mul_I_sub]

private theorem integral_sum_log (s : Multiset ℂ) (a b : ℝ) :
    IntervalIntegrable (fun x => (s.map fun p => log ((x - p.im) ^ 2 + p.re ^ 2) / 2).sum)
      volume a b ∧
    ∫ x in a..b, (s.map fun p => log ((x - p.im) ^ 2 + p.re ^ 2) / 2).sum
      = (s.map fun p => (logPrim p.re p.im b - logPrim p.re p.im a) / 2).sum := by
  induction s using Multiset.induction_on with
  | zero => simp
  | cons q s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hq := (intervalIntegrable_log_sq_add_sq q.re q.im a b).div_const 2
    refine ⟨hq.add ih.1, ?_⟩
    rw [integral_add hq ih.1, intervalIntegral.integral_div, integral_log_sq_add_sq, ih.2]

/-- The points of the real line that `ω ↦ iω` maps to roots of `P` form a finite set. -/
private theorem ae_notMem_roots (P : ℂ[X]) : ∀ᵐ ω : ℝ, (ω : ℂ) * I ∉ P.roots := by
  have hfin : {ω : ℝ | (ω : ℂ) * I ∈ P.roots}.Finite :=
    (P.roots.toFinset.finite_toSet.preimage (f := fun ω : ℝ => (ω : ℂ) * I)
      fun x _ y _ h => by simpa using congrArg Complex.im h).subset fun ω hω => by simpa using hω
  exact measure_eq_zero_iff_ae_notMem.mp (hfin.measure_zero volume)

/-- A nonzero complex polynomial vanishes at `iω` for only finitely many real `ω`, so almost
nowhere. -/
theorem ae_eval_mul_I_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : ∀ᵐ ω : ℝ, P.eval ((ω : ℂ) * I) ≠ 0 := by
  filter_upwards [ae_notMem_roots P] with ω hω h
  exact hω ((mem_roots hP).mpr h)

/-- `ω ↦ log ‖P(iω)‖` is integrable on every bounded interval, also across the roots of `P` on the
imaginary axis. -/
theorem intervalIntegrable_log_norm_eval_mul_I {P : ℂ[X]} (hP : P ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun ω : ℝ => Real.log ‖P.eval ((ω : ℂ) * I)‖) volume a b := by
  refine ((intervalIntegrable_const (c := Real.log ‖P.leadingCoeff‖)).add
    (integral_sum_log P.roots a b).1).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_notMem_roots P)] with ω hω
  exact (log_norm_eval_mul_I hP hω).symm

/-- The symmetric integral of `log ‖P(iω)‖ - log ‖Q(iω)‖` over `[-T, T]`, through the closed
forms of the root terms. -/
private theorem integral_log_norm_sub_eq {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hlc : P.leadingCoeff = Q.leadingCoeff) (T : ℝ) :
    ∫ ω in -T..T, (Real.log ‖P.eval ((ω : ℂ) * I)‖ - Real.log ‖Q.eval ((ω : ℂ) * I)‖)
      = (P.roots.map fun p => (logPrim p.re p.im T - logPrim p.re p.im (-T)) / 2).sum
        - (Q.roots.map fun q => (logPrim q.re q.im T - logPrim q.re q.im (-T)) / 2).sum := by
  obtain ⟨hPi, hPe⟩ := integral_sum_log P.roots (-T) T
  obtain ⟨hQi, hQe⟩ := integral_sum_log Q.roots (-T) T
  rw [← hPe, ← hQe, ← integral_sub hPi hQi]
  refine integral_congr_ae ?_
  filter_upwards [ae_notMem_roots P, ae_notMem_roots Q] with ω hωP hωQ _
  rw [log_norm_eval_mul_I hP hωP, log_norm_eval_mul_I hQ hωQ, hlc]
  ring

/-- **Logarithmic integral along the imaginary axis.** For complex polynomials `P` and `Q` of the
same degree and the same leading coefficient, the symmetric integral of
`log ‖P(iω)‖ - log ‖Q(iω)‖` tends to `π (Σ_P |Re p| - Σ_Q |Re q|)`, the sums over the roots with
multiplicity. Roots on the imaginary axis are allowed: they contribute `0`, and the integrand is
integrable near them. Used for the Bode–Fano integral of #11354 (milestone 2). -/
theorem tendsto_integral_log_norm_sub {P Q : ℂ[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree = Q.natDegree) (hlc : P.leadingCoeff = Q.leadingCoeff) :
    Tendsto (fun T : ℝ => ∫ ω in -T..T,
        (Real.log ‖P.eval ((ω : ℂ) * I)‖ - Real.log ‖Q.eval ((ω : ℂ) * I)‖)) atTop
      (𝓝 (π * ((P.roots.map fun p => |p.re|).sum - (Q.roots.map fun q => |q.re|).sum))) := by
  have hQ : Q ≠ 0 := leadingCoeff_ne_zero.mp (hlc ▸ leadingCoeff_ne_zero.mpr hP)
  have hcard : P.roots.card = Q.roots.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree, hdeg]
  set G : ℝ → ℝ := fun T => 4 * T * log T - 4 * T
  have hsplit : ∀ (s : Multiset ℂ) (T : ℝ),
      (s.map fun p => (logPrim p.re p.im T - logPrim p.re p.im (-T)) / 2).sum
        = (s.map fun p => (logPrim p.re p.im T - logPrim p.re p.im (-T) - G T) / 2).sum
          + s.card * (G T / 2) := fun s T => by
    rw [show (fun p : ℂ => (logPrim p.re p.im T - logPrim p.re p.im (-T)) / 2) = fun p =>
      (logPrim p.re p.im T - logPrim p.re p.im (-T) - G T) / 2 + G T / 2 by funext p; ring,
      Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  have hlim : ∀ s : Multiset ℂ, Tendsto
      (fun T => (s.map fun p => (logPrim p.re p.im T - logPrim p.re p.im (-T) - G T) / 2).sum)
      atTop (𝓝 (π * (s.map fun p => |p.re|).sum)) := fun s => by
    rw [← Multiset.sum_map_mul_left]
    refine tendsto_multiset_sum s fun p _ => ?_
    convert (tendsto_logPrim p.re p.im).div_const 2 using 2
    ring
  rw [mul_sub]
  refine ((hlim P.roots).sub (hlim Q.roots)).congr fun T => ?_
  rw [integral_log_norm_sub_eq hP hQ hlc, hsplit, hsplit, hcard]
  ring

/-- **Vieta bound.** If every root of `P` lies in the closed left half-plane and `Q` has the same
leading coefficient `c`, then `Σ_P |Re p| - Σ_Q |Re q| ≤ Re ((P₁ - Q₁) / c)`, where `P₁` and `Q₁`
are the `nextCoeff`s (the coefficients of degree `n - 1`). The slack is `2 Σ Re q` over the roots
of `Q` in the open right half-plane. Bounds the limit in `tendsto_integral_log_norm_sub`. -/
theorem sum_abs_re_roots_sub_le {P Q : ℂ[X]} (hP : P ≠ 0) (hlc : P.leadingCoeff = Q.leadingCoeff)
    (hre : ∀ p ∈ P.roots, p.re ≤ 0) :
    (P.roots.map fun p => |p.re|).sum - (Q.roots.map fun q => |q.re|).sum
      ≤ ((P.nextCoeff - Q.nextCoeff) / P.leadingCoeff).re := by
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hdiv : (P.nextCoeff - Q.nextCoeff) / P.leadingCoeff = Q.roots.sum - P.roots.sum := by
    rw [(IsAlgClosed.splits P).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff,
      (IsAlgClosed.splits Q).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, ← hlc]
    field_simp
    ring
  have hsum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s =>
    Multiset.induction_on s (by simp) fun a s ih => by simp [ih]
  have h1 : (P.roots.map fun p => |p.re|).sum = -(P.roots.map Complex.re).sum := by
    rw [Multiset.map_congr rfl fun p hp => abs_of_nonpos (hre p hp), Multiset.sum_map_neg]
  have h2 : -(Q.roots.map Complex.re).sum ≤ (Q.roots.map fun q => |q.re|).sum := by
    rw [← Multiset.sum_map_neg]
    exact Multiset.sum_map_le_sum_map _ _ fun q _ => neg_le_abs q.re
  rw [hdiv, Complex.sub_re, hsum, hsum]
  linarith

/-- The sanity check of #11354: `P = X + 1`, `Q = X` give
`∫_{-∞}^{∞} log ‖(iω + 1) / iω‖ dω = π`, that is `∫₀^∞ log (1 + 1 / ω²) dω = π`. -/
private example : Tendsto (fun T : ℝ => ∫ ω in -T..T,
    (Real.log ‖(ω : ℂ) * I + 1‖ - Real.log ‖(ω : ℂ) * I‖)) atTop (𝓝 π) := by
  have h := tendsto_integral_log_norm_sub (P := X - C (-1)) (Q := X) (X_sub_C_ne_zero _)
    (by rw [natDegree_X_sub_C, natDegree_X]) (by rw [leadingCoeff_X_sub_C, leadingCoeff_X])
  simp only [roots_X_sub_C, roots_X, eval_sub, eval_X, eval_C, sub_neg_eq_add] at h
  simpa using h

end Polynomial
