/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-field Curie–Weiss variational potential, spontaneous magnetization, and limiting pressure

Formalizes the zero-field Curie–Weiss mean-field variational problem used as the reference free
energy for classical Hopfield thermodynamics (tracked in #24372; the planned partition-function
and pressure layer consumes `cwPhi`, `cwSpontMag`, and `cwLimPressure`).

## Main definitions

* `Cslib.MachineLearning.Hopfield.Classical.cwPhi`: variational potential
  `φ_β(m) = log (cosh (β m)) - β m² / 2`.
* `Cslib.MachineLearning.Hopfield.Classical.cwSpontMag`: spontaneous magnetization (`0` for
  `β ≤ 1`, and the unique root in `(0, 1)` of `m = tanh (β m)` for `β > 1`).
* `Cslib.MachineLearning.Hopfield.Classical.cwLimPressure`: limiting Curie–Weiss pressure
  `p(β) = log 2 + ⨆ m, cwPhi β m`.

## Main results

* `Cslib.MachineLearning.Hopfield.Classical.existsUnique_pos_root_tanh`: for `β > 1`, uniqueness
  of the positive root of `m = tanh (β m)` in `(0, 1)`.
* `Cslib.MachineLearning.Hopfield.Classical.cwSpontMag_eq_tanh`:
  `cwSpontMag β = tanh (β * cwSpontMag β)` for every `β : ℝ`.
* `Cslib.MachineLearning.Hopfield.Classical.cwPhi_isMax_spontMag`: for `β ≥ 0`, `cwSpontMag β` is
  a global maximizer of `cwPhi β`.
* `Cslib.MachineLearning.Hopfield.Classical.cwLimPressure_of_le_one` and
  `Cslib.MachineLearning.Hopfield.Classical.cwLimPressure_eq_at_spontMag`: evaluation of the
  limiting Curie–Weiss pressure for `0 ≤ β ≤ 1` and for all `β ≥ 0`.
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.Classical

/-- Zero-field Curie–Weiss variational potential `φ_β(m) = log cosh (β m) - β m² / 2`. -/
def cwPhi (β m : ℝ) : ℝ :=
  Real.log (Real.cosh (β * m)) - β * m ^ 2 / 2

/-- Defining equation of `cwPhi`. -/
theorem cwPhi_def (β m : ℝ) :
    cwPhi β m = Real.log (Real.cosh (β * m)) - β * m ^ 2 / 2 := by
  rfl

/-- `cwPhi β 0 = 0`. -/
@[simp]
theorem cwPhi_zero (β : ℝ) : cwPhi β 0 = 0 := by simp [cwPhi_def]

/-- `cwPhi β` is even in `m`. -/
theorem cwPhi_neg (β m : ℝ) : cwPhi β (-m) = cwPhi β m := by
  simp [cwPhi_def, mul_neg, Real.cosh_neg]

/-- `cwPhi β` is continuous in `m`. -/
theorem continuous_cwPhi (β : ℝ) : Continuous (cwPhi β) :=
  ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
    fun _ => (Real.cosh_pos _).ne').sub ((continuous_const.mul (continuous_pow 2)).div_const 2)

/-- Derivative of `cwPhi β` at `m`: `β * (tanh (β * m) - m)`. -/
theorem hasDerivAt_cwPhi (β m : ℝ) :
    HasDerivAt (cwPhi β) (β * (Real.tanh (β * m) - m)) m := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cosh (β * t)) (Real.sinh (β * m) * β) m := by
    have h0 : HasDerivAt (fun t : ℝ => β * t) β m := by
      simpa using (hasDerivAt_id m).const_mul β
    exact (Real.hasDerivAt_cosh (β * m)).comp m h0
  have h2 : HasDerivAt (fun t : ℝ => Real.log (Real.cosh (β * t))) (β * Real.tanh (β * m)) m := by
    refine (h1.log (Real.cosh_pos _).ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  have h3 : HasDerivAt (fun t : ℝ => β * t ^ 2 / 2) (β * m) m := by
    refine (((hasDerivAt_pow 2 m).const_mul β).div_const 2).congr_deriv ?_
    norm_num
    ring
  exact (h2.sub h3).congr_deriv (by ring)

/-- For `0 < β ≤ 1` and `m ≠ 0`, `cwPhi β m < 0`. -/
theorem cwPhi_lt_zero_of_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {m : ℝ} (hm : m ≠ 0) :
    cwPhi β m < 0 := by
  rw [cwPhi_def]
  have hlt := Cslib.ForMathlib.Real.log_cosh_lt_sq_div_two (mul_ne_zero hβ0.ne' hm)
  have hnn : 0 ≤ β * (1 - β) * m ^ 2 := by nlinarith [sq_nonneg m]
  nlinarith

/-- For `0 ≤ β ≤ 1`, `m = 0` is a global maximizer of `cwPhi β`. -/
theorem cwPhi_isMax_zero_of_le_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsMaxOn (cwPhi β) Set.univ 0 := by
  intro m _
  change cwPhi β m ≤ cwPhi β 0
  rw [cwPhi_zero, cwPhi_def]
  have hle : Real.log (Real.cosh (β * m)) ≤ (β * m) ^ 2 / 2 :=
    (Real.log_le_iff_le_exp (Real.cosh_pos _)).mpr (Real.cosh_le_exp_half_sq _)
  have hnn : 0 ≤ β * (1 - β) * m ^ 2 := mul_nonneg (mul_nonneg hβ0 (by linarith)) (sq_nonneg m)
  nlinarith

/-- For `β > 1`, there is a unique `m ∈ (0, 1)` solving `m = tanh (β * m)`. -/
theorem existsUnique_pos_root_tanh {β : ℝ} (hβ : 1 < β) :
    ∃! m : ℝ, m ∈ Set.Ioo (0 : ℝ) 1 ∧ m = Real.tanh (β * m) := by
  have hβpos : 0 < β := by linarith
  let f : ℝ → ℝ := fun m => m - Real.tanh (β * m)
  have hf_cont : Continuous f :=
    continuous_id.sub (Cslib.ForMathlib.Real.continuous_tanh.comp
      (continuous_const.mul continuous_id))
  set a : ℝ := min (1 / 2 : ℝ) (Real.sqrt ((β - 1) / β ^ 3))
  have hrad_pos : 0 < (β - 1) / β ^ 3 := div_pos (by linarith) (by positivity)
  have hapos : 0 < a := lt_min (by norm_num) (Real.sqrt_pos.mpr hrad_pos)
  have halt1 : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hfa : f a < 0 := by
    have hasq : a ^ 2 ≤ (β - 1) / β ^ 3 := by
      have hale : a ≤ Real.sqrt ((β - 1) / β ^ 3) := min_le_right _ _
      calc a ^ 2 ≤ (Real.sqrt ((β - 1) / β ^ 3)) ^ 2 := by nlinarith
        _ = (β - 1) / β ^ 3 := Real.sq_sqrt hrad_pos.le
    have hcub := Cslib.ForMathlib.Real.tanh_ge_sub_cube_div_three (mul_pos hβpos hapos).le
    have hba2 : β ^ 3 * a ^ 2 ≤ β - 1 := by rwa [le_div_iff₀' (by positivity : 0 < β ^ 3)] at hasq
    have hgap : 0 < a * ((β - 1) - β ^ 3 * a ^ 2 / 3) := mul_pos hapos (by linarith)
    dsimp [f]
    nlinarith
  have hf1 : 0 < f 1 := by
    dsimp [f]
    rw [mul_one]
    linarith [Real.tanh_lt_one β]
  obtain ⟨m₀, hm₀, hfm₀⟩ := intermediate_value_Ioo halt1.le hf_cont.continuousOn ⟨hfa, hf1⟩
  have hm₀_eq : m₀ = Real.tanh (β * m₀) := by
    dsimp [f] at hfm₀
    linarith
  refine ⟨m₀, ⟨⟨lt_trans hapos hm₀.left, hm₀.right⟩, hm₀_eq⟩, ?_⟩
  rintro m ⟨hm_Ioo, hm_eq⟩
  have hq : ∀ x : ℝ, 0 < x → x = Real.tanh (β * x) →
      Real.tanh (β * x) / (β * x) = β⁻¹ := fun x hx hxe => by
    rw [← hxe]
    field_simp [hβpos.ne', hx.ne']
  have hinj := Cslib.ForMathlib.Real.strictAntiOn_tanh_div_self.injOn
    (mul_pos hβpos hm_Ioo.left) (mul_pos hβpos (lt_trans hapos hm₀.left))
    ((hq m hm_Ioo.left hm_eq).trans (hq m₀ (lt_trans hapos hm₀.left) hm₀_eq).symm)
  exact mul_left_cancel₀ hβpos.ne' hinj

/-- Zero-field Curie–Weiss spontaneous magnetization: the unique root of `m = tanh (β * m)` in
`(0, 1)` for `1 < β`, and `0` for `β ≤ 1`. -/
def cwSpontMag (β : ℝ) : ℝ :=
  if hβ : 1 < β then (existsUnique_pos_root_tanh hβ).choose else 0

/-- `cwSpontMag β = 0` in the paramagnetic regime `β ≤ 1`. -/
theorem cwSpontMag_eq_zero_of_le_one {β : ℝ} (hβ : β ≤ 1) : cwSpontMag β = 0 := by
  simp [cwSpontMag, not_lt.mpr hβ]

/-- For `β > 1`, `cwSpontMag β ∈ (0, 1)`. -/
theorem cwSpontMag_mem_Ioo {β : ℝ} (hβ : 1 < β) : cwSpontMag β ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [cwSpontMag, hβ, ↓reduceDIte]
  exact (existsUnique_pos_root_tanh hβ).choose_spec.left.left

/-- For `β > 1`, `0 < cwSpontMag β`. -/
theorem cwSpontMag_pos {β : ℝ} (hβ : 1 < β) : 0 < cwSpontMag β :=
  (cwSpontMag_mem_Ioo hβ).left

/-- For every `β : ℝ`, `cwSpontMag β` satisfies the mean-field fixed-point equation
`m = tanh (β * m)`. -/
theorem cwSpontMag_eq_tanh (β : ℝ) :
    cwSpontMag β = Real.tanh (β * cwSpontMag β) := by
  by_cases hβ : 1 < β
  · simp only [cwSpontMag, hβ, ↓reduceDIte]
    exact (existsUnique_pos_root_tanh hβ).choose_spec.left.right
  · simp [cwSpontMag_eq_zero_of_le_one (not_lt.mp hβ)]

private theorem cwSpontMag_lt_tanh_of_lt {β : ℝ} (hβ : 1 < β) {m : ℝ}
    (hm0 : 0 < m) (hmlt : m < cwSpontMag β) : m < Real.tanh (β * m) := by
  have hβpos : 0 < β := by linarith
  have hm₀pos : 0 < cwSpontMag β := cwSpontMag_pos hβ
  have hbm : 0 < β * m := mul_pos hβpos hm0
  have hanti := Cslib.ForMathlib.Real.strictAntiOn_tanh_div_self (Set.mem_Ioi.mpr hbm)
    (Set.mem_Ioi.mpr (mul_pos hβpos hm₀pos)) (mul_lt_mul_of_pos_left hmlt hβpos)
  dsimp only at hanti
  rw [← cwSpontMag_eq_tanh β, show cwSpontMag β / (β * cwSpontMag β) = β⁻¹ by
    field_simp [hβpos.ne', hm₀pos.ne'], lt_div_iff₀ hbm] at hanti
  calc m = β⁻¹ * (β * m) := by field_simp [hβpos.ne']
    _ < Real.tanh (β * m) := hanti

private theorem cwSpontMag_tanh_lt_of_gt {β : ℝ} (hβ : 1 < β) {m : ℝ}
    (hmgt : cwSpontMag β < m) : Real.tanh (β * m) < m := by
  have hβpos : 0 < β := by linarith
  have hm₀pos : 0 < cwSpontMag β := cwSpontMag_pos hβ
  have hbm : 0 < β * m := mul_pos hβpos (lt_trans hm₀pos hmgt)
  have hanti := Cslib.ForMathlib.Real.strictAntiOn_tanh_div_self
    (Set.mem_Ioi.mpr (mul_pos hβpos hm₀pos)) (Set.mem_Ioi.mpr hbm)
    (mul_lt_mul_of_pos_left hmgt hβpos)
  dsimp only at hanti
  rw [← cwSpontMag_eq_tanh β, show cwSpontMag β / (β * cwSpontMag β) = β⁻¹ by
    field_simp [hβpos.ne', hm₀pos.ne'], div_lt_iff₀ hbm] at hanti
  calc Real.tanh (β * m) < β⁻¹ * (β * m) := hanti
    _ = m := by field_simp [hβpos.ne']

/-- For `β > 0`, `cwPhi β` is strictly smaller at any `m` with `|m| ≠ cwSpontMag β` than at
`cwSpontMag β`. -/
theorem cwPhi_lt_at_spontMag {β : ℝ} (hβ : 0 < β) {m : ℝ} (hm : |m| ≠ cwSpontMag β) :
    cwPhi β m < cwPhi β (cwSpontMag β) := by
  rcases le_or_gt β 1 with hβ1 | hβ1
  · rw [cwSpontMag_eq_zero_of_le_one hβ1] at hm ⊢
    rw [cwPhi_zero]
    exact cwPhi_lt_zero_of_ne_zero hβ hβ1 (abs_ne_zero.mp hm)
  · set m₀ := cwSpontMag β
    have heven : cwPhi β m = cwPhi β |m| := by
      rcases le_or_gt 0 m with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, cwPhi_neg]
    rw [heven]
    have hmono : StrictMonoOn (cwPhi β) (Set.Icc 0 m₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 m₀) (continuous_cwPhi β).continuousOn
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_cwPhi β x).deriv]
      exact mul_pos hβ (sub_pos.mpr (cwSpontMag_lt_tanh_of_lt hβ1 hx.left hx.right))
    have hanti : StrictAntiOn (cwPhi β) (Set.Ici m₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici m₀) (continuous_cwPhi β).continuousOn
        fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hasDerivAt_cwPhi β x).deriv]
      exact mul_neg_of_pos_of_neg hβ (sub_neg.mpr (cwSpontMag_tanh_lt_of_gt hβ1 hx))
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · exact hmono ⟨abs_nonneg m, hlt.le⟩ ⟨(cwSpontMag_pos hβ1).le, le_rfl⟩ hlt
    · exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

/-- For every `β ≥ 0`, `cwSpontMag β` is a global maximizer of `cwPhi β`. -/
theorem cwPhi_isMax_spontMag {β : ℝ} (hβ : 0 ≤ β) :
    IsMaxOn (cwPhi β) Set.univ (cwSpontMag β) := by
  rcases le_or_gt β 1 with hβ1 | hβ1
  · rw [cwSpontMag_eq_zero_of_le_one hβ1]
    exact cwPhi_isMax_zero_of_le_one hβ hβ1
  · intro x _
    change cwPhi β x ≤ cwPhi β (cwSpontMag β)
    by_cases hx : |x| = cwSpontMag β
    · rcases (abs_eq (cwSpontMag_pos hβ1).le).mp hx with rfl | rfl
      · exact le_rfl
      · rw [cwPhi_neg]
    · exact (cwPhi_lt_at_spontMag (by linarith) hx).le

/-- Zero-field limiting Curie–Weiss pressure `p(β) = log 2 + ⨆ m : ℝ, cwPhi β m`. -/
def cwLimPressure (β : ℝ) : ℝ :=
  Real.log 2 + ⨆ m : ℝ, cwPhi β m

/-- Defining equation of `cwLimPressure`. -/
theorem cwLimPressure_def (β : ℝ) :
    cwLimPressure β = Real.log 2 + ⨆ m : ℝ, cwPhi β m := by
  rfl

/-- Evaluating `cwLimPressure β` at any global maximizer of `cwPhi β`. -/
theorem cwLimPressure_eq_of_isMax {β m : ℝ} (hm : IsMaxOn (cwPhi β) Set.univ m) :
    cwLimPressure β = Real.log 2 + cwPhi β m := by
  have hg : IsGreatest (Set.range (cwPhi β)) (cwPhi β m) := by
    refine ⟨⟨m, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hm (Set.mem_univ x)
  rw [cwLimPressure_def, iSup, hg.csSup_eq]

/-- For `β ≥ 0`, `log 2 + cwPhi β m ≤ cwLimPressure β` for all `m : ℝ`. -/
theorem cwPhi_le_cwLimPressure {β : ℝ} (hβ : 0 ≤ β) (m : ℝ) :
    Real.log 2 + cwPhi β m ≤ cwLimPressure β := by
  have hm₀ := cwPhi_isMax_spontMag hβ
  have hle : cwPhi β m ≤ cwPhi β (cwSpontMag β) := hm₀ (Set.mem_univ m)
  rw [cwLimPressure_eq_of_isMax hm₀]
  linarith

/-- In the paramagnetic regime `0 ≤ β ≤ 1`, `cwLimPressure β = log 2`. -/
theorem cwLimPressure_of_le_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    cwLimPressure β = Real.log 2 := by
  rw [cwLimPressure_eq_of_isMax (cwPhi_isMax_zero_of_le_one hβ0 hβ1), cwPhi_zero, add_zero]

/-- For every `β ≥ 0`, `cwLimPressure β = log 2 + cwPhi β (cwSpontMag β)`. -/
theorem cwLimPressure_eq_at_spontMag {β : ℝ} (hβ : 0 ≤ β) :
    cwLimPressure β = Real.log 2 + cwPhi β (cwSpontMag β) :=
  cwLimPressure_eq_of_isMax (cwPhi_isMax_spontMag hβ)

/-- Non-vacuity and phase-transition witness: at the critical point `β = 1`, `cwSpontMag 1 = 0`
and `cwLimPressure 1 = log 2`; in the ferromagnetic phase `β = 2`, `cwSpontMag 2 ∈ (0, 1)` and
`cwLimPressure 2 > log 2`. -/
private example :
    cwSpontMag 1 = 0 ∧ cwLimPressure 1 = Real.log 2 ∧
      0 < cwSpontMag 2 ∧ cwSpontMag 2 < 1 ∧ Real.log 2 < cwLimPressure 2 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hmem := cwSpontMag_mem_Ioo h2
  have hlt : cwPhi 2 0 < cwPhi 2 (cwSpontMag 2) :=
    cwPhi_lt_at_spontMag (by norm_num) (by simpa using hmem.1.ne)
  rw [cwPhi_zero] at hlt
  refine ⟨cwSpontMag_eq_zero_of_le_one le_rfl, cwLimPressure_of_le_one zero_le_one le_rfl,
    hmem.1, hmem.2, ?_⟩
  rw [cwLimPressure_eq_at_spontMag (by norm_num)]
  linarith

end Cslib.MachineLearning.Hopfield.Classical
