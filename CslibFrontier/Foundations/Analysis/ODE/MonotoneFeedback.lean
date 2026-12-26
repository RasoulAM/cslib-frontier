/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/MonotoneFeedback.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.PositiveReal
import CslibFrontier.Foundations.Analysis.ODE.ForwardExistence
import CslibFrontier.Foundations.Analysis.ODE.LinearLyapunov
import CslibFrontier.Foundations.Analysis.Normed.Coercive

/-!
# Existence for linear systems with a monotone feedback

Let `S` be a system `x' = A x + B w`, `y = C x + D w` with one input and one output, and close it
by a nondecreasing law: `w = g t (e t - y)`. The feedback never supplies energy to the difference
of two solutions. If the positive-real matrix of `S` with `A + α`, `α > 0`, is negative
semidefinite for some `P ≻ 0`, the storage `xᵀ P x` of the difference decays
(`dotProduct_mulVec_le_exp_of_positiveReal`). This module proves that the solutions exist, for
which the matrix of `S` itself is enough, and that with `α > 0` one of them is constant:

* `Cslib.ForMathlib.LTISystem.exists_isSolution_monotoneFeedback`: from every start, on all of
  `[0, ∞)`, for a law that is Lipschitz on bounded intervals and continuous in time
  (`Cslib.ForMathlib.IsRegularLaw`), with a continuous forcing and offset;
* `Cslib.ForMathlib.LTISystem.exists_steady_monotoneFeedback`: a constant solution, for a
  continuous law, a constant forcing and a constant offset.

**The feedthrough.** `w` appears on both sides of `w = g t (e t - C x - D w)`. The certificate gives
`D ≥ 0`, and then the equation has a solution that is again a regular law of `e t - C x`
(`Cslib.ForMathlib.IsRegularLaw.exists_resolvent`).

**Global existence.** The field is only locally Lipschitz. The storage `V` of a solution
obeys `V' ≤ V + C` on `[0, T]`, where `C` comes from the forcing and the feedback at the state
`0`. This bounds every solution on `[0, T]` and rules out escape in finite time
(`Cslib.ForMathlib.exists_hasDerivWithinAt_Ici_of_bounded`).

**The steady state.** `A` is invertible, so the constant solutions reduce to one scalar equation
`w = g (η - r w)`, where the certificate gives `r = D - C A⁻¹ B ≥ 0`.
-/

public section

open Set Matrix Metric Filter Topology
open scoped NNReal

namespace Cslib.ForMathlib

/-- **A regular feedback law** `w = g t v` on `t ≥ 0`: nondecreasing in `v`, continuous in `t`, and
Lipschitz in `v` on every bounded interval, uniformly over bounded times. -/
structure IsRegularLaw (g : ℝ → ℝ → ℝ) : Prop where
  /-- The law is nondecreasing. -/
  monotone : ∀ t ≥ 0, Monotone (g t)
  /-- The law is continuous in time at each voltage. -/
  continuousOn : ∀ v, ContinuousOn (g · v) (Ici 0)
  /-- The law is Lipschitz on bounded intervals, uniformly over bounded times. -/
  lipschitz : ∀ R : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 R, LipschitzOnWith K (g t) (Icc (-R) R)

/-! ### A resistance in the loop -/

/-- For a continuous nondecreasing `g` and `r ≥ 0`, the equation `w = g (η - r w)` has a
solution. -/
theorem exists_eq_apply_sub_mul {g : ℝ → ℝ} (hg : Monotone g) (hc : Continuous g) {r : ℝ}
    (hr : 0 ≤ r) (η : ℝ) : ∃ w, w = g (η - r * w) := by
  -- `v + r g v` takes the value `η` between `η - r (g η)⁺`-like bounds
  have hcont : Continuous fun v => v + r * g v := by fun_prop
  obtain ⟨v, hv⟩ : ∃ v, v + r * g v = η := by
    have h₁ : min η (η - r * g η) + r * g (min η (η - r * g η)) ≤ η := by
      rcases le_total η (η - r * g η) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]
        have := mul_le_mul_of_nonneg_left (hg h) hr
        linarith
    have h₂ : η ≤ max η (η - r * g η) + r * g (max η (η - r * g η)) := by
      rcases le_total η (η - r * g η) with h | h
      · rw [max_eq_right h]
        have := mul_le_mul_of_nonneg_left (hg h) hr
        linarith
      · rw [max_eq_left h]; linarith
    exact mem_range_of_exists_le_of_exists_ge hcont ⟨_, h₁⟩ ⟨_, h₂⟩
  exact ⟨g v, by rw [← hv]; ring_nf⟩

/-- **The voltage left for the law is no steeper than the drive.** If `w = g (η - r w)`, then
`η - r w` is within `|η - (v₀ + r g v₀)|` of every `v₀`. -/
private theorem abs_sub_le_of_eq_apply {g : ℝ → ℝ} (hg : Monotone g) {r : ℝ} (hr : 0 ≤ r)
    {η w : ℝ} (hw : w = g (η - r * w)) (v₀ : ℝ) :
    |η - r * w - v₀| ≤ |η - (v₀ + r * g v₀)| := by
  rcases le_total v₀ (η - r * w) with h | h
  · have := mul_le_mul_of_nonneg_left (hg h) hr
    rw [← hw] at this
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left (hg h) hr
    rw [← hw] at this
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    exact le_trans (by linarith) (neg_le_abs _)

namespace IsRegularLaw

variable {g : ℝ → ℝ → ℝ} (hg : IsRegularLaw g)

include hg

/-- A regular law evaluated along a continuous voltage is continuous. -/
theorem continuousOn_apply {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 0)) :
    ContinuousOn (fun t => g t (v t)) (Ici 0) := fun t ht => by
  set R := max (t + 1) (|v t| + 1)
  obtain ⟨K, hK⟩ := hg.lipschitz R
  have hmem : ∀ᶠ s in 𝓝[Ici 0] t, s ∈ Icc 0 R ∧ v s ∈ Icc (-R) R := by
    have h₁ : ∀ᶠ s in 𝓝[Ici 0] t, |v s| < |v t| + 1 :=
      (hv t ht).abs.eventually_lt_const (lt_add_one _)
    filter_upwards [self_mem_nhdsWithin, h₁,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))] with s hs h₁ h₂
    exact ⟨⟨hs, (le_of_lt h₂).trans (le_max_left _ _)⟩,
      abs_le.1 (h₁.le.trans (le_max_right _ _))⟩
  have ht' : v t ∈ Icc (-R) R := (hmem.self_of_nhdsWithin ht).2
  have hlim : Tendsto (fun s => K * dist (v s) (v t) + dist (g s (v t)) (g t (v t)))
      (𝓝[Ici 0] t) (𝓝 0) := by
    simpa using ((tendsto_iff_dist_tendsto_zero.1 (hv t ht)).const_mul (K : ℝ)).add
      (tendsto_iff_dist_tendsto_zero.1 (hg.continuousOn (v t) t ht))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hmem.mono fun s hs => ?_) hlim)
  exact (dist_triangle _ (g s (v t)) _).trans
    (add_le_add_left ((hK s hs.1).dist_le_mul _ hs.2 _ ht') _)

/-- A regular law is continuous in the voltage. -/
theorem continuous {t : ℝ} (ht : 0 ≤ t) : Continuous (g t) :=
  continuous_iff_continuousAt.2 fun v => by
    obtain ⟨K, hK⟩ := hg.lipschitz (max t (|v| + 1))
    refine (hK t ⟨ht, le_max_left _ _⟩).continuousOn.continuousAt (Icc_mem_nhds ?_ ?_) <;>
      linarith [neg_abs_le v, le_abs_self v, le_max_right t (|v| + 1)]

/-- **A regular law with a resistance `r ≥ 0` in the loop** is a regular law: the solution
`w = G t η` of `w = g t (η - r w)`. -/
theorem exists_resolvent {r : ℝ} (hr : 0 ≤ r) :
    ∃ G : ℝ → ℝ → ℝ, IsRegularLaw G ∧ ∀ t ≥ 0, ∀ η, G t η = g t (η - r * G t η) := by
  have h (t η : ℝ) : ∃ w, 0 ≤ t → w = g t (η - r * w) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨w, hw⟩ := exists_eq_apply_sub_mul (hg.monotone t ht) (hg.continuous ht) hr η
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose G hG using h
  have hV {t : ℝ} (ht : 0 ≤ t) (η v₀ : ℝ) := abs_sub_le_of_eq_apply (hg.monotone t ht) hr
    (hG t η ht) v₀
  have hlip {t : ℝ} (ht : 0 ≤ t) (η η' : ℝ) :
      |(η - r * G t η) - (η' - r * G t η')| ≤ |η - η'| := by
    simpa only [← hG t η' ht, sub_add_cancel] using hV ht η (η' - r * G t η')
  refine ⟨G, ⟨fun t ht η η' hη => ?_, fun η => ?_, fun R => ?_⟩, fun t ht η => hG t η ht⟩
  · rw [hG t η ht, hG t η' ht]
    refine hg.monotone t ht (not_lt.1 fun hlt => ?_)
    have := mul_le_mul_of_nonneg_left (hg.monotone t ht hlt.le) hr
    rw [← hG t _ ht, ← hG t _ ht] at this
    linarith
  · refine (hg.continuousOn_apply (v := fun t => η - r * G t η) fun t ht => ?_).congr
      fun t ht => hG t η ht
    have hlim : Tendsto (fun s => |η - (η - r * G t η + r * g s (η - r * G t η))|)
        (𝓝[Ici 0] t) (𝓝 0) := by
      have := ((((hg.continuousOn (η - r * G t η) t ht).const_mul r).const_add
        (η - r * G t η)).const_sub η).abs
      beta_reduce at this
      rwa [← hG t η ht, sub_add_cancel, sub_self, abs_zero] at this
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (eventually_mem_nhdsWithin.mono fun s hs => hV hs η _) hlim)
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hg.continuousOn 0).mono
      (Icc_subset_Ici_self (a := R) (b := 0)))
    obtain ⟨K, hK⟩ := hg.lipschitz (R + r * B)
    refine ⟨K, fun t ht => LipschitzOnWith.of_dist_le_mul fun η hη η' hη' => ?_⟩
    have hB' : r * |g t 0| ≤ r * B := mul_le_mul_of_nonneg_left (hB t ht) hr
    have hmem {η : ℝ} (hη : η ∈ Icc (-R) R) :
        η - r * G t η ∈ Icc (-(R + r * B)) (R + r * B) := by
      refine abs_le.1 ?_
      have h₁ := hV ht.1 η 0
      rw [sub_zero, zero_add] at h₁
      have h₂ := abs_sub η (r * g t 0)
      rw [abs_mul, abs_of_nonneg hr] at h₂
      linarith [abs_le.2 hη]
    have hR : t ∈ Icc 0 (R + r * B) :=
      ⟨ht.1, ht.2.trans (by linarith [mul_nonneg hr (abs_nonneg (g t 0))])⟩
    rw [hG t η ht.1, hG t η' ht.1]
    exact ((hK t hR).dist_le_mul _ (hmem hη) _ (hmem hη')).trans
      (mul_le_mul_of_nonneg_left (hlip ht.1 η η') K.coe_nonneg)

end IsRegularLaw

/-! ### Systems with a monotone feedback -/

namespace LTISystem

variable {n : Type*} [Fintype n] {S : LTISystem n (Fin 1) (Fin 1)}
  {P : Matrix n n ℝ} {g : ℝ → ℝ → ℝ}

/-- The direct feedthrough of a system with a positive-real certificate is a resistance. -/
theorem feedthrough_nonneg_of_positiveReal (hM : (-positiveRealMatrix S P).PosSemidef) :
    0 ≤ S.D 0 0 := by
  have := storage_rate_le_of_positiveReal hM 0 (fun _ => 1)
  simpa [mulVec, dotProduct] using this

/-- The field of the loop, for the law `G` with the feedthrough solved. -/
private def field (S : LTISystem n (Fin 1) (Fin 1)) (G : ℝ → ℝ → ℝ) (f : ℝ → n → ℝ) (e : ℝ → ℝ)
    (t : ℝ) (x : n → ℝ) : n → ℝ :=
  S.A *ᵥ x + S.B *ᵥ (fun _ => G t (e t - (S.C *ᵥ x) 0)) + f t

variable {f : ℝ → n → ℝ} {e : ℝ → ℝ}

private theorem continuousOn_field (hg : IsRegularLaw g) (hf : ContinuousOn f (Ici 0))
    (he : ContinuousOn e (Ici 0)) (x : n → ℝ) : ContinuousOn (field S g f e · x) (Ici 0) := by
  have h := hg.continuousOn_apply (he.sub (continuousOn_const (c := (S.C *ᵥ x) 0)))
  exact (continuousOn_const.add ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn
    (continuousOn_pi.2 fun _ => h))).add hf

private theorem lipschitz_field (hg : IsRegularLaw g) (he : ContinuousOn e (Ici 0)) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 R, LipschitzOnWith K (field S g f e t) (closedBall 0 R) := by
  obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.mono (Icc_subset_Ici_self (a := R) (b := 0)))
  let LA := S.A.mulVecLin.toContinuousLinearMap
  let LB := S.B.mulVecLin.toContinuousLinearMap.comp (.pi fun _ => .id ℝ ℝ)
  let LC := (ContinuousLinearMap.proj 0).comp S.C.mulVecLin.toContinuousLinearMap
  obtain ⟨K, hK⟩ := hg.lipschitz (max R (E + ‖LC‖ * R))
  refine ⟨_, fun t ht => (LA.lipschitzWith.lipschitzOnWith.add
    (LB.lipschitzWith.comp_lipschitzOnWith ((hK t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩).comp
      ((LipschitzWith.const (e t)).sub LC.lipschitzWith).lipschitzOnWith fun x hx => ?_))).add
        (LipschitzWith.const (f t)).lipschitzOnWith⟩
  exact abs_le.1 (((abs_sub _ _).trans (add_le_add (hE t ht)
    (LC.le_opNorm_of_le (mem_closedBall_zero_iff.1 hx)))).trans (le_max_right _ _))

/-- With `w₀` the feedback at the state `0` and `h = B w₀ + f`, the storage `V = xᵀ P x` of a
solution of the loop obeys `V' ≤ V + hᵀ P h`. -/
private theorem storage_rate_le (hg : IsRegularLaw g) (hP : P.PosSemidef)
    (hM : (-positiveRealMatrix S P).PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (x f : n → ℝ) (e w w₀ : ℝ) (hw : w = g t (e - (S.C *ᵥ x) 0 - S.D 0 0 * w))
    (hw₀ : w₀ = g t (e - S.D 0 0 * w₀)) :
    (S.A *ᵥ x + S.B *ᵥ (fun _ => w) + f) ⬝ᵥ P *ᵥ x +
        x ⬝ᵥ P *ᵥ (S.A *ᵥ x + S.B *ᵥ (fun _ => w) + f) ≤
      x ⬝ᵥ P *ᵥ x + (S.B *ᵥ (fun _ => w₀) + f) ⬝ᵥ P *ᵥ (S.B *ᵥ (fun _ => w₀) + f) := by
  set h := S.B *ᵥ (fun _ => w₀) + f
  have hsplit : S.A *ᵥ x + S.B *ᵥ (fun _ => w) + f =
      S.A *ᵥ x + S.B *ᵥ (fun _ => w - w₀) + h := by
    rw [show (fun _ : Fin 1 => w - w₀) = (fun _ => w) - fun _ => w₀ from rfl, mulVec_sub]
    simp only [h]
    abel
  have h₁ := storage_rate_le_of_positiveReal hM x (fun _ => w - w₀)
  have h₂ : (w - w₀) * ((S.C *ᵥ x) 0 + S.D 0 0 * (w - w₀)) ≤ 0 := by
    rcases le_total (e - (S.C *ᵥ x) 0 - S.D 0 0 * w) (e - S.D 0 0 * w₀) with hv | hv
    all_goals
      have := hg.monotone t ht hv
      rw [← hw, ← hw₀] at this
      nlinarith
  have h₃ : ((fun _ => w - w₀) : Fin 1 → ℝ) ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ fun _ => w - w₀) ≤ 0 := by
    simpa [dotProduct, mulVec] using h₂
  have h₄ := hP.dotProduct_mulVec_nonneg (x - h)
  rw [hsplit]
  simp only [star_trivial, mulVec_sub, mulVec_add, dotProduct_sub, sub_dotProduct,
    dotProduct_add, add_dotProduct] at h₁ h₃ h₄ ⊢
  linarith

/-- **Existence for systems with a monotone feedback.** Let `S` have one input and one output, and
let its positive-real matrix be negative semidefinite for some `P ≻ 0`. For a regular law `g`, a
forcing `f` and an offset `e` continuous on `[0, ∞)`, the loop `x' = A x + B w + f t`,
`w = g t (e t - (C x + D w))` has a solution on `[0, ∞)` from every start, with `w` continuous. -/
theorem exists_isSolution_monotoneFeedback (hg : IsRegularLaw g) (hP : P.PosDef)
    (hM : (-positiveRealMatrix S P).PosSemidef)
    (hf : ContinuousOn f (Ici 0)) (he : ContinuousOn e (Ici 0)) (x₀ : n → ℝ) :
    ∃ (x : ℝ → n → ℝ) (w : ℝ → ℝ), x 0 = x₀ ∧ ContinuousOn w (Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt x (S.A *ᵥ x t + S.B *ᵥ (fun _ => w t) + f t) (Ici 0) t ∧
        w t = g t (e t - (S.C *ᵥ x t + S.D *ᵥ fun _ => w t) 0) := by
  obtain ⟨G, hG, hGg⟩ := hg.exists_resolvent (feedthrough_nonneg_of_positiveReal hM)
  obtain ⟨m, hm, hmP⟩ := exists_pos_forall_mul_sq_norm_le (f := fun y => y ⬝ᵥ P *ᵥ y)
    (by fun_prop) (fun c y => by simp [mulVec_smul]; ring)
    (fun y hy => by simpa using hP.dotProduct_mulVec_pos hy)
  let h t := S.B *ᵥ (fun _ => G t (e t)) + f t
  have hh : ContinuousOn (fun t => h t ⬝ᵥ P *ᵥ h t) (Ici 0) := by
    have : ContinuousOn h (Ici 0) := ((continuous_const.matrix_mulVec
      continuous_id).comp_continuousOn (continuousOn_pi.2 fun _ => hG.continuousOn_apply he)).add hf
    exact ContinuousOn.dotProduct this
      ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn this)
  obtain ⟨x, hx₀, hx⟩ := exists_hasDerivWithinAt_Ici_of_bounded (x₀ := x₀)
    (continuousOn_field (S := S) hG hf he) (lipschitz_field (S := S) (f := f) hG he) fun T => by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hh.mono (Icc_subset_Ici_self (a := T) (b := 0)))
      refine ⟨Real.sqrt (Real.exp T * (x₀ ⬝ᵥ P *ᵥ x₀ + C) / m), fun s hs x hx₀ hx => ?_⟩
      have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC s hs)
      have hd t (ht : t ∈ Icc 0 s) := ((Real.hasDerivAt_exp (-t)).comp t
        (hasDerivAt_neg t)).hasDerivWithinAt.fun_mul
          ((hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt (P := P) (hx t ht)).add_const C)
      have hV := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
        (fun t ht => by
          have ht := interior_subset ht
          have h₁ := storage_rate_le hg hP.posSemidef hM ht.1 (x t) (f t) (e t) _ _
            (hGg t ht.1 (e t - (S.C *ᵥ x t) 0)) (hGg t ht.1 (e t))
          have h₂ := (le_abs_self _).trans (hC t ⟨ht.1, ht.2.trans hs.2⟩)
          simp only [field, Function.comp_apply] at h₁ h₂ ⊢
          nlinarith [Real.exp_pos (-t)]) (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1) hs.1
      simp only [hx₀, Function.comp_apply, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at hV
      rw [inv_mul_le_iff₀ (Real.exp_pos s)] at hV
      refine Real.le_sqrt_of_sq_le ((le_div_iff₀' hm).2 ((hmP _).trans ?_))
      have := hP.posSemidef.dotProduct_mulVec_nonneg x₀
      rw [star_trivial] at this
      linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2) (add_nonneg this hC₀)]
  refine ⟨x, fun t => G t (e t - (S.C *ᵥ x t) 0), hx₀, hG.continuousOn_apply (he.sub ?_),
    fun t ht => ⟨hx t ht, ?_⟩⟩
  · exact (continuous_apply 0).comp_continuousOn ((continuous_const.matrix_mulVec
      continuous_id).comp_continuousOn fun t ht => (hx t ht).continuousWithinAt)
  · refine (hGg t ht _).trans (congrArg (g t) ?_)
    simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_one]
    ring

/-- **The steady state of a system with a monotone feedback.** Let the positive-real matrix of `S`
with `A + α`, `α > 0`, be negative semidefinite for some `P ≻ 0`. For a continuous nondecreasing
`g`, a constant solution of `x' = A x + B w + f`, `w = g (e - (C x + D w))` exists for every
constant `f` and `e`. -/
theorem exists_steady_monotoneFeedback [DecidableEq n] {α : ℝ} {g : ℝ → ℝ} (hg : Monotone g)
    (hc : Continuous g) (hP : P.PosDef) (hα : 0 < α)
    (hM : (-positiveRealMatrix { S with A := S.A + α • 1 } P).PosSemidef) (f : n → ℝ) (e : ℝ) :
    ∃ (x : n → ℝ) (w : ℝ), S.A *ᵥ x + S.B *ᵥ (fun _ => w) + f = 0 ∧
      w = g (e - (S.C *ᵥ x + S.D *ᵥ fun _ => w) 0) := by
  have hinj : Function.Injective S.A.mulVec := by
    refine (injective_iff_map_eq_zero S.A.mulVecLin).2 fun x hx => ?_
    by_contra hne
    have h := storage_rate_le_of_positiveReal hM x 0
    have hx' : S.A *ᵥ x = 0 := hx
    have h₀ := hP.dotProduct_mulVec_pos hne
    simp only [add_mulVec, hx', smul_mulVec, one_mulVec, mulVec_zero, zero_add, add_zero,
      smul_dotProduct, mulVec_smul, dotProduct_smul, zero_dotProduct, smul_eq_mul, mul_zero,
      star_trivial] at h h₀
    nlinarith
  have hsurj := (mulVec_surjective_iff_isUnit).2 (mulVec_injective_iff_isUnit.1 hinj)
  obtain ⟨x₁, h₁⟩ := hsurj (-(S.B *ᵥ fun _ => 1))
  obtain ⟨x₂, h₂⟩ := hsurj (-f)
  -- the resistance that the feedback sees at rest
  have hr : 0 ≤ (S.C *ᵥ x₁) 0 + S.D 0 0 := by
    have h := storage_rate_le_of_positiveReal hM x₁ (fun _ => 1)
    have h₀ := hP.posSemidef.dotProduct_mulVec_nonneg x₁
    have h₃ : (S.A + α • 1) *ᵥ x₁ + S.B *ᵥ (fun _ => 1) = α • x₁ := by
      rw [add_mulVec, h₁, smul_mulVec, one_mulVec]; abel
    simp only [h₃, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.add_apply, star_trivial] at h h₀ ⊢
    nlinarith
  obtain ⟨w, hw⟩ := exists_eq_apply_sub_mul hg hc hr (e - (S.C *ᵥ x₂) 0)
  have hB : S.B *ᵥ (fun _ => w) = w • S.B *ᵥ fun _ => 1 := by
    rw [← mulVec_smul]; congr 1; ext; simp
  refine ⟨x₂ + w • x₁, w, ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul, h₁, h₂, hB, smul_neg]; abel
  · conv_lhs => rw [hw]
    congr 1
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mulVec, dotProduct, Fin.sum_univ_one]
    ring

end LTISystem

end Cslib.ForMathlib
