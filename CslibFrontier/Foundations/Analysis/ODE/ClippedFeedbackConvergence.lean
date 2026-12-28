/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.ClippedFeedback
import CslibFrontier.Foundations.Analysis.ODE.LinearLyapunov
import CslibFrontier.Foundations.Analysis.ODE.StateSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded solutions with several monotone feedbacks converge to the rest point

Let `x' = A x + B w + f`, `w k = g k (e k - (C x) k)`, with continuous nondecreasing laws, have a
rest point `x₀`. This file proves that a **bounded** solution converges to `x₀`
(`Cslib.ForMathlib.ClippedFeedback.IsMultiplier.tendsto`), from one matrix inequality,
`Cslib.ForMathlib.ClippedFeedback.IsMultiplier`.

Let `s k` be the distance of the argument of law `k` from its value at rest, and `ψ k` the change of
the feedback plus a small conductance `ε k` times `s k`. Then `ψ k` is a strictly increasing
function of `s k`, and the inequality combines three facts about it:

* `ψ s * s ≥ 0`, with the factor `l k ≥ 0`;
* `ψ s * s'` is the derivative of `∫ ψ`, which is nonnegative (Popov), with the factor `q k ≥ 0`;
* for the low-pass filter `η' = σ (ψ s - η)`, the product `(ψ s - η) * s` is at least the
  derivative of `(1 / σ) ∫₀^η ψ⁻¹`, which is nonnegative (a multiplier of Zames and Falb with a
  noncausal first-order kernel), with the factor `h k ≥ 0`.

The storage `P` for `(x - x₀, η)` in the inequality need **not** be positive: the solution is
already known to be bounded, for instance by
`Cslib.ForMathlib.ClippedFeedback.IsStorage.exists_norm_le`, so the whole storage is bounded below.
Asking for a positive `P` would exclude many systems.

The filters exist only in the proof. The proof does not follow a source.
-/

public section

open Set Matrix Filter Topology

namespace Cslib.ForMathlib.ClippedFeedback

/-- If `V` is bounded below and falls at least as fast as `ε ‖x‖ ^ 2`, and `x'` is bounded, then
`x → 0`. -/
private theorem tendsto_zero_of_dissipation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V V' : ℝ → ℝ} {x x' : ℝ → E} {ε K c : ℝ} (hε : 0 < ε) (hV₀ : ∀ t ≥ 0, c ≤ V t)
    (hV : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici 0) t) (hd : ∀ t ≥ 0, V' t ≤ -ε * ‖x t‖ ^ 2)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (x' t) (Ici 0) t) (hK : ∀ t ≥ 0, ‖x' t‖ ≤ K) :
    Tendsto x atTop (𝓝 0) := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 le_rfl)
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro r hr
  -- as long as `‖x‖ ≥ r / 2`, which lasts at least for the time `τ`, `V` falls at the rate `d`
  set τ := r / (2 * (K + 1)) with hτ
  set d := ε * (r / 2) ^ 2
  have hτ₀ : 0 < τ := by positivity
  have hbdd : BddBelow (V '' Ici 0) := ⟨c, forall_mem_image.2 hV₀⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (nonempty_Ici.image V)
    (lt_add_of_pos_right (sInf (V '' Ici 0)) (show 0 < d * τ by positivity))
  have hanti : AntitoneOn V (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (hV t ht).continuousWithinAt)
    (fun t ht => (hV t (interior_subset ht)).mono interior_subset)
    fun t ht => (hd t (interior_subset ht)).trans (by nlinarith [sq_nonneg ‖x t‖])
  refine ⟨T, fun t ht => ?_⟩
  have ht₀ : 0 ≤ t := le_trans hT ht
  rw [Real.dist_0_eq_abs, abs_norm]
  by_contra! hc
  have hsub : Icc t (t + τ) ⊆ Ici 0 := fun s hs => ht₀.trans hs.1
  have hfar (s : ℝ) (hs : s ∈ Icc t (t + τ)) : r / 2 ≤ ‖x s‖ := by
    have h₁ := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hx u (hsub hu)).mono hsub) (fun u hu => hK u (hsub (Ico_subset_Icc_self hu)))
      s hs
    have h₂ : K * (s - t) ≤ r / 2 := by
      refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hs.2) hK₀).trans ?_
      rw [hτ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith [norm_sub_norm_le (x t) (x s), norm_sub_rev (x t) (x s)]
  have hfall := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t (t + τ))
    (f := fun s => V s + d * s) (f' := fun s => V' s + d)
    (fun s hs => ((hV s (hsub hs)).continuousWithinAt.mono hsub).add (by fun_prop))
    (fun s hs => ((hV s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)).add
      (by simpa using (hasDerivWithinAt_id s _).const_mul d))
    (fun s hs => by
      have hs := interior_subset hs
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hfar s hs) 2) hε.le
      simp only [d]
      linarith [hd s (hsub hs)])
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  have h₁ := csInf_le hbdd (mem_image_of_mem V (hsub (right_mem_Icc.2 (by linarith : t ≤ t + τ))))
  have h₂ := hanti hT ht₀ ht
  dsimp only at hfall
  linarith

/-- A low-pass filter of a bounded signal has a bounded solution that starts at zero. -/
private theorem exists_filter {m : Type*} [Fintype m] {σ : m → ℝ} (hσ : ∀ k, 0 < σ k)
    {w : ℝ → m → ℝ} (hw : ContinuousOn w (Ici 0)) {M : ℝ}
    (hM : ∀ t ≥ 0, ‖w t‖ ≤ M) :
    ∃ η : ℝ → m → ℝ, (∀ t ≥ 0, HasDerivWithinAt η (fun k => σ k * (w t k - η t k)) (Ici 0) t) ∧
      ∀ t ≥ 0, ‖η t‖ ≤ M + 1 := by
  classical
  let L : LTISystem m m m := { A := -diagonal σ, B := diagonal σ, C := 0, D := 0 }
  have hL := L.isSolutionOn_Ici 0 hw
  set η : ℝ → m → ℝ := fun t => _ with hη
  have hd (t) (ht : t ≥ 0) : HasDerivWithinAt η (fun k => σ k * (w t k - η t k)) (Ici 0) t :=
    (hL t ht).congr_deriv (funext fun k => by simp [L, mulVec_diagonal, η]; ring)
  have h₀ : η 0 = 0 := by simp [η]
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  refine ⟨η, hd, fun t ht => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => abs_le'.2 ?_⟩
  -- neither sign of a coordinate can pass `M + 1`
  have key {y y' : ℝ → ℝ} (hy₀ : y 0 = 0) (hy : ∀ t ≥ 0, HasDerivWithinAt y (y' t) (Ici 0) t)
      (hneg : ∀ t ≥ 0, y t = M + 1 → y' t < 0) : y t ≤ M + 1 :=
    image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (B := fun _ => M + 1)
      (fun s hs => (hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.2 hs.1)) (by simp only [hy₀]; linarith)
      (fun s => hasDerivAt_const s _) (fun s hs he => hneg s hs.1 he) (right_mem_Icc.2 ht)
  have hwk (s) (hs : s ≥ 0) := abs_le.1 ((norm_le_pi_norm (w s) k).trans (hM s hs))
  refine ⟨key (y := fun s => η s k) (y' := fun s => σ k * (w s k - η s k)) (by simp [h₀])
      (fun s hs => hasDerivWithinAt_pi.1 (hd s hs) k) fun s hs he => ?_,
    key (y := fun s => -η s k) (y' := fun s => -(σ k * (w s k - η s k))) (by simp [h₀])
      (fun s hs => (hasDerivWithinAt_pi.1 (hd s hs) k).neg) fun s hs he => ?_⟩
  · exact mul_neg_of_pos_of_neg (hσ k) (by linarith [(hwk s hs).2])
  · exact neg_neg_of_pos (mul_pos (hσ k) (by linarith [(hwk s hs).1]))

/-! ### The multiplier inequality -/

variable {n m : Type*} [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
  {C : Matrix m n ℝ}

/-- **The multiplier inequality** for the feedbacks of `x' = A x + B u`, where `z` is the distance
from the rest point, `u` the change of the feedbacks from rest, and `w = u - diag ε C z`; see the
module documentation. The matrix `P` need not be positive. -/
structure IsMultiplier (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (P : Matrix (n ⊕ m) (n ⊕ m) ℝ) (ε σ l q h : m → ℝ) (δ : ℝ) : Prop where
  /-- The storage matrix is symmetric. -/
  isSymm : P.IsSymm
  /-- The small conductances are positive. -/
  ε_pos : ∀ k, 0 < ε k
  /-- The rates of the filters are positive. -/
  σ_pos : ∀ k, 0 < σ k
  /-- The factors of `w s` are not negative. -/
  l_nonneg : ∀ k, 0 ≤ l k
  /-- The factors of `w s'` are not negative. -/
  q_nonneg : ∀ k, 0 ≤ q k
  /-- The factors of the filters are not negative. -/
  h_nonneg : ∀ k, 0 ≤ h k
  /-- The margin of the inequality is positive. -/
  δ_pos : 0 < δ
  /-- The inequality, with `z'` the derivative of `z`. -/
  rate_le : ∀ (z z' : n → ℝ) (η u w : m → ℝ), z' = A *ᵥ z + B *ᵥ u →
    (∀ k, w k = u k - ε k * (C *ᵥ z) k) →
    P *ᵥ Sum.elim z η ⬝ᵥ Sum.elim z' (fun k => σ k * (w k - η k)) -
      ∑ k, (q k * (w k * (C *ᵥ z') k) + l k * (w k * (C *ᵥ z) k) +
        h k * ((C *ᵥ z) k * (w k - η k))) ≤ -δ * ‖z‖ ^ 2

/-- The integral from `0` of a nondecreasing function that vanishes there is nonnegative. -/
private theorem integral_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (h₀ : f 0 = 0) (a : ℝ) :
    0 ≤ ∫ r in (0 : ℝ)..a, f r := by
  rcases le_total 0 a with h | h
  · exact intervalIntegral.integral_nonneg h fun r hr => h₀ ▸ hf hr.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg h fun r hr => neg_nonneg.2 (h₀ ▸ hf hr.2)

/-- The derivative of `∫₀ ^ (y t) f`. -/
private theorem hasDerivWithinAt_integral {f y : ℝ → ℝ} (hf : Continuous f) {y' t : ℝ} {s : Set ℝ}
    (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun t => ∫ r in (0 : ℝ)..y t, f r) (f (y t) * y') s t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).comp_hasDerivWithinAt t hy

namespace IsMultiplier

variable {P : Matrix (n ⊕ m) (n ⊕ m) ℝ} {ε σ l q h : m → ℝ} {δ : ℝ}

/-- The storage of the proof, at the distance `z` from the rest point and the filter state `η`. -/
private noncomputable def storage (C : Matrix m n ℝ) (P : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (σ q h : m → ℝ) (ψ : m → ℝ ≃o ℝ) (z : n → ℝ) (η : m → ℝ) : ℝ :=
  Sum.elim z η ⬝ᵥ P *ᵥ Sum.elim z η +
    2 * ∑ k, (q k * ∫ r in (0 : ℝ)..-(C *ᵥ z) k, ψ k r) +
      2 * ∑ k, (h k / σ k * ∫ r in (0 : ℝ)..η k, (ψ k).symm r)

/-- **The storage falls** at least as fast as `2 δ ‖z‖ ^ 2`. -/
private theorem exists_hasDerivWithinAt_storage (H : IsMultiplier A B C P ε σ l q h δ)
    {ψ : m → ℝ ≃o ℝ} (hψ : ∀ k, ψ k 0 = 0) {z : ℝ → n → ℝ} {η : ℝ → m → ℝ} {u w : m → ℝ} {t : ℝ}
    {s : Set ℝ} (hu : ∀ k, w k = u k - ε k * (C *ᵥ z t) k)
    (hw : ∀ k, w k = ψ k (-(C *ᵥ z t) k)) (hz : HasDerivWithinAt z (A *ᵥ z t + B *ᵥ u) s t)
    (hη : HasDerivWithinAt η (fun k => σ k * (w k - η t k)) s t) :
    ∃ V' ≤ -(2 * δ) * ‖z t‖ ^ 2,
      HasDerivWithinAt (fun t => storage C P σ q h ψ (z t) (η t)) V' s t := by
  set z' := A *ᵥ z t + B *ᵥ u
  have hy : HasDerivWithinAt (fun t => (Sum.elim (z t) (η t) : n ⊕ m → ℝ))
      (Sum.elim z' fun k => σ k * (w k - η t k)) s t := hasDerivWithinAt_pi.2 fun i => by
    rcases i with i | k
    exacts [hasDerivWithinAt_pi.1 hz i, hasDerivWithinAt_pi.1 hη k]
  have hC k : HasDerivWithinAt (fun t => -(C *ᵥ z t) k) (-(C *ᵥ z') k) s t :=
    (hasDerivWithinAt_pi.1 ((C.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      hz)) k).neg
  refine ⟨_, ?_, ((Matrix.hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt hy).add
    ((HasDerivWithinAt.fun_sum fun k _ => (hasDerivWithinAt_integral (ψ k).continuous
      (hC k)).const_mul (q k)).const_mul 2)).add
    ((HasDerivWithinAt.fun_sum fun k _ => (hasDerivWithinAt_integral (ψ k).symm.continuous
      (hasDerivWithinAt_pi.1 hη k)).const_mul (h k / σ k)).const_mul 2)⟩
  have hsym (a b : n ⊕ m → ℝ) : a ⬝ᵥ P *ᵥ b = P *ᵥ a ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, H.isSymm.eq]
  rw [hsym (Sum.elim (z t) (η t)), dotProduct_comm (Sum.elim z' _)]
  have h₁ := H.rate_le (z t) z' (η t) u w rfl hu
  -- the products that the inequality estimates
  have h₂ : ∑ k, (q k * (ψ k (-(C *ᵥ z t) k) * -(C *ᵥ z') k) +
      h k / σ k * ((ψ k).symm (η t k) * (σ k * (w k - η t k)))) ≤
      -∑ k, (q k * (w k * (C *ᵥ z') k) + l k * (w k * (C *ᵥ z t) k) +
        h k * ((C *ᵥ z t) k * (w k - η t k))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h₃ : 0 ≤ l k * (w k * -(C *ᵥ z t) k) := mul_nonneg (H.l_nonneg k) (by
      rw [hw]
      rcases le_total 0 (-(C *ᵥ z t) k) with hs | hs
      · exact mul_nonneg (hψ k ▸ (ψ k).monotone hs) hs
      · exact mul_nonneg_of_nonpos_of_nonpos (hψ k ▸ (ψ k).monotone hs) hs)
    have h₄ : (ψ k).symm (η t k) * (w k - η t k) ≤ -(C *ᵥ z t) k * (w k - η t k) := by
      rw [← sub_nonneg, ← sub_mul]
      rcases le_total ((ψ k).symm (η t k)) (-(C *ᵥ z t) k) with hs | hs
      · exact mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 (hw k ▸ (ψ k).symm_apply_le.1 hs))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hs)
          (sub_nonpos.2 (hw k ▸ (ψ k).le_symm_apply.1 hs))
    have h₅ := mul_le_mul_of_nonneg_left h₄ (H.h_nonneg k)
    have h₆ : h k / σ k * ((ψ k).symm (η t k) * (σ k * (w k - η t k))) =
        h k * ((ψ k).symm (η t k) * (w k - η t k)) := by
      have := (H.σ_pos k).ne'
      field_simp
    rw [h₆, ← hw]
    linarith
  rw [Finset.sum_add_distrib] at h₂
  linarith

/-- The multiplier inequality for increasing laws `ψ`, in the coordinates of the distance from the
rest point. -/
private theorem tendsto_zero (H : IsMultiplier A B C P ε σ l q h δ) {ψ : m → ℝ ≃o ℝ}
    (hψ : ∀ k, ψ k 0 = 0) {z : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hu : ∀ t k, u t k = ψ k (-(C *ᵥ z t) k) + ε k * (C *ᵥ z t) k)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (A *ᵥ z t + B *ᵥ u t) (Ici 0) t)
    {M : ℝ} (hM : ∀ t ≥ 0, ‖z t‖ ≤ M) : Tendsto z atTop (𝓝 0) := by
  -- the currents and the filter states are bounded
  let W (y : n → ℝ) (k : m) := ψ k (-(C *ᵥ y) k)
  have hW : Continuous W := continuous_pi fun k => (ψ k).continuous.comp (by fun_prop)
  have hzc : ContinuousOn z (Ici 0) := fun t ht => (hz t ht).continuousWithinAt
  have hmem t (ht : t ≥ 0) : z t ∈ Metric.closedBall 0 M := mem_closedBall_zero_iff.2 (hM t ht)
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : n → ℝ) M).exists_bound_of_continuousOn
    hW.continuousOn
  obtain rfl : u = fun t k => W (z t) k + ε k * (C *ᵥ z t) k := funext fun t => funext (hu t)
  obtain ⟨η, hη, hηN⟩ := exists_filter H.σ_pos (hW.comp_continuousOn hzc) fun t ht =>
    hN _ (hmem t ht)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : n → ℝ) M).exists_bound_of_continuousOn
    (f := fun y => A *ᵥ y + B *ᵥ fun k => W y k + ε k * (C *ᵥ y) k) (by fun_prop)
  obtain ⟨c, hc⟩ := ((isCompact_closedBall (0 : n → ℝ) M).prod
    (isCompact_closedBall (0 : m → ℝ) (N + 1))).exists_bound_of_continuousOn
      (f := fun y => Sum.elim y.1 y.2 ⬝ᵥ P *ᵥ Sum.elim y.1 y.2) (by
        have : Continuous fun y : (n → ℝ) × (m → ℝ) => (Sum.elim y.1 y.2 : n ⊕ m → ℝ) :=
          continuous_pi fun i => by
            rcases i with i | k <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
        fun_prop)
  choose! V' hV' hV using fun t (ht : t ≥ 0) =>
    H.exists_hasDerivWithinAt_storage hψ (w := W (z t)) (fun _ => by ring) (fun _ => rfl)
      (hz t ht) (hη t ht)
  refine tendsto_zero_of_dissipation (mul_pos two_pos H.δ_pos) (c := -c) (fun t ht => ?_) hV hV' hz
    fun t ht => hK _ (hmem t ht)
  have h₁ := (abs_le.1 (hc (z t, η t) ⟨hmem t ht, mem_closedBall_zero_iff.2 (hηN t ht)⟩)).1
  have h₂ : 0 ≤ ∑ k, q k * ∫ r in (0 : ℝ)..-(C *ᵥ z t) k, ψ k r := Finset.sum_nonneg fun k _ =>
    mul_nonneg (H.q_nonneg k) (integral_nonneg_of_monotone (ψ k).monotone (hψ k) _)
  have h₃ : 0 ≤ ∑ k, h k / σ k * ∫ r in (0 : ℝ)..η t k, (ψ k).symm r :=
    Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (H.h_nonneg k) (H.σ_pos k).le)
      (integral_nonneg_of_monotone (ψ k).symm.monotone (by
        rw [OrderIso.symm_apply_eq, hψ]) _)
  simp only [storage]
  linarith

/-- **A bounded solution converges to the rest point.** -/
theorem tendsto (H : IsMultiplier A B C P ε σ l q h δ) {g : m → ℝ → ℝ}
    (hg : ∀ k, Monotone (g k)) (hc : ∀ k, Continuous (g k)) {f : n → ℝ} {e : m → ℝ} {x₀ : n → ℝ}
    (hx₀ : field A B C g f e x₀ = 0) {x : ℝ → n → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (field A B C g f e (x t)) (Ici 0) t) {M : ℝ}
    (hM : ∀ t ≥ 0, ‖x t‖ ≤ M) : Tendsto x atTop (𝓝 x₀) := by
  -- the change of the current from rest, plus the conductance `ε k`
  let a k := e k - (C *ᵥ x₀) k
  let φ k (s : ℝ) := g k (a k + s) - g k (a k) + ε k * s
  have hφm k : StrictMono (φ k) := fun s t hst => add_lt_add_of_le_of_lt
    (sub_le_sub_right (hg k (by linarith)) _) (mul_lt_mul_of_pos_left hst (H.ε_pos k))
  have hφc k : Continuous (φ k) := by have := hc k; fun_prop
  have hφs k : Function.Surjective (φ k) := by
    have hε := H.ε_pos k
    refine (hφc k).surjective (tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hε))
      (tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hε))
    · filter_upwards [eventually_ge_atTop 0] with s hs
      simpa [φ] using hg k (le_add_of_nonneg_right hs)
    · filter_upwards [eventually_le_atBot 0] with s hs
      simpa [φ] using hg k (add_le_of_nonpos_right hs)
  let ψ k : ℝ ≃o ℝ := (hφm k).orderIsoOfSurjective (φ k) (hφs k)
  suffices h : Tendsto (fun t => x t - x₀) atTop (𝓝 0) by simpa using h.add_const x₀
  refine H.tendsto_zero (ψ := ψ)
    (u := fun t k => g k (e k - (C *ᵥ x t) k) - g k (e k - (C *ᵥ x₀) k)) (by simp [ψ, φ])
    (fun t k => ?_) (fun t ht => ((hx t ht).sub_const x₀).congr_deriv ?_) (M := M + ‖x₀‖)
    fun t ht => (norm_sub_le _ _).trans (add_le_add_left (hM t ht) _)
  · simp only [ψ, StrictMono.coe_orderIsoOfSurjective, φ, a, mulVec_sub, Pi.sub_apply]
    ring_nf
  · rw [← sub_zero (field A B C g f e (x t)), ← hx₀]
    simp only [field]
    rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, ← mulVec_sub]
    rfl

end IsMultiplier

end Cslib.ForMathlib.ClippedFeedback
