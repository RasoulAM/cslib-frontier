/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/ForwardExistence.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.ODE.ExistUnique
import CslibFrontier.Foundations.Topology.FirstContact

/-!
# Forward solutions of time-dependent equations from an a priori bound

For `ẋ = F t x` on `ℝᵐ` with `F` continuous in time and Lipschitz in the state, uniformly on
bounded sets of times and states, a solution from `x₀` exists on all of `[0, ∞)` as soon as every
solution from `x₀` on an interval `[0, S]` obeys a bound that depends only on an upper bound of
`S` (`exists_hasDerivWithinAt_Ici_of_bounded`): the solution cannot leave every bounded set in
finite time. Mathlib's Picard–Lindelöf theorem is applied, on each `[0, T]`, to the field evaluated
at the state clipped to a large box; the bound and the first-exit-time argument show that the
clipping is never active. Such solutions are unique, also in any normed space
(`eqOn_Icc_of_hasDerivWithinAt`).
-/

public section

open Set Metric Filter Topology
open scoped NNReal

namespace Cslib.ForMathlib

variable {ι : Type*} [Fintype ι] {F : ℝ → (ι → ℝ) → ι → ℝ} {x₀ : ι → ℝ}

/-- The state clipped to the box `[-R, R]ᵐ`. -/
private def clip (R : ℝ) (x : ι → ℝ) : ι → ℝ := fun i => max (-R) (min R (x i))

private theorem lipschitzWith_clip (R : ℝ) : LipschitzWith 1 (clip (ι := ι) R) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    refine fun i => le_trans ?_ (dist_le_pi_dist x y i)
    simpa [clip] using ((LipschitzWith.id.const_min R).const_max (-R)).dist_le_mul (x i) (y i)

private theorem norm_clip_le {R : ℝ} (hR : 0 ≤ R) (x : ι → ℝ) : ‖clip R x‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).2 fun i => abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq {R : ℝ} {x : ι → ℝ} (h : ‖x‖ ≤ R) : clip R x = x :=
  funext fun i => by
    have := abs_le.1 ((norm_le_pi_norm x i).trans h)
    rw [clip, min_eq_right this.2, max_eq_right this.1]

/-- **Uniqueness.** Two solutions on `[0, T]` with the same initial value agree there. -/
theorem eqOn_Icc_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E}
    (hl : ∀ R : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 R, LipschitzOnWith K (F t) (closedBall 0 R))
    {T : ℝ} {x y : ℝ → E} (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F t (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F t (y t)) (Icc 0 T) t) (h₀ : x 0 = y 0) :
    EqOn x y (Icc 0 T) := by
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  obtain ⟨R₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨R₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  set R := max T (max R₁ R₂)
  obtain ⟨K, hK⟩ := hl R
  have hd {z : ℝ → E} (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F t (z t)) (Icc 0 T) t) :
      ∀ t ∈ Ico 0 T, HasDerivWithinAt z (F t (z t)) (Ici t) t := fun t ht =>
    (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall 0 R)
    (fun t ht => hK t ⟨ht.1, ht.2.le.trans (le_max_left _ _)⟩) hxc (hd hx)
    (fun t ht => mem_closedBall_zero_iff.2 ((h₁ t (Ico_subset_Icc_self ht)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))) hyc (hd hy)
    (fun t ht => mem_closedBall_zero_iff.2 ((h₂ t (Ico_subset_Icc_self ht)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) h₀

/-- The field with the state clipped has a solution on `[0, T]`. -/
private theorem exists_clipped {R T : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hTR : T ≤ R)
    (hc : ∀ x, ContinuousOn (F · x) (Ici 0)) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc 0 R, LipschitzOnWith K (F t) (closedBall 0 R)) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F t (clip R (x t))) (Icc 0 T) t := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hc 0).mono
    (Icc_subset_Ici_self (a := T) (b := 0)))
  have hmem (x : ι → ℝ) : clip R x ∈ closedBall 0 R :=
    mem_closedBall_zero_iff.2 (norm_clip_le hR x)
  have hbound : ∀ t ∈ Icc 0 T, ∀ x, ‖F t (clip R x)‖ ≤ (B.toNNReal + K * R.toNNReal : ℝ≥0) := by
    intro t ht x
    have h₁ := (hK t ⟨ht.1, ht.2.trans hTR⟩).norm_sub_le (hmem x) (mem_closedBall_self hR)
    rw [sub_zero] at h₁
    have h₂ := norm_sub_norm_le (F t (clip R x)) (F t 0)
    have h₃ := mul_le_mul_of_nonneg_left (norm_clip_le hR x) K.coe_nonneg
    push_cast [Real.coe_toNNReal R hR]
    linarith [hB t ht, Real.le_coe_toNNReal B]
  have hpl : IsPicardLindelof (fun t x => F t (clip R x)) ⟨0, left_mem_Icc.2 hT⟩ x₀
      ((B.toNNReal + K * R.toNNReal) * T.toNNReal) 0 (B.toNNReal + K * R.toNNReal) K :=
    { lipschitzOnWith := fun t ht x _ y _ => by
        have := (hK t ⟨ht.1, ht.2.trans hTR⟩ (hmem x) (hmem y)).trans
          (mul_le_mul_right (lipschitzWith_clip R x y) _)
        simpa using this
      continuousOn := fun x _ => (hc _).mono Icc_subset_Ici_self
      norm_le := fun t ht x _ => hbound t ht x
      mul_max_le := by simp [hT] }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A solution on `[0, T]`. -/
private theorem exists_Icc (hc : ∀ x, ContinuousOn (F · x) (Ici 0))
    (hl : ∀ R : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 R, LipschitzOnWith K (F t) (closedBall 0 R))
    (hb : ∀ T : ℝ, ∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ x : ℝ → ι → ℝ, x 0 = x₀ →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt x (F t (x t)) (Icc 0 s) t) → ‖x s‖ ≤ R)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F t (x t)) (Icc 0 T) t := by
  obtain ⟨R₀, hR₀⟩ := hb T
  set R := max T (max R₀ ‖x₀‖) + 1
  have hTR : T ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hR0 : R₀ < R := lt_add_of_le_of_pos ((le_max_left _ _).trans (le_max_right _ _)) one_pos
  have hx0 : ‖x₀‖ < R := lt_add_of_le_of_pos ((le_max_right _ _).trans (le_max_right _ _)) one_pos
  obtain ⟨K, hK⟩ := hl R
  obtain ⟨x, hx₀, hx⟩ := exists_clipped (x₀ := x₀) hT (hT.trans hTR) hTR hc hK
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hlt : ∀ t ∈ Icc 0 T, ‖x t‖ < R := fun t ht => by
    have h := ContinuousOn.lt_of_firstExit (f := fun t => ‖x (min t T)‖) (δ := R)
      (hxc.norm.comp (by fun_prop) fun s hs => ⟨le_min hs hT, min_le_right _ _⟩)
      (by simpa [hT, hx₀] using hx0.le) (fun u hu hle => ?_) ht.1
    · simpa [ht.2] using h
    · have hsub : Icc 0 (min u T) ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_right _ _)
      refine (hR₀ _ ⟨le_min hu hT, min_le_right _ _⟩ x hx₀ fun s hs => ?_).trans_lt hR0
      have := hle s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      rw [min_eq_left (hsub hs).2] at this
      simpa only [clip_eq this] using (hx s (hsub hs)).mono hsub
  exact ⟨x, hx₀, fun t ht => by simpa only [clip_eq (hlt t ht).le] using hx t ht⟩

/-- **Global forward existence from an a priori bound.** -/
theorem exists_hasDerivWithinAt_Ici_of_bounded (hc : ∀ x, ContinuousOn (F · x) (Ici 0))
    (hl : ∀ R : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 R, LipschitzOnWith K (F t) (closedBall 0 R))
    (hb : ∀ T : ℝ, ∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ x : ℝ → ι → ℝ, x 0 = x₀ →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt x (F t (x t)) (Icc 0 s) t) → ‖x s‖ ≤ R) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt x (F t (x t)) (Ici 0) t := by
  choose α hα₀ hα using fun n : ℕ => exists_Icc hc hl hb (T := n + 1) (by positivity)
  have hagree (m n : ℕ) (hmn : m ≤ n) : EqOn (α m) (α n) (Icc 0 (m + 1)) := by
    have hsub : Icc (0 : ℝ) (m + 1) ⊆ Icc 0 (n + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact eqOn_Icc_of_hasDerivWithinAt hl (hα m)
      (fun t ht => (hα n t (hsub ht)).mono hsub) ((hα₀ m).trans (hα₀ n).symm)
  refine ⟨fun t => α ⌊t⌋₊ t, by simpa using hα₀ 0, fun t ht => ?_⟩
  have hlt := Nat.lt_floor_add_one t
  have hev : (fun s => α ⌊s⌋₊ s) =ᶠ[𝓝[Ici 0] t] α ⌊t⌋₊ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
      with s hs hst
    exact hagree _ _ (Nat.lt_add_one_iff.1 ((Nat.floor_lt hs).2 (by exact_mod_cast hst)))
      ⟨hs, (Nat.lt_floor_add_one s).le⟩
  refine ((hα _ t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq hev rfl
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))

end Cslib.ForMathlib
