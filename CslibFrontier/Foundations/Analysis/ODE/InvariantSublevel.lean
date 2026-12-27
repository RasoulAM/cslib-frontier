/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A sublevel set that cannot be left while a condition holds, and keeps the condition

Let `V' ≤ α (1 - V)` **at the times at which a second function `f` is nonnegative**, and let
`f` be positive at the times at which `V ≤ 1` and `f` is nonnegative. If `V ≤ 1` and `0 ≤ f` at the
start and `f` is continuous, then `V ≤ 1` and `0 < f` at all later times
(`le_one_and_pos_of_mem_Icc`).

This is for a system whose disturbance is bounded only while an output `f` respects a limit, and
whose output also depends on the disturbance directly, not only on the state. If `f` is a function
of the state, `Cslib.ForMathlib.LTISystem.dotProduct_mulVec_le_one_of_mem_Icc` applies.
-/

public section

open Set Filter Topology

namespace Cslib.ForMathlib

variable {V V' f : ℝ → ℝ} {a b α : ℝ}

/-- The sublevel set `V ≤ 1` is not left while `V' ≤ α (1 - V)`. -/
theorem le_one_of_deriv_le
    (hV : ∀ t ∈ Icc a b, HasDerivWithinAt V (V' t) (Icc a b) t)
    (hrate : ∀ t ∈ Icc a b, V' t ≤ α * (1 - V t)) (h₀ : V a ≤ 1) {t : ℝ}
    (ht : t ∈ Icc a b) : V t ≤ 1 := by
  have hW r (hr : r ∈ Icc a b) := (((hasDerivAt_id' r).const_mul α).exp.hasDerivWithinAt
    (s := Icc a b)).fun_mul ((hV r hr).sub_const 1)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun r hr => (hW r hr).continuousWithinAt)
    (fun r hr => (hW r (interior_subset hr)).mono interior_subset) (fun r hr => ?_)
    (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (α * a)).le (sub_nonpos.2 h₀)
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right (hanti.trans h₁) (Real.exp_pos _))
  · have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (α * r)).le
      (sub_nonpos.2 (hrate r (interior_subset hr)))
    linarith

/-- **A sublevel set that is not left, with a condition that it keeps.** Let `f` be continuous.
While `0 ≤ f`, let `V' ≤ α (1 - V)`; and where `0 ≤ f` and `V ≤ 1`, let `0 < f`. If `V ≤ 1` and
`0 ≤ f` at time `a`, then `V ≤ 1` and `0 < f` on `[a, b]`. -/
theorem le_one_and_pos_of_mem_Icc
    (hV : ∀ t ∈ Icc a b, HasDerivWithinAt V (V' t) (Icc a b) t) (hf : ContinuousOn f (Icc a b))
    (hrate : ∀ t ∈ Icc a b, 0 ≤ f t → V' t ≤ α * (1 - V t))
    (hpos : ∀ t ∈ Icc a b, 0 ≤ f t → V t ≤ 1 → 0 < f t) (h₀ : V a ≤ 1) (hf₀ : 0 ≤ f a) {t : ℝ}
    (ht : t ∈ Icc a b) : V t ≤ 1 ∧ 0 < f t := by
  have hVc : ContinuousOn V (Icc a b) := fun τ hτ => (hV τ hτ).continuousWithinAt
  suffices H : Icc a b ⊆ {τ | V τ ≤ 1 ∧ 0 ≤ f τ} from ⟨(H ht).1, hpos t ht (H ht).2 (H ht).1⟩
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ⟨h₀, hf₀⟩ fun τ hτ => ?_
  · rw [inter_comm]
    exact (hVc.prodMk hf).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic.prod isClosed_Ici)
  have hτ' := Ico_subset_Icc_self hτ.2
  have hnear : ∀ᶠ s in 𝓝[≥] τ, 0 < f s ∧ s < b :=
    (((hf τ hτ').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ.2)).eventually
      (lt_mem_nhds (hpos τ hτ' hτ.1.2 hτ.1.1))).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ.2.2))
  obtain ⟨c, hc, hcU⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 hnear
  refine mem_of_superset (Icc_mem_nhdsGT hc) fun s hs => ?_
  have hsub : Icc τ c ⊆ Icc a b := Icc_subset_Icc hτ.2.1 (hcU ⟨le_of_lt hc, le_rfl⟩).2.le
  exact ⟨le_one_of_deriv_le (fun r hr => (hV r (hsub hr)).mono hsub)
    (fun r hr => hrate r (hsub hr) (hcU hr).1.le) hτ.1.1 hs, (hcU hs).1.le⟩

end Cslib.ForMathlib
