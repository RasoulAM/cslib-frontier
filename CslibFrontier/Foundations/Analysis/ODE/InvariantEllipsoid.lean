/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.PositiveReal
import CslibFrontier.Foundations.Analysis.ODE.InvariantSublevel

/-!
# An ellipsoid that a linear system with a bounded disturbance cannot leave

For `ẋ = A x + B d` with a disturbance `d` of norm at most `1`, let `P` and `α > 0` satisfy

  `[[Aᵀ P + P A + 2 α P, P B], [Bᵀ P, -2 α]] ⪯ 0`.

Then `V x = xᵀ P x` obeys `V' ≤ 2 α (‖d‖² - V)`, so the ellipsoid `V ≤ 1` is invariant
(`dotProduct_mulVec_le_one_of_mem_Icc`) and contains every rest state
(`dotProduct_mulVec_le_one_of_rest`). The matrix is the positive-real matrix
(`LTISystem.positiveRealMatrix`) of the system `(A + α, B, 0, α)`, whose checker is reused.

The disturbance need only be bounded **while the state is in an open set `U` that contains the
ellipsoid**. This suits a disturbance that depends on the state, such as a load that draws more
current from a lower voltage: its bound may fail outside `U`, and the theorem shows that the state
does not get there. No regularity of the disturbance is assumed.
-/

public section

open Set Filter Topology Matrix

namespace Cslib.ForMathlib.LTISystem

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {α : ℝ}

/-- The rate of the storage under a disturbance `d`. -/
private theorem storage_rate_le_of_disturbance
    (hM : (-positiveRealMatrix ⟨A + α • 1, B, 0, α • 1⟩ P).PosSemidef) (x : n → ℝ) (d : m → ℝ) :
    (A *ᵥ x + B *ᵥ d) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ d)) ≤
      2 * α * (d ⬝ᵥ d - x ⬝ᵥ (P *ᵥ x)) := by
  have h := storage_rate_le_of_positiveReal hM x d
  simp only [add_mulVec, smul_mulVec, one_mulVec, zero_mulVec, zero_add,
    add_right_comm _ (α • x), add_dotProduct, mulVec_add, mulVec_smul, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at h ⊢
  linarith

/-- **Rest states lie in the ellipsoid**: if `A x + B d = 0` with `‖d‖ ≤ 1`, then `xᵀ P x ≤ 1`. -/
theorem dotProduct_mulVec_le_one_of_rest (hα : 0 < α)
    (hM : (-positiveRealMatrix ⟨A + α • 1, B, 0, α • 1⟩ P).PosSemidef) {x : n → ℝ} {d : m → ℝ}
    (hd : d ⬝ᵥ d ≤ 1) (hx : A *ᵥ x + B *ᵥ d = 0) : x ⬝ᵥ (P *ᵥ x) ≤ 1 := by
  have h := storage_rate_le_of_disturbance hM x d
  rw [hx, zero_dotProduct, mulVec_zero, dotProduct_zero, add_zero] at h
  linarith [nonneg_of_mul_nonneg_right h (by positivity)]

omit [Fintype m] in
/-- **Every constant forcing has a rest state**: with `P ≻ 0`, the matrix `A` is onto. -/
theorem exists_mulVec_eq_of_disturbance [Finite m] (hα : 0 < α) (hP : P.PosDef)
    (hM : (-positiveRealMatrix ⟨A + α • 1, B, 0, α • 1⟩ P).PosSemidef) (y : n → ℝ) :
    ∃ x, A *ᵥ x = y := by
  have := Fintype.ofFinite m
  refine (LinearMap.injective_iff_surjective (f := A.mulVecLin)).1
    ((injective_iff_map_eq_zero _).2 fun x hx => ?_) y
  have h := storage_rate_le_of_disturbance hM x 0
  rw [show A *ᵥ x = 0 from hx, mulVec_zero, zero_add, zero_dotProduct, mulVec_zero,
    dotProduct_zero, dotProduct_zero, add_zero] at h
  by_contra hne
  have := hP.dotProduct_mulVec_pos hne
  rw [star_trivial] at this
  nlinarith

/-- **The ellipsoid `xᵀ P x ≤ 1` is invariant.** Let `U` be an open set that contains it, and let
`x` have a derivative on `[a, b]` that is `A x + B d` for some `d` of norm at most `1` whenever `x`
is in `U`. If `x` starts in the ellipsoid, it stays there. -/
theorem dotProduct_mulVec_le_one_of_mem_Icc (hα : 0 ≤ α)
    (hM : (-positiveRealMatrix ⟨A + α • 1, B, 0, α • 1⟩ P).PosSemidef) {U : Set (n → ℝ)}
    (hU : IsOpen U) (hPU : ∀ y, y ⬝ᵥ (P *ᵥ y) ≤ 1 → y ∈ U) {x x' : ℝ → n → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b, x t ∈ U → ∃ d : m → ℝ, d ⬝ᵥ d ≤ 1 ∧ x' t = A *ᵥ x t + B *ᵥ d)
    (h₀ : x a ⬝ᵥ (P *ᵥ x a) ≤ 1) {t : ℝ} (ht : t ∈ Icc a b) : x t ⬝ᵥ (P *ᵥ x t) ≤ 1 := by
  have hV τ (hτ : τ ∈ Icc a b) :=
    hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt (P := P) (hx τ hτ)
  have hVc : ContinuousOn (fun τ => x τ ⬝ᵥ (P *ᵥ x τ)) (Icc a b) := fun τ hτ =>
    (hV τ hτ).continuousWithinAt
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {τ | x τ ⬝ᵥ (P *ᵥ x τ) ≤ 1}) ?_ h₀
    (fun τ hτ => ?_) ht
  · rw [inter_comm]
    exact hVc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- for a while after `τ` the state is in `U`, where `V' ≤ 2 α (1 - V)`
  have hτ' := Ico_subset_Icc_self hτ.2
  have hnear : ∀ᶠ s in 𝓝[≥] τ, x s ∈ U ∧ s < b :=
    (((hx τ hτ').continuousWithinAt.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ.2)).eventually
      (hU.mem_nhds (hPU _ hτ.1))).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ.2.2))
  obtain ⟨c, hc, hcU⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 hnear
  refine mem_of_superset (Icc_mem_nhdsGT hc) fun s hs => ?_
  have hsub : Icc τ c ⊆ Icc a b := Icc_subset_Icc hτ.2.1 (hcU ⟨le_of_lt hc, le_rfl⟩).2.le
  refine Cslib.ForMathlib.le_one_of_deriv_le (α := 2 * α) (fun r hr => (hV r (hsub hr)).mono hsub)
    (fun r hr => ?_) hτ.1 hs
  obtain ⟨d, hd₁, hd₂⟩ := hd r (hsub hr) (hcU hr).1
  have h₁ := storage_rate_le_of_disturbance hM (x r) d
  rw [← hd₂] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two hα))

end Cslib.ForMathlib.LTISystem
