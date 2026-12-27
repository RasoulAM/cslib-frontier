/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.PositiveReal
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Several quadratic forms that bound each other along a linear system

One quadratic form `V x = xᵀ P x` with one decay rate describes a system badly if its parts settle
at very different speeds. This module bounds a finite family `V i` together. Let `G` be a matrix
with nonnegative entries off the diagonal, and let

  `V' ≤ G V + r`  (entry by entry)

along a trajectory: each form may be pushed up by the others. Then the family stays below every
level that the linear system `u' = G u + r` does not leave.

## Main results

* `le_one_of_eventually_deriv_le`: if `G 1 + r ≤ 0`, the region `V ≤ 1` (all forms at most `1`) is
  invariant. The inequality is needed only **near the times at which the trajectory is in the
  region**, which suits a disturbance that is bounded only there.
* `le_settled_add_sum_exp`: from any start with `V 0 ≤ s + ∑ l, e l`, the forms stay below
  `s + ∑ l, exp (-w l t) e l`, if `G s + r ≤ 0` and `G (e l) ≤ -w l (e l)`.
* `le_zero_of_zero_le_mulVec`: a state at rest satisfies the same bounds.

For `ẋ = A x + B d` and the forms `P i`, the inequality with `G i j = 2 (γ i j - α i δ i j)` and
`r i = 2 β i ‖d‖²` follows from one linear matrix inequality for each form
(`LTISystem.storage_rate_le_of_coupled`). The forms need not be nonnegative. With a single form
this is the invariant ellipsoid of `CslibFrontier.Foundations.Analysis.ODE.InvariantEllipsoid`.
-/

public section

open Set Filter Topology Matrix

namespace Cslib.ForMathlib

variable {ι : Type*} [Fintype ι] {G : Matrix ι ι ℝ}

/-- A function that vanishes at `τ` with a negative derivative from the right is negative just
after `τ`. -/
private theorem eventually_neg_of_hasDerivWithinAt {f : ℝ → ℝ} {f' τ : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi τ) τ) (h₀ : f τ = 0) (hf' : f' < 0) :
    ∀ᶠ s in 𝓝[>] τ, f s < 0 := by
  filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hf).eventually_lt_const
    hf', self_mem_nhdsWithin] with s hs hτs
  rw [slope_def_field, h₀, sub_zero] at hs
  exact neg_of_div_neg_left hs (sub_pos.2 hτs).le

/-- **Comparison with zero.** If `D' ≤ G D` on `[a, b]` for a matrix `G` with nonnegative entries
off the diagonal, and `D a ≤ 0`, then `D ≤ 0` on `[a, b]`. -/
theorem le_zero_of_deriv_le_mulVec (hG : ∀ i j, i ≠ j → 0 ≤ G i j) {D D' : ℝ → ι → ℝ} {a b : ℝ}
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (D' t) (Icc a b) t)
    (hle : ∀ t ∈ Ico a b, D' t ≤ G *ᵥ D t) (h₀ : D a ≤ 0) : ∀ t ∈ Icc a b, D t ≤ 0 := by
  -- `D` stays below `ε exp (L (t - a))` for every `ε > 0`, for `L` above all row sums of `G`
  obtain ⟨L, hL⟩ : ∃ L, ∀ i, ∑ j, G i j < L :=
    ⟨∑ i, |∑ j, G i j| + 1, fun i => ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |∑ j, G i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans_lt
        (lt_add_one _)⟩
  have hDi i t (ht : t ∈ Icc a b) := hasDerivWithinAt_pi.1 (hD t ht) i
  suffices H : ∀ ε > 0, ∀ t ∈ Icc a b, ∀ i, D t i ≤ ε * Real.exp (L * (t - a)) by
    refine fun t ht i => le_of_forall_pos_le_add fun δ hδ => ?_
    simpa using H (δ / Real.exp (L * (t - a))) (by positivity) t ht i
  intro ε hε
  have hexp (t : ℝ) : HasDerivAt (fun t => ε * Real.exp (L * (t - a)))
      (L * (ε * Real.exp (L * (t - a)))) t := by
    convert (((hasDerivAt_id' t).sub_const a).const_mul L).exp.const_mul ε using 1
    ring
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    (s := {t | D t ≤ fun _ => ε * Real.exp (L * (t - a))}) ?_ (fun i => ?_) (fun τ hτ => ?_)
  · rw [inter_comm]
    exact isClosed_Icc.isClosed_le (fun t ht => (hD t ht).continuousWithinAt)
      (continuousOn_pi.2 fun _ t _ => (hexp t).continuousAt.continuousWithinAt)
  · simpa using (h₀ i).trans hε.le
  · refine eventually_all.2 fun i => ?_
    have hτ' := Ico_subset_Icc_self hτ.2
    have hd := ((hDi i τ hτ').mono_of_mem_nhdsWithin (s := Ioi τ) (mem_of_superset
      (Ioc_mem_nhdsGT hτ.2.2) fun s hs => ⟨hτ.2.1.trans hs.1.le, hs.2⟩)).sub
        (hexp τ).hasDerivWithinAt
    rcases (hτ.1 i).lt_or_eq with h | h
    · filter_upwards [hd.continuousWithinAt.eventually_lt_const (sub_neg.2 h)] with s hs
      exact (sub_neg.1 hs).le
    · -- at a touching time the entry `i` is the largest in units of the bound
      have h₁ : (G *ᵥ D τ) i ≤ (∑ j, G i j) * (ε * Real.exp (L * (τ - a))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases eq_or_ne i j with rfl | hij
        · rw [h]
        · exact mul_le_mul_of_nonneg_left (hτ.1 j) (hG i j hij)
      have h₂ := sub_neg.2 ((hle τ hτ.2 i).trans_lt (h₁.trans_lt
        (mul_lt_mul_of_pos_right (hL i) (by positivity))))
      filter_upwards [eventually_neg_of_hasDerivWithinAt hd (sub_eq_zero.2 h) h₂] with s hs
      exact (sub_neg.1 hs).le

/-- **The region in which all entries are at most `1` is invariant** if `G 1 + r ≤ 0` and, near
every time at which `V` is in the region, `V' ≤ G V + r`. -/
theorem le_one_of_eventually_deriv_le (hG : ∀ i j, i ≠ j → 0 ≤ G i j) {r : ι → ℝ}
    (hr : G *ᵥ 1 + r ≤ 0) {V V' : ℝ → ι → ℝ} {a b : ℝ}
    (hV : ∀ t ∈ Icc a b, HasDerivWithinAt V (V' t) (Icc a b) t)
    (hle : ∀ t ∈ Ico a b, V t ≤ 1 → ∀ᶠ s in 𝓝[Icc a b] t, V' s ≤ G *ᵥ V s + r)
    (h₀ : V a ≤ 1) : ∀ t ∈ Icc a b, V t ≤ 1 := by
  have hVc : ContinuousOn V (Icc a b) := fun t ht => (hV t ht).continuousWithinAt
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {t | V t ≤ 1}) ?_ h₀ fun τ hτ => ?_
  · rw [inter_comm]
    exact hVc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hnear : ∀ᶠ s in 𝓝[≥] τ, V' s ≤ G *ᵥ V s + r ∧ s < b :=
    ((hle τ hτ.2 hτ.1).filter_mono (nhdsWithin_le_of_mem
      (Icc_mem_nhdsGE_of_mem hτ.2))).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ.2.2))
  obtain ⟨c, hc, hcU⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 hnear
  have hsub : Icc τ c ⊆ Icc a b := Icc_subset_Icc hτ.2.1 (hcU ⟨le_of_lt hc, le_rfl⟩).2.le
  refine mem_of_superset (Icc_mem_nhdsGT hc) fun s hs => (sub_nonpos (b := (1 : ι → ℝ))).1 ?_
  refine le_zero_of_deriv_le_mulVec hG (D := fun t => V t - 1) (D' := V')
    (fun t ht => ((hV t (hsub ht)).mono hsub).sub_const 1) (fun t ht => ?_) (sub_nonpos.2 hτ.1) s hs
  refine (hcU (Ico_subset_Icc_self ht)).1.trans ?_
  rw [mulVec_sub, sub_eq_add_neg]
  exact add_le_add_right (le_neg_iff_add_nonpos_left.2 hr) _

/-- **From any start the entries settle**: if `V' ≤ G V + r` on `[0, b)`, the level `s` satisfies
`G s + r ≤ 0`, and each `e l` satisfies `G (e l) ≤ -w l (e l)`, then `V 0 ≤ s + ∑ l, e l` gives
`V t ≤ s + ∑ l, exp (-w l t) e l`. -/
theorem le_settled_add_sum_exp {κ : Type*} [Fintype κ] (hG : ∀ i j, i ≠ j → 0 ≤ G i j)
    {r s : ι → ℝ} (hs : G *ᵥ s + r ≤ 0) {w : κ → ℝ} {e : κ → ι → ℝ}
    (he : ∀ l, G *ᵥ e l ≤ -w l • e l) {V V' : ℝ → ι → ℝ} {b : ℝ}
    (hV : ∀ t ∈ Icc 0 b, HasDerivWithinAt V (V' t) (Icc 0 b) t)
    (hle : ∀ t ∈ Ico 0 b, V' t ≤ G *ᵥ V t + r) (h₀ : V 0 ≤ s + ∑ l, e l) :
    ∀ t ∈ Icc 0 b, V t ≤ s + ∑ l, Real.exp (-w l * t) • e l := by
  have hu (t : ℝ) : HasDerivAt (fun t => s + ∑ l, Real.exp (-w l * t) • e l)
      (∑ l, Real.exp (-w l * t) • (-w l • e l)) t := by
    refine (HasDerivAt.fun_sum fun l _ => ?_).const_add s
    simpa [smul_smul] using ((hasDerivAt_id' t).const_mul (-w l)).exp.smul_const (e l)
  refine fun t ht => sub_nonpos.1 (le_zero_of_deriv_le_mulVec hG
    (D := fun t => V t - (s + ∑ l, Real.exp (-w l * t) • e l))
    (fun t ht => (hV t ht).sub (hu t).hasDerivWithinAt) (fun t ht => ?_)
    (sub_nonpos.2 (by simpa using h₀)) t ht)
  have h₁ : ∑ l, Real.exp (-w l * t) • (G *ᵥ e l) ≤ ∑ l, Real.exp (-w l * t) • (-w l • e l) :=
    Finset.sum_le_sum fun l _ => smul_le_smul_of_nonneg_left (he l) (Real.exp_pos _).le
  have h₂ : G *ᵥ (V t - (s + ∑ l, Real.exp (-w l * t) • e l)) =
      G *ᵥ V t - G *ᵥ s - ∑ l, Real.exp (-w l * t) • (G *ᵥ e l) := by
    rw [mulVec_sub, mulVec_add, mulVec_sum, sub_add_eq_sub_sub]
    simp only [mulVec_smul]
  rw [h₂]
  intro i
  have a₁ := hle t ht i
  have a₂ := hs i
  have a₃ := h₁ i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at a₁ a₂ a₃ ⊢
  linarith

/-- **At rest**: if the row sums of `G` are negative and `0 ≤ G v`, then `v ≤ 0`. -/
theorem le_zero_of_zero_le_mulVec (hG : ∀ i j, i ≠ j → 0 ≤ G i j) (h₁ : ∀ i, ∑ j, G i j < 0)
    {v : ι → ℝ} (hv : 0 ≤ G *ᵥ v) : v ≤ 0 := by
  by_contra h
  obtain ⟨k, hk⟩ : ∃ k, 0 < v k := by simpa [Pi.le_def] using h
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max v
  have h₂ : (G *ᵥ v) i ≤ (∑ j, G i j) * v i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact mul_le_mul_of_nonneg_left (hi j) (hG i j hij)
  exact (h₂.trans_lt (mul_neg_of_neg_of_pos (h₁ i) (hk.trans_le (hi k)))).not_ge (hv i)

namespace LTISystem

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [DecidableEq ι]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : ι → Matrix n n ℝ}

/-- **The rate of a form that is coupled to others.** For `ẋ = A x + B d` and the forms
`V i x = xᵀ P i x`, the matrix inequality
`[[(A + α i)ᵀ P i + P i (A + α i) - 2 ∑ j, γ i j P j, P i B], [Bᵀ P i, -2 β i]] ⪯ 0`
gives `V i' ≤ 2 (∑ j, γ i j V j - α i V i) + 2 β i ‖d‖²`. -/
theorem storage_rate_le_of_coupled {α β : ι → ℝ} {γ : Matrix ι ι ℝ} {i : ι}
    (hM : (fromBlocks ((2 : ℝ) • ∑ j, γ i j • P j) 0 0 0 -
      positiveRealMatrix ⟨A + α i • 1, B, 0, β i • 1⟩ (P i)).PosSemidef) (x : n → ℝ) (d : m → ℝ) :
    (A *ᵥ x + B *ᵥ d) ⬝ᵥ (P i *ᵥ x) + x ⬝ᵥ (P i *ᵥ (A *ᵥ x + B *ᵥ d)) ≤
      (((2 : ℝ) • (γ - diagonal α)) *ᵥ fun j => x ⬝ᵥ (P j *ᵥ x)) i + 2 * β i * (d ⬝ᵥ d) := by
  have h := hM.dotProduct_mulVec_nonneg (Sum.elim x d)
  have hG : (((2 : ℝ) • (γ - diagonal α)) *ᵥ fun j => x ⬝ᵥ (P j *ᵥ x)) i =
      2 * ∑ j, γ i j * (x ⬝ᵥ (P j *ᵥ x)) - 2 * (α i * (x ⬝ᵥ (P i *ᵥ x))) := by
    rw [smul_mulVec, sub_mulVec, Pi.smul_apply, Pi.sub_apply, mulVec_diagonal]
    simp [mulVec, dotProduct, mul_sub]
  have hS : x ⬝ᵥ ((∑ j, γ i j • P j) *ᵥ x) = ∑ j, γ i j * (x ⬝ᵥ (P j *ᵥ x)) := by
    simp [sum_mulVec, dotProduct_sum, smul_mulVec]
  rw [hG]
  rw [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_positiveRealMatrix_mulVec,
    fromBlocks_mulVec, sumElim_dotProduct_sumElim] at h
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, dotProduct_zero,
    smul_mulVec, dotProduct_smul, hS, add_mulVec, one_mulVec, zero_add, smul_eq_mul,
    add_right_comm _ (α i • x), add_dotProduct, mulVec_add, mulVec_smul, dotProduct_add,
    smul_dotProduct] at h ⊢
  linarith

end LTISystem

end Cslib.ForMathlib
