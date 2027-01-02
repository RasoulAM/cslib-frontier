/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.WeightedReverseHolder
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.MarkovSemigroup
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tensorization, Reverse Hypercontractivity, and Mixing of Large Sets

This module formalizes Sections 3.1, 4.1, 5, 6, and 9 of Mossel, Oleszkiewicz, and Sen,
*On Reverse Hypercontractivity* [MosselOleszkiewiczSen2013] (arXiv:1108.1210v5; GAFA 23(3), 2013),
building on `MarkovSemigroup.lean` (re-exported publicly).

## Main definitions

* `FiniteMarkovSemigroup.reindex`: transport of a `FiniteMarkovSemigroup` across an equivalence.
* `FiniteMarkovSemigroup.tensor` and `FiniteMarkovSemigroup.pi`: binary and finite indexed tensor
  products of reversible Markov semigroups [MosselOleszkiewiczSen2013, Section 3.1, pp. 11-12].

## Main results

* `FiniteMarkovSemigroup.entropy_prod_le`, `FiniteMarkovSemigroup.variance_prod_le`,
  `FiniteMarkovSemigroup.SatisfiesPLogSob.tensor`, and
  `FiniteMarkovSemigroup.SatisfiesPLogSob.pi` (Proposition 3.7, p. 12): subadditivity of entropy
  and variance and tensorization of `p`-log-Sobolev inequalities.
* `FiniteMarkovSemigroup.hasDerivAt_log_finLpMean_semigroup` (equation (4.1), p. 12): derivative
  of `s ↦ log ‖T_{t(s)} f‖_s`.
* `FiniteMarkovSemigroup.expect_le_expect_comp_semigroup_of_concaveOn`,
  `FiniteMarkovSemigroup.finLpMean_le_finLpMean_semigroup` (Lemma 5.1, p. 13),
  `FiniteMarkovSemigroup.finLpMean_semigroup_le` (Section 5.1, p. 13),
  `FiniteMarkovSemigroup.reverseHC_conjExponent` (Proposition 5.3, pp. 13-14), and
  `FiniteMarkovSemigroup.reverseHC_pi` (Lemma 5.4, p. 14): reverse contraction, Hölder duality,
  and tensorization of reverse hypercontractivity.
* `FiniteMarkovSemigroup.reverseHC_of_satisfiesPLogSob_lt_one`,
  `FiniteMarkovSemigroup.satisfiesPLogSob_of_reverseHC_lt_one` (Proposition 6.1, p. 14),
  `FiniteMarkovSemigroup.reverseHC_of_satisfiesPLogSob` (Theorem 1.10 / Corollary 6.3, pp. 4, 15),
  `FiniteMarkovSemigroup.satisfiesPLogSob_one_of_reverseHC` (Corollary 6.3 converse, p. 15),
  `FiniteMarkovSemigroup.two_function_reverseHC_of_satisfiesPLogSob_one` (Corollary 6.4, p. 15),
  and `FiniteMarkovSemigroup.mixing_large_sets` (Theorem 1.14, pp. 5, 20; for `t > 0`, avoiding
  the singular `t = 0` division by `1 - exp 0 = 0`).

## References

* [C. Borell, *Positivity improving operators and hypercontractivity*][Borell1982]
* [E. Mossel, K. Oleszkiewicz, A. Sen, *On Reverse Hypercontractivity*][MosselOleszkiewiczSen2013]
-/

public section

namespace Cslib.Probability.ReverseHypercontractivity

open Finset Filter NormedSpace
open scoped BigOperators Topology

namespace FiniteMarkovSemigroup

section Helpers

/-- Fubini exchange for iterated expectations on finite probability distributions. -/
private theorem expect_prod_comm {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist ℝ α) (ν : FinDist ℝ β) (h : α → β → ℝ) :
    μ.expect (fun a => ν.expect fun b => h a b) =
      ν.expect (fun b => μ.expect fun a => h a b) := by
  simp only [FinDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Continuity of `ε ↦ finLpMean μ r (u + ε)` as `ε → 0+` for `r > 0`. -/
private theorem tendsto_finLpMean_add_const {α : Type*} [Fintype α] (μ : FinDist ℝ α)
    {r : ℝ} (hr : 0 < r) (u : α → ℝ) :
    Tendsto (fun ε : ℝ => finLpMean μ r fun x => u x + ε) (𝓝[>] 0) (𝓝 (finLpMean μ r u)) := by
  have hM : Continuous (fun ε : ℝ => μ.expect fun x => |u x + ε| ^ r) :=
    continuous_finsetSum Finset.univ fun x _ =>
      continuous_const.mul
        (((continuous_const.add continuous_id).abs).rpow_const fun _ => Or.inr hr.le)
  have hc : Continuous (fun ε : ℝ => finLpMean μ r fun x => u x + ε) := by
    simp_rw [finLpMean_of_ne_zero μ hr.ne']
    exact hM.rpow_const fun _ => Or.inr (inv_nonneg.mpr hr.le)
  simpa only [add_zero] using
    (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

end Helpers

section TensorAndRHC

variable {α β : Type*} [Fintype α] [Fintype β]
variable (S : FiniteMarkovSemigroup α)

/-- On a subsingleton state space, any positive function satisfies reverse hypercontractivity. -/
private theorem finLpMean_le_semigroup_of_subsingleton [Subsingleton α] (p q t : ℝ) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) : finLpMean S.dist p f ≤ finLpMean S.dist q (S.semigroup t f) := by
  obtain ⟨x₀⟩ := S.dist.nonempty
  rw [show f = fun _ => f x₀ from funext fun x => congrArg f (Subsingleton.elim x x₀),
    S.semigroup_const, finLpMean_const _ p (hf x₀), finLpMean_const _ q (hf x₀)]

/-- Intertwining property for operator exponentials: if `Φ ∘ A = B ∘ Φ`, then
`Φ (exp A f) = exp B (Φ f)`. -/
private theorem map_exp_of_intertwine {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (Φ : E₁ →L[ℝ] E₂) {A : E₁ →L[ℝ] E₁} {B : E₂ →L[ℝ] E₂}
    (h : Φ.comp A = B.comp Φ) (f : E₁) :
    Φ (NormedSpace.exp A f) = NormedSpace.exp B (Φ f) := by
  have hpow (k : ℕ) (g : E₁) : Φ ((A ^ k) g) = (B ^ k) (Φ g) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change Φ (A ((A ^ k) g)) = B ((B ^ k) (Φ g))
      have h1 := congrArg (fun T : E₁ →L[ℝ] E₂ => T ((A ^ k) g)) h
      simpa only [ContinuousLinearMap.comp_apply, ih] using h1
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map
    (ContinuousLinearMap.apply ℝ E₁ f) (ContinuousLinearMap.continuous _)).map Φ Φ.continuous
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map
    (ContinuousLinearMap.apply ℝ E₂ (Φ f)) (ContinuousLinearMap.continuous _)
  have hfun : (fun k : ℕ => Φ (((k.factorial : ℝ)⁻¹ • A ^ k) f)) =
      fun k => ((k.factorial : ℝ)⁻¹ • B ^ k) (Φ f) :=
    funext fun k => by
      change Φ ((k.factorial : ℝ)⁻¹ • (A ^ k) f) = (k.factorial : ℝ)⁻¹ • (B ^ k) (Φ f)
      rw [map_smul, hpow k]
  change HasSum (fun k : ℕ => Φ (((k.factorial : ℝ)⁻¹ • A ^ k) f)) (Φ (NormedSpace.exp A f)) at h1
  rw [hfun] at h1
  exact h1.unique h2

/-! ### Dirichlet positivity and monotonicity in the log-Sobolev constant -/

/-- Nonnegativity of `E(f, log f)` for positive `f`. -/
theorem dirichlet_log_nonneg {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 ≤ S.dirichlet f (fun x => Real.log (f x)) := by
  have h := S.dirichlet_le_of_mul_sub_le (I := Set.Ioi 0) (φ₁ := fun _ => 0) (φ₂ := fun _ => 0)
    (ψ₁ := id) (ψ₂ := Real.log) (fun a ha b hb => by
      simp only [sub_self, zero_mul, id_eq]
      rcases le_total a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
          (sub_nonpos.mpr (Real.log_le_log ha hab))
      · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (Real.log_le_log hb hba))) hf
  simpa only [Function.comp_def, id_eq, S.dirichlet_const_left] using h

/-- Nonnegativity of `(p² / (4 (p - 1))) E(f^{p - 1}, f)` for `p ≠ 1` and positive `f`. -/
theorem dirichlet_rpow_scaled_nonneg {p : ℝ} (hp1 : p ≠ 1) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 ≤ (p ^ 2 / (4 * (p - 1))) * S.dirichlet (fun x => f x ^ (p - 1)) f := by
  have h := S.dirichlet_le_of_mul_sub_le (I := Set.Ioi 0) (φ₁ := fun _ => 0) (φ₂ := fun _ => 0)
    (ψ₁ := fun t => (p ^ 2 / (4 * (p - 1))) * t ^ (p - 1)) (ψ₂ := id) (fun a ha b hb => by
      simp only [sub_self, zero_mul, id_eq, ← mul_sub, mul_assoc]
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hp1) with hlt | hgt
      · have hc : p ^ 2 / (4 * (p - 1)) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (sq_nonneg p) (by linarith)
        rcases le_total a b with hab | hba
        · exact mul_nonneg_of_nonpos_of_nonpos hc (mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hlt.le)) (sub_nonpos.mpr hab))
        · exact mul_nonneg_of_nonpos_of_nonpos hc (mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hlt.le)) (sub_nonneg.mpr hba))
      · have hc : 0 ≤ p ^ 2 / (4 * (p - 1)) := div_nonneg (sq_nonneg p) (by linarith)
        rcases le_total a b with hab | hba
        · exact mul_nonneg hc (mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hgt.le)) (sub_nonpos.mpr hab))
        · exact mul_nonneg hc (mul_nonneg
            (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hgt.le)) (sub_nonneg.mpr hba))) hf
  simpa only [Function.comp_def, id_eq, S.dirichlet_const_left, S.dirichlet_smul_left] using h

/-- Monotonicity of `SatisfiesPLogSob` in the constant `C`. -/
theorem SatisfiesPLogSob.mono_const {S : FiniteMarkovSemigroup α} {p C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (h : S.SatisfiesPLogSob p C₁) : S.SatisfiesPLogSob p C₂ := by
  by_cases hp1 : p = 1
  · subst hp1
    rw [satisfiesPLogSob_one_iff] at h ⊢
    intro f hf
    exact (h f hf).trans (mul_le_mul_of_nonneg_right (by linarith) (S.dirichlet_log_nonneg hf))
  · by_cases hp0 : p = 0
    · subst hp0
      rw [satisfiesPLogSob_zero_iff] at h ⊢
      intro f hf
      have hnn : 0 ≤ -S.dirichlet f (fun x => (f x)⁻¹) :=
        (S.dirichlet_self_nonneg (fun x => Real.log (f x))).trans
          (S.dirichlet_log_le_neg_dirichlet_inv hf)
      have hm := mul_le_mul_of_nonneg_right (by linarith : C₁ / 2 ≤ C₂ / 2) hnn
      linarith [h f hf]
    · rw [S.satisfiesPLogSob_of_ne_zero_ne_one_iff hp0 hp1] at h ⊢
      intro f hf
      have hm := mul_le_mul_of_nonneg_right hC (S.dirichlet_rpow_scaled_nonneg hp1 hf)
      have heq (C : ℝ) : C * p ^ 2 / (4 * (p - 1)) * S.dirichlet (fun x => f x ^ (p - 1)) f =
          C * ((p ^ 2 / (4 * (p - 1))) * S.dirichlet (fun x => f x ^ (p - 1)) f) := by ring
      exact (heq C₁ ▸ h f hf).trans (heq C₂ ▸ hm)

/-! ### Section 3.1: Reindexing, binary tensor product, and indexed tensor product -/

/-- Transport a `FiniteMarkovSemigroup` across an equivalence `e : α ≃ β`. -/
def reindex (e : α ≃ β) (S : FiniteMarkovSemigroup α) : FiniteMarkovSemigroup β where
  dist := {
    pmf := fun b => S.dist.pmf (e.symm b)
    nonneg := fun b => S.dist.nonneg (e.symm b)
    sum_eq_one := by
      rw [Fintype.sum_equiv e.symm _ _ fun _ => rfl]
      exact S.dist.sum_eq_one
  }
  pmf_pos := fun b => S.pmf_pos (e.symm b)
  gen := {
    toFun := fun f b => S.gen (f ∘ e) (e.symm b)
    map_add' := fun f g => funext fun b => congrFun (S.gen.map_add (f ∘ e) (g ∘ e)) (e.symm b)
    map_smul' := fun c f => funext fun b => congrFun (S.gen.map_smul c (f ∘ e)) (e.symm b) }
  gen_one := funext fun b => congrFun S.gen_one (e.symm b)
  gen_selfAdjoint := fun f g => by
    change (∑ b, S.dist.pmf (e.symm b) * (f b * S.gen (g ∘ e) (e.symm b))) =
      ∑ b, S.dist.pmf (e.symm b) * (g b * S.gen (f ∘ e) (e.symm b))
    rw [Fintype.sum_equiv e.symm _ (fun a => S.dist.pmf a * ((f ∘ e) a * S.gen (g ∘ e) a))
        (fun b => by simp),
      Fintype.sum_equiv e.symm _ (fun a => S.dist.pmf a * ((g ∘ e) a * S.gen (f ∘ e) a))
        (fun b => by simp)]
    exact S.gen_selfAdjoint (f ∘ e) (g ∘ e)
  gen_pos_max := fun f b hb =>
    S.gen_pos_max (f ∘ e) (e.symm b) fun a => by simpa using hb (e a)

/-- Point mass of the reindexed stationary distribution. -/
@[simp, scoped grind =]
theorem reindex_dist_pmf (e : α ≃ β) (b : β) :
    (S.reindex e).dist.pmf b = S.dist.pmf (e.symm b) := by rfl

/-- Generator action of `S.reindex e`. -/
@[simp, scoped grind =]
theorem reindex_gen (e : α ≃ β) (f : β → ℝ) (b : β) :
    (S.reindex e).gen f b = S.gen (f ∘ e) (e.symm b) := by rfl

/-- Expectation under `S.reindex e` equals expectation of `f ∘ e` under `S`. -/
theorem reindex_expect (e : α ≃ β) (f : β → ℝ) :
    (S.reindex e).dist.expect f = S.dist.expect (f ∘ e) :=
  Fintype.sum_equiv e.symm _ _ fun b => by simp [reindex]

/-- `finLpMean` under `S.reindex e` equals `finLpMean` of `f ∘ e` under `S`. -/
theorem reindex_finLpMean (e : α ≃ β) (p : ℝ) (f : β → ℝ) :
    finLpMean (S.reindex e).dist p f = finLpMean S.dist p (f ∘ e) := by
  by_cases hp : p = 0
  · simp only [hp, finLpMean_zero, S.reindex_expect, Function.comp_def]
  · simp only [finLpMean_of_ne_zero _ hp, S.reindex_expect, Function.comp_def]

/-- `reindex` preserves the Dirichlet form. -/
theorem reindex_dirichlet (e : α ≃ β) (f g : β → ℝ) :
    (S.reindex e).dirichlet f g = S.dirichlet (f ∘ e) (g ∘ e) := by
  rw [dirichlet_def, dirichlet_def, S.reindex_expect]
  exact S.dist.expect_congr fun a => by simp [reindex]

/-- Semigroup action of `S.reindex e` conjugates `S.semigroup` by `e`. -/
theorem reindex_semigroup (e : α ≃ β) (t : ℝ) (f : β → ℝ) (b : β) :
    (S.reindex e).semigroup t f b = S.semigroup t (f ∘ e) (e.symm b) := by
  let compE : (β → ℝ) →L[ℝ] (α → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun g a => g (e a), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hconj : compE.comp (t • (-(S.reindex e).gen.toContinuousLinearMap)) =
      (t • (-S.gen.toContinuousLinearMap)).comp compE := by
    ext g a
    change t * -(S.gen (g ∘ e) (e.symm (e a))) = t * -(S.gen (g ∘ e) a)
    rw [Equiv.symm_apply_apply]
  have heq := congrFun (map_exp_of_intertwine compE hconj f) (e.symm b)
  rw [semigroup_def, semigroup_def]
  simpa only [compE, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_def, Equiv.apply_symm_apply] using heq

/-- `reindex` preserves `SatisfiesPLogSob`. -/
theorem SatisfiesPLogSob.reindex {S : FiniteMarkovSemigroup α} (e : α ≃ β) {p C : ℝ}
    (h : S.SatisfiesPLogSob p C) : (S.reindex e).SatisfiesPLogSob p C := by
  have hvar (f : β → ℝ) : (S.reindex e).variance f = S.variance (f ∘ e) := by
    simp only [variance_def, S.reindex_expect, Function.comp_def]
  have hent (f : β → ℝ) : (S.reindex e).entropy f = S.entropy (f ∘ e) := by
    simp only [entropy_def, S.reindex_expect, Function.comp_def]
  by_cases hp1 : p = 1
  · subst hp1
    rw [satisfiesPLogSob_one_iff] at h ⊢
    exact fun f hf => by
      simpa only [hent, S.reindex_dirichlet, Function.comp_def] using h (f ∘ e) fun a => hf (e a)
  · by_cases hp0 : p = 0
    · subst hp0
      rw [satisfiesPLogSob_zero_iff] at h ⊢
      exact fun f hf => by
        simpa only [hvar, S.reindex_dirichlet, Function.comp_def] using h (f ∘ e) fun a => hf (e a)
    · rw [satisfiesPLogSob_of_ne_zero_ne_one_iff _ hp0 hp1] at h ⊢
      exact fun f hf => by
        simpa only [hent, S.reindex_dirichlet, Function.comp_def] using h (f ∘ e) fun a => hf (e a)

/-- Binary **tensor product** of two finite reversible Markov semigroups
[MosselOleszkiewiczSen2013, Section 3.1, p. 11]: generator `L₁ ⊗ Id + Id ⊗ L₂` on
`(α × β, μ₁ ⊗ μ₂)`. -/
def tensor (S₁ : FiniteMarkovSemigroup α) (S₂ : FiniteMarkovSemigroup β) :
    FiniteMarkovSemigroup (α × β) where
  dist := S₁.dist.prod S₂.dist
  pmf_pos := fun z => by
    rw [FinDist.prod_pmf]
    exact mul_pos (S₁.pmf_pos z.1) (S₂.pmf_pos z.2)
  gen := {
    toFun := fun f z => S₁.gen (fun a => f (a, z.2)) z.1 + S₂.gen (fun b => f (z.1, b)) z.2
    map_add' := fun f g => funext fun z => by
      change S₁.gen ((fun a => f (a, z.2)) + fun a => g (a, z.2)) z.1 +
          S₂.gen ((fun b => f (z.1, b)) + fun b => g (z.1, b)) z.2 = _
      rw [map_add, map_add]
      simp only [Pi.add_apply]
      ring
    map_smul' := fun c f => funext fun z => by
      change S₁.gen (c • fun a => f (a, z.2)) z.1 + S₂.gen (c • fun b => f (z.1, b)) z.2 = _
      rw [map_smul, map_smul]
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring }
  gen_one := funext fun z => by
    change S₁.gen (fun _ => 1) z.1 + S₂.gen (fun _ => 1) z.2 = 0
    simp [S₁.gen_one, S₂.gen_one]
  gen_selfAdjoint := fun f g => by
    simp only [FinDist.expect_prod, LinearMap.coe_mk, AddHom.coe_mk, mul_add, S₂.dist.expect_add,
      S₁.dist.expect_add]
    congr 1
    · rw [expect_prod_comm S₁.dist S₂.dist, expect_prod_comm S₁.dist S₂.dist]
      exact S₂.dist.expect_congr fun b => S₁.gen_selfAdjoint (fun a => f (a, b)) (fun a => g (a, b))
    · exact S₁.dist.expect_congr fun a => S₂.gen_selfAdjoint (fun b => f (a, b)) (fun b => g (a, b))
  gen_pos_max := fun f z hz =>
    add_nonneg (S₁.gen_pos_max (fun a => f (a, z.2)) z.1 fun a => hz (a, z.2))
      (S₂.gen_pos_max (fun b => f (z.1, b)) z.2 fun b => hz (z.1, b))

/-- Stationary distribution of `S₁.tensor S₂` is `S₁.dist.prod S₂.dist`. -/
@[simp, scoped grind =]
theorem tensor_dist (S₁ : FiniteMarkovSemigroup α) (S₂ : FiniteMarkovSemigroup β) :
    (S₁.tensor S₂).dist = S₁.dist.prod S₂.dist := by rfl

/-- Generator action of `S₁.tensor S₂`. -/
@[simp, scoped grind =]
theorem tensor_gen (S₁ : FiniteMarkovSemigroup α) (S₂ : FiniteMarkovSemigroup β)
    (f : α × β → ℝ) (z : α × β) :
    (S₁.tensor S₂).gen f z =
      S₁.gen (fun a => f (a, z.2)) z.1 + S₂.gen (fun b => f (z.1, b)) z.2 := by rfl

/-- Decomposition of the Dirichlet form of `S₁.tensor S₂` into coordinate expectations. -/
theorem tensor_dirichlet (S₁ : FiniteMarkovSemigroup α) (S₂ : FiniteMarkovSemigroup β)
    (u v : α × β → ℝ) :
    (S₁.tensor S₂).dirichlet u v =
      S₂.dist.expect (fun b => S₁.dirichlet (fun a => u (a, b)) (fun a => v (a, b))) +
        S₁.dist.expect (fun a => S₂.dirichlet (fun b => u (a, b)) (fun b => v (a, b))) := by
  simp only [dirichlet_def, tensor, FinDist.expect_prod, LinearMap.coe_mk, AddHom.coe_mk, mul_add,
    S₂.dist.expect_add, S₁.dist.expect_add]
  congr 1
  exact expect_prod_comm S₁.dist S₂.dist _

/-- Subadditivity of entropy on a product distribution `μ₁.prod μ₂`. -/
theorem entropy_prod_le (S₁ : FiniteMarkovSemigroup α) (S₂ : FiniteMarkovSemigroup β)
    {f : α × β → ℝ} (hf : ∀ z, 0 < f z) :
    (S₁.tensor S₂).entropy f ≤
      S₁.dist.expect (fun a => S₂.entropy fun b => f (a, b)) +
        S₂.dist.expect (fun b => S₁.entropy fun a => f (a, b)) := by
  set M := (S₁.dist.prod S₂.dist).expect f
  set f₁ : α → ℝ := fun a => S₂.dist.expect fun b => f (a, b)
  set f₂ : β → ℝ := fun b => S₁.dist.expect fun a => f (a, b)
  have hM : 0 < M := (S₁.tensor S₂).expect_pos hf
  have hf₁ (a : α) : 0 < f₁ a := S₂.expect_pos fun b => hf (a, b)
  have hf₂ (b : β) : 0 < f₂ b := S₁.expect_pos fun a => hf (a, b)
  have hpt (z : α × β) :
      f z * Real.log (f₁ z.1) + f z * Real.log (f₂ z.2) - f z * Real.log M -
        f z * Real.log (f z) ≤ f₁ z.1 * f₂ z.2 / M - f z := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos (hf₁ z.1) (hf₂ z.2)) (mul_pos hM (hf z)))
    rw [Real.log_div (mul_pos (hf₁ z.1) (hf₂ z.2)).ne' (mul_pos hM (hf z)).ne',
      Real.log_mul (hf₁ z.1).ne' (hf₂ z.2).ne', Real.log_mul hM.ne' (hf z).ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h (hf z).le
    have hsimp : f z * (f₁ z.1 * f₂ z.2 / (M * f z) - 1) = f₁ z.1 * f₂ z.2 / M - f z := by
      field_simp [hM.ne', (hf z).ne']
    linarith
  have hE := (S₁.dist.prod S₂.dist).expect_mono hpt
  have hEf₁ : S₁.dist.expect f₁ = M := by simp only [M, f₁, FinDist.expect_prod]
  have hEf₂ : S₂.dist.expect f₂ = M := by
    simpa only [M, f₂, FinDist.expect_prod] using
      (expect_prod_comm S₁.dist S₂.dist fun a b => f (a, b)).symm
  have hRHS : (S₁.dist.prod S₂.dist).expect (fun z => f₁ z.1 * f₂ z.2 / M - f z) = 0 := by
    rw [(S₁.dist.prod S₂.dist).expect_sub, FinDist.expect_prod]
    have hi (a : α) : (S₂.dist.expect fun b => f₁ a * f₂ b / M) = f₁ a := by
      simp only [div_eq_mul_inv, S₂.dist.expect_mul_const, S₂.dist.expect_const_mul, hEf₂,
        mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
    simp_rw [hi]
    rw [hEf₁, sub_self]
  rw [hRHS, (S₁.dist.prod S₂.dist).expect_sub, (S₁.dist.prod S₂.dist).expect_sub,
    (S₁.dist.prod S₂.dist).expect_add, (S₁.dist.prod S₂.dist).expect_mul_const,
    show (S₁.dist.prod S₂.dist).expect (fun z => f z * Real.log (f₁ z.1)) =
      S₁.dist.expect (fun a => f₁ a * Real.log (f₁ a)) from by
        rw [FinDist.expect_prod]
        exact S₁.dist.expect_congr fun a => by
          simpa only [f₁] using S₂.dist.expect_mul_const (fun b => f (a, b)) (Real.log (f₁ a)),
    show (S₁.dist.prod S₂.dist).expect (fun z => f z * Real.log (f₂ z.2)) =
      S₂.dist.expect (fun b => f₂ b * Real.log (f₂ b)) from by
        rw [FinDist.expect_prod, expect_prod_comm]
        exact S₂.dist.expect_congr fun b => by
          simpa only [f₂] using
            S₁.dist.expect_mul_const (fun a => f (a, b)) (Real.log (f₂ b))] at hE
  simp only [entropy_def, S₁.dist.expect_sub, S₂.dist.expect_sub]
  rw [expect_prod_comm S₂.dist S₁.dist fun b a => f (a, b) * Real.log (f (a, b))]
  change ((S₁.dist.prod S₂.dist).expect fun x => f x * Real.log (f x)) - M * Real.log M ≤ _
  dsimp only [f₁, f₂, M] at hE ⊢
  simp only [FinDist.expect_prod] at hE ⊢
  linarith

/-- Subadditivity of variance on a product distribution `μ₁.prod μ₂`. -/
theorem variance_prod_le (S₁ : FiniteMarkovSemigroup α) (S₂ : FiniteMarkovSemigroup β)
    (g : α × β → ℝ) :
    (S₁.tensor S₂).variance g ≤
      S₁.dist.expect (fun a => S₂.variance fun b => g (a, b)) +
        S₂.dist.expect (fun b => S₁.variance fun a => g (a, b)) := by
  have hcs (h : β → ℝ) : S₂.dist.expect h ^ 2 ≤ S₂.dist.expect fun b => h b ^ 2 := by
    linarith [S₂.variance_nonneg h, S₂.variance_def h]
  have hmean : S₁.variance (fun a => S₂.dist.expect fun b => g (a, b)) ≤
      S₂.dist.expect (fun b => S₁.variance fun a => g (a, b)) := by
    rw [S₁.variance_eq_expect_sub_sq]
    have hpt (a : α) :
        (S₂.dist.expect (fun b => g (a, b)) -
            S₁.dist.expect fun a' => S₂.dist.expect fun b => g (a', b)) ^ 2 ≤
          S₂.dist.expect fun b => (g (a, b) - S₁.dist.expect fun a' => g (a', b)) ^ 2 := by
      rw [expect_prod_comm S₁.dist S₂.dist, ← S₂.dist.expect_sub]
      exact hcs _
    calc S₁.dist.expect (fun a => (S₂.dist.expect (fun b => g (a, b)) -
            S₁.dist.expect fun a' => S₂.dist.expect fun b => g (a', b)) ^ 2)
        ≤ S₁.dist.expect (fun a => S₂.dist.expect fun b =>
            (g (a, b) - S₁.dist.expect fun a' => g (a', b)) ^ 2) := S₁.dist.expect_mono hpt
      _ = S₂.dist.expect (fun b => S₁.variance fun a => g (a, b)) := by
          simp_rw [S₁.variance_eq_expect_sub_sq]
          exact expect_prod_comm S₁.dist S₂.dist _
  have hdecomp : (S₁.tensor S₂).variance g =
      S₁.dist.expect (fun a => S₂.variance fun b => g (a, b)) +
        S₁.variance (fun a => S₂.dist.expect fun b => g (a, b)) := by
    simp only [variance_def, tensor, FinDist.expect_prod, S₁.dist.expect_sub]
    ring
  linarith

/-- Binary tensorization of `p`-logSob with a common constant `C`. -/
private theorem SatisfiesPLogSob.tensor_same {S₁ : FiniteMarkovSemigroup α}
    {S₂ : FiniteMarkovSemigroup β} {p C : ℝ}
    (h₁ : S₁.SatisfiesPLogSob p C) (h₂ : S₂.SatisfiesPLogSob p C) :
    (S₁.tensor S₂).SatisfiesPLogSob p C := by
  have hstep (K : ℝ) (u v : α × β → ℝ) :
      K * (S₁.tensor S₂).dirichlet u v =
        S₁.dist.expect (fun a => K * S₂.dirichlet (fun b => u (a, b)) (fun b => v (a, b))) +
          S₂.dist.expect (fun b => K * S₁.dirichlet (fun a => u (a, b)) (fun a => v (a, b))) := by
    rw [tensor_dirichlet, mul_add, add_comm, ← S₁.dist.expect_const_mul, ← S₂.dist.expect_const_mul]
  by_cases hp1 : p = 1
  · subst hp1
    rw [satisfiesPLogSob_one_iff] at h₁ h₂ ⊢
    exact fun f hf => (entropy_prod_le S₁ S₂ hf).trans <| (hstep _ _ _).symm ▸ add_le_add
      (S₁.dist.expect_mono fun a => h₂ _ fun b => hf (a, b))
      (S₂.dist.expect_mono fun b => h₁ _ fun a => hf (a, b))
  · by_cases hp0 : p = 0
    · subst hp0
      rw [satisfiesPLogSob_zero_iff] at h₁ h₂ ⊢
      exact fun f hf => (variance_prod_le S₁ S₂ _).trans <| (hstep _ _ _).symm ▸ add_le_add
        (S₁.dist.expect_mono fun a => h₂ _ fun b => hf (a, b))
        (S₂.dist.expect_mono fun b => h₁ _ fun a => hf (a, b))
    · rw [satisfiesPLogSob_of_ne_zero_ne_one_iff _ hp0 hp1] at h₁ h₂ ⊢
      exact fun f hf => (entropy_prod_le S₁ S₂ fun z => Real.rpow_pos_of_pos (hf z) p).trans <|
        (hstep _ _ _).symm ▸ add_le_add
          (S₁.dist.expect_mono fun a => h₂ _ fun b => hf (a, b))
          (S₂.dist.expect_mono fun b => h₁ _ fun a => hf (a, b))

/-- Binary tensorization of `p`-logSob [MosselOleszkiewiczSen2013, Proposition 3.7, p. 12]. -/
theorem SatisfiesPLogSob.tensor {S₁ : FiniteMarkovSemigroup α} {S₂ : FiniteMarkovSemigroup β}
    {p C₁ C₂ : ℝ} (h₁ : S₁.SatisfiesPLogSob p C₁) (h₂ : S₂.SatisfiesPLogSob p C₂) :
    (S₁.tensor S₂).SatisfiesPLogSob p (max C₁ C₂) :=
  (h₁.mono_const (le_max_left _ _)).tensor_same (h₂.mono_const (le_max_right _ _))

/-- Coordinate factorization of a product pmf via `Equiv.piSplitAt`. -/
private theorem finDist_pi_pmf_split {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (μ : ∀ i, FinDist ℝ (γ i)) (i₀ : ι) (x : ∀ i, γ i) :
    (FinDist.pi μ).pmf x =
      (μ i₀).pmf (x i₀) * (FinDist.pi fun j : {i // i ≠ i₀} => μ j.val).pmf (fun j => x j.val) := by
  simp only [FinDist.pi_pmf]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  congr 1
  refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
    fun _ _ => rfl

/-- Updating coordinate `i₀` on `(Equiv.piSplitAt i₀ γ).symm (a, rest)` replaces `a`. -/
private theorem update_piSplitAt {ι : Type*} [DecidableEq ι] {γ : ι → Type*} (i₀ : ι)
    (a b : γ i₀) (rest : ∀ j : {i // i ≠ i₀}, γ j.val) :
    Function.update ((Equiv.piSplitAt i₀ γ).symm (a, rest)) i₀ b =
      (Equiv.piSplitAt i₀ γ).symm (b, rest) := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hi]

/-- Finite indexed **tensor product** of Markov semigroups
[MosselOleszkiewiczSen2013, Section 3.1, pp. 11-12]: generator
`L f x = ∑ i, L_i (a ↦ f (update x i a)) (x i)` on `∀ i, α i` with product distribution
`FinDist.pi (fun i => (S i).dist)`. -/
def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (S : ∀ i, FiniteMarkovSemigroup (γ i)) : FiniteMarkovSemigroup (∀ i, γ i) where
  dist := FinDist.pi fun i => (S i).dist
  pmf_pos := fun x => by
    rw [FinDist.pi_pmf]
    exact Finset.prod_pos fun i _ => (S i).pmf_pos (x i)
  gen := {
    toFun := fun f x => ∑ i : ι, (S i).gen (fun a => f (Function.update x i a)) (x i)
    map_add' := fun f g => funext fun x => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        congrFun ((S i).gen.map_add (fun a => f (Function.update x i a))
          (fun a => g (Function.update x i a))) (x i)
    map_smul' := fun c f => funext fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ =>
        congrFun ((S i).gen.map_smul c (fun a => f (Function.update x i a))) (x i) }
  gen_one := funext fun x => by
    change (∑ i : ι, (S i).gen (fun _ => 1) (x i)) = 0
    simp [fun i => (S i).gen_one]
  gen_selfAdjoint := fun f g => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, FinDist.expect_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    let e := Equiv.piSplitAt i₀ γ
    let ν : FinDist ℝ (∀ j : {i // i ≠ i₀}, γ j.val) := FinDist.pi fun j => (S j.val).dist
    have hsplit (h : (∀ i, γ i) → ℝ) :
        (FinDist.pi fun i => (S i).dist).expect h =
          ν.expect fun rest => (S i₀).dist.expect fun a => h (e.symm (a, rest)) := by
      simp only [FinDist.expect, Finset.mul_sum]
      rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun rest _ => Finset.sum_congr rfl fun a _ => ?_
      rw [finDist_pi_pmf_split _ i₀, show e.symm (a, rest) i₀ = a by simp [e, Equiv.piSplitAt]]
      have hrest : (fun j : {i // i ≠ i₀} => e.symm (a, rest) j.val) = rest :=
        funext fun ⟨j, hj⟩ => by simp [e, Equiv.piSplitAt, hj]
      rw [hrest]
      ring
    rw [hsplit, hsplit]
    refine ν.expect_congr fun rest => ?_
    have hval (a : γ i₀) : e.symm (a, rest) i₀ = a := by simp [e, Equiv.piSplitAt]
    have hupd (h : (∀ i, γ i) → ℝ) (a : γ i₀) :
        (fun b => h (Function.update (e.symm (a, rest)) i₀ b)) = fun b => h (e.symm (b, rest)) :=
      funext fun b => congrArg h (update_piSplitAt i₀ a b rest)
    simp_rw [hupd, hval]
    exact (S i₀).gen_selfAdjoint (fun a => f (e.symm (a, rest))) (fun a => g (e.symm (a, rest)))
  gen_pos_max := fun f x hx =>
    Finset.sum_nonneg fun i _ =>
      (S i).gen_pos_max (fun a => f (Function.update x i a)) (x i) fun a => by
        simpa only [Function.update_eq_self] using hx (Function.update x i a)

/-- Stationary distribution of `FiniteMarkovSemigroup.pi S` is `FinDist.pi`. -/
@[simp, scoped grind =]
theorem pi_dist {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (S : ∀ i, FiniteMarkovSemigroup (γ i)) :
    (FiniteMarkovSemigroup.pi S).dist = FinDist.pi fun i => (S i).dist := by rfl

/-- Generator action of `FiniteMarkovSemigroup.pi S`. -/
@[simp, scoped grind =]
theorem pi_gen {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (S : ∀ i, FiniteMarkovSemigroup (γ i)) (f : (∀ i, γ i) → ℝ) (x : ∀ i, γ i) :
    (FiniteMarkovSemigroup.pi S).gen f x =
      ∑ i : ι, (S i).gen (fun a => f (Function.update x i a)) (x i) := by rfl

/-- Splitting one coordinate off `FiniteMarkovSemigroup.pi` yields a reindexed binary `tensor`. -/
private theorem pi_eq_reindex_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (S : ∀ i, FiniteMarkovSemigroup (γ i)) (i₀ : ι) :
    pi S = ((S i₀).tensor (pi fun j : {i // i ≠ i₀} => S j.val)).reindex
      (Equiv.piSplitAt i₀ γ).symm := by
  let e := Equiv.piSplitAt i₀ γ
  have hdist : (pi S).dist =
      (((S i₀).tensor (pi fun j : {i // i ≠ i₀} => S j.val)).reindex e.symm).dist := by
    ext x
    change (FinDist.pi fun i => (S i).dist).pmf x =
      ((S i₀).dist.prod (FinDist.pi fun j : {i // i ≠ i₀} => (S j.val).dist)).pmf (e x)
    rw [FinDist.prod_pmf]
    exact finDist_pi_pmf_split (fun i => (S i).dist) i₀ x
  have hgen : (pi S).gen =
      (((S i₀).tensor (pi fun j : {i // i ≠ i₀} => S j.val)).reindex e.symm).gen := by
    refine LinearMap.ext fun f => funext fun x => ?_
    change (∑ i : ι, (S i).gen (fun a => f (Function.update x i a)) (x i)) =
      (S i₀).gen (fun a => f (e.symm (a, (e x).2))) (e x).1 +
        ∑ j : {i // i ≠ i₀},
          (S j.val).gen (fun a => f (e.symm ((e x).1, Function.update (e x).2 j a))) ((e x).2 j)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    refine congrArg₂ (· + ·) ?_ ?_
    · have h1 : (fun a => f (e.symm (a, (e x).2))) = fun a => f (Function.update x i₀ a) :=
        funext fun a => congrArg f <| by
          have := update_piSplitAt i₀ (e x).1 a (e x).2
          rw [e.symm_apply_apply] at this
          exact this.symm
      rw [h1]
      rfl
    · refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩) fun i hi => ?_
      have hhi : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have h2 : (fun a => f (e.symm ((e x).1, Function.update (e x).2 ⟨i, hhi⟩ a))) =
          fun a => f (Function.update x i a) :=
        funext fun a => congrArg f <| funext fun j => by
          by_cases hj : j = i₀
          · subst hj
            simp [e, Equiv.piSplitAt, hhi.symm]
          · by_cases hji : j = i
            · subst hji
              simp [e, Equiv.piSplitAt, hhi]
            · have hne : (⟨j, hj⟩ : {k // k ≠ i₀}) ≠ ⟨i, hhi⟩ :=
                fun h => hji (congrArg Subtype.val h)
              simp [e, Equiv.piSplitAt, hj, hji, hne]
      rw [h2]
      rfl
  exact FiniteMarkovSemigroup.ext hdist hgen

/-- **Tensorization of `p`-log-Sobolev inequalities**
[MosselOleszkiewiczSen2013, Proposition 3.7, p. 12]: if each factor `S i` satisfies `p`-logSob
with constant `C i` and `∀ i, C i ≤ C`, then the product semigroup `FiniteMarkovSemigroup.pi S`
satisfies `p`-logSob with constant `C`. -/
theorem SatisfiesPLogSob.pi.{u, v} {ι : Type u} [Fintype ι] [DecidableEq ι] {γ : ι → Type v}
    [∀ i, Fintype (γ i)] {S : ∀ i, FiniteMarkovSemigroup (γ i)} {p : ℝ} {C_i : ι → ℝ} {C : ℝ}
    (hbound : ∀ i, C_i i ≤ C) (hS : ∀ i, (S i).SatisfiesPLogSob p (C_i i)) :
    (FiniteMarkovSemigroup.pi S).SatisfiesPLogSob p C := by
  have haux : ∀ (n : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] {γ : ι → Type v}
      [∀ i, Fintype (γ i)] (S : ∀ i, FiniteMarkovSemigroup (γ i)) (hcard : Fintype.card ι = n),
      (∀ i, (S i).SatisfiesPLogSob p C) → (FiniteMarkovSemigroup.pi S).SatisfiesPLogSob p C := by
    intro n
    induction n with
    | zero =>
      intro ι _ _ γ _ S hcard _
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      exact (FiniteMarkovSemigroup.pi S).satisfiesPLogSob_of_subsingleton p C
    | succ n ih =>
      intro ι _ _ γ _ S hcard hall
      obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      rw [pi_eq_reindex_tensor S i₀]
      have hsub_card : Fintype.card {i : ι // i ≠ i₀} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        omega
      have hrest := ih (fun j : {i // i ≠ i₀} => S j.val) hsub_card fun j => hall j.val
      simpa only [max_self] using ((hall i₀).tensor hrest).reindex (Equiv.piSplitAt i₀ γ).symm
  exact haux (Fintype.card ι) S rfl fun i => (hS i).mono_const (hbound i)

/-! ### Section 4.1 & Section 5: Moment derivative, reverse contraction, duality, tensorization -/

/-- **Log-norm derivative along a moving semigroup path**
[MosselOleszkiewiczSen2013, equation (4.1), p. 12]: for `f > 0`, differentiable `t` with
`0 ≤ t p`, and `p ≠ 0`,
`d/ds (log ‖T_{t(s)} f‖_s)|_{s=p} = (Ent(u^p) - p² t'(p) E(u^{p-1}, u)) / (p² E[u^p])`
where `u = T_{t(p)} f`. -/
theorem hasDerivAt_log_finLpMean_semigroup {t : ℝ → ℝ} {t' p : ℝ} (hp0 : p ≠ 0)
    (ht : HasDerivAt t t' p) (ht_nn : 0 ≤ t p) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    let u := S.semigroup (t p) f
    HasDerivAt (fun s => Real.log (finLpMean S.dist s (S.semigroup (t s) f)))
      ((S.entropy (fun x => u x ^ p) - p ^ 2 * t' * S.dirichlet (fun x => u x ^ (p - 1)) u) /
        (p ^ 2 * S.dist.expect fun x => u x ^ p)) p := by
  intro u
  have hu : ∀ x, 0 < u x := fun x => S.semigroup_pos ht_nn hf x
  have hr (x : α) : u x ^ (p - 1) = u x ^ p / u x := by rw [Real.rpow_sub (hu x), Real.rpow_one]
  have hMpos : 0 < S.dist.expect fun x => u x ^ p :=
    S.expect_pos fun x => Real.rpow_pos_of_pos (hu x) p
  have hux (x : α) : HasDerivAt (fun s => S.semigroup (t s) f x) (-(S.gen u x) * t') p := by
    simpa only [Function.comp_def] using (S.hasDerivAt_semigroup_apply (t p) f x).comp p ht
  have hM : HasDerivAt (fun s => S.dist.expect fun x => S.semigroup (t s) f x ^ s)
      ((S.dist.expect fun x => u x ^ p * Real.log (u x)) -
        p * t' * S.dirichlet (fun x => u x ^ (p - 1)) u) p := by
    have hsum := HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) =>
      ((hux x).rpow (hasDerivAt_id' p) (hu x)).const_mul (S.dist.pmf x)
    refine hsum.congr_deriv ?_
    simp only [dirichlet_def, FinDist.expect, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hr x]
    field_simp [(hu x).ne']
    ring
  have hprod := (hasDerivAt_inv hp0).fun_mul (hM.log hMpos.ne')
  have hev : (fun s => Real.log (finLpMean S.dist s (S.semigroup (t s) f))) =ᶠ[𝓝 p]
      fun s => s⁻¹ * Real.log (S.dist.expect fun x => S.semigroup (t s) f x ^ s) := by
    have hpos_ev : ∀ᶠ s in 𝓝 p, ∀ x, 0 < S.semigroup (t s) f x :=
      Filter.eventually_all.mpr fun x => (hux x).continuousAt.eventually (lt_mem_nhds (hu x))
    filter_upwards [eventually_ne_nhds hp0, hpos_ev] with s hs hsu
    have hMs : 0 < S.dist.expect fun x => S.semigroup (t s) f x ^ s :=
      S.expect_pos fun x => Real.rpow_pos_of_pos (hsu x) s
    rw [finLpMean_of_nonneg S.dist hs fun x => (hsu x).le, Real.log_rpow hMs, mul_comm]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hEnt : S.entropy (fun x => u x ^ p) =
      p * (S.dist.expect fun x => u x ^ p * Real.log (u x)) -
        (S.dist.expect fun x => u x ^ p) * Real.log (S.dist.expect fun x => u x ^ p) := by
    rw [entropy_def, ← S.dist.expect_const_mul]
    congr 1
    exact S.dist.expect_congr fun x => by
      rw [Real.log_rpow (hu x)]
      ring
  rw [hEnt]
  dsimp only [u] at hMpos ⊢
  field_simp [hp0, hMpos.ne']
  ring

/-- **Reverse contraction for concave functions** [MosselOleszkiewiczSen2013, Lemma 5.1, p. 13]:
for any concave `Φ` on a convex set `I`, `t ≥ 0`, and `f` valued in `I`,
`E[Φ(f)] ≤ E[Φ(T_t f)]`. -/
theorem expect_le_expect_comp_semigroup_of_concaveOn {I : Set ℝ} {Φ : ℝ → ℝ}
    (hΦ : ConcaveOn ℝ I Φ) {t : ℝ} (ht : 0 ≤ t) {f : α → ℝ} (hf : ∀ x, f x ∈ I) :
    S.dist.expect (Φ ∘ f) ≤ S.dist.expect (Φ ∘ S.semigroup t f) := by
  classical
  have hpt (x : α) : S.semigroup t (Φ ∘ f) x ≤ Φ (S.semigroup t f x) := by
    rw [S.semigroup_eq_sum_single t (Φ ∘ f) x, S.semigroup_eq_sum_single t f x]
    have hw_nn (y : α) (_ : y ∈ Finset.univ) : 0 ≤ S.semigroup t (Pi.single y 1) x :=
      S.semigroup_nonneg ht (fun z => by
        simp only [Pi.single_apply]
        split_ifs <;> norm_num) x
    have hw_sum : ∑ y : α, S.semigroup t (Pi.single y 1) x = 1 := by
      have h1 := S.semigroup_eq_sum_single t (fun _ => 1) x
      simp only [mul_one, S.semigroup_const] at h1
      exact h1.symm
    simpa only [smul_eq_mul, Function.comp_apply] using
      hΦ.le_map_sum hw_nn hw_sum fun y _ => hf y
  rw [← S.expect_semigroup t (Φ ∘ f)]
  exact S.dist.expect_mono hpt

/-- **Reverse contraction of `L^q` means for `q ≤ 1`**
[MosselOleszkiewiczSen2013, Lemma 5.1, p. 13]: for all `q ≤ 1`, `t ≥ 0`, and positive `f`,
`‖f‖_q ≤ ‖T_t f‖_q`. -/
theorem finLpMean_le_finLpMean_semigroup {q t : ℝ} (hq : q ≤ 1) (ht : 0 ≤ t) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) : finLpMean S.dist q f ≤ finLpMean S.dist q (S.semigroup t f) := by
  have hTf : ∀ x, 0 < S.semigroup t f x := fun x => S.semigroup_pos ht hf x
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · have hderiv_eq (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
        deriv (fun y : ℝ => y ^ q) =ᶠ[𝓝 x] fun y => q * y ^ (q - 1) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact (Real.hasDerivAt_rpow_const (p := q) (Or.inl hy.ne')).deriv
    have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x ^ q) := by
      refine convexOn_of_deriv2_nonneg (convex_Ioi 0)
        (continuousOn_of_forall_continuousAt fun x hx =>
          (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).continuousAt)
        (fun x hx => (Real.hasDerivAt_rpow_const (p := q)
          (Or.inl (interior_subset hx).ne')).differentiableAt.differentiableWithinAt)
        (fun x hx => ((hderiv_eq x (interior_subset hx)).differentiableAt_iff.mpr
          (((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl (interior_subset hx).ne')).const_mul
            q).differentiableAt)).differentiableWithinAt)
        (fun x hx => by
          have hx' : 0 < x := interior_subset hx
          change 0 ≤ deriv (deriv fun y : ℝ => y ^ q) x
          rw [(hderiv_eq x hx').deriv_eq,
            ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx'.ne')).const_mul q).deriv,
            ← mul_assoc]
          exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith))
            (Real.rpow_nonneg hx'.le _))
    have h := S.expect_le_expect_comp_semigroup_of_concaveOn hconv.neg ht hf
    simp only [Function.comp_def, Pi.neg_apply, S.dist.expect_neg, neg_le_neg_iff] at h
    rw [finLpMean_of_nonneg S.dist hneg.ne fun x => (hf x).le,
      finLpMean_of_nonneg S.dist hneg.ne fun x => (hTf x).le]
    exact Real.rpow_le_rpow_of_nonpos
      (S.expect_pos fun x => Real.rpow_pos_of_pos (hTf x) q) h (inv_lt_zero.mpr hneg).le
  · rw [finLpMean_zero, finLpMean_zero]
    exact Real.exp_le_exp.mpr
      (S.expect_le_expect_comp_semigroup_of_concaveOn strictConcaveOn_log_Ioi.concaveOn ht hf)
  · have h := S.expect_le_expect_comp_semigroup_of_concaveOn (Real.concaveOn_rpow hpos.le hq) ht
      fun x => (hf x).le
    rw [finLpMean_of_nonneg S.dist hpos.ne' fun x => (hf x).le,
      finLpMean_of_nonneg S.dist hpos.ne' fun x => (hTf x).le]
    exact Real.rpow_le_rpow (S.dist.expect_nonneg fun x => Real.rpow_nonneg (hf x).le q) h
      (inv_nonneg.mpr hpos.le)

/-- **Standard contraction of `L^p` means for `p ≥ 1`**
[MosselOleszkiewiczSen2013, Section 1.2 p. 3 & Section 5.1 p. 13]: for `1 ≤ p`, `t ≥ 0`, and any
`f : α → ℝ`, `‖T_t f‖_p ≤ ‖f‖_p`. -/
theorem finLpMean_semigroup_le {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (f : α → ℝ) :
    finLpMean S.dist p (S.semigroup t f) ≤ finLpMean S.dist p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ p) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab =>
      (Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans_eq (by
        simp only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])) hp0.le).trans
        ((convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab)⟩
  have h := S.expect_le_expect_comp_semigroup_of_concaveOn hconv.neg ht (f := f) fun _ => trivial
  simp only [Function.comp_def, Pi.neg_apply, S.dist.expect_neg, neg_le_neg_iff] at h
  rw [finLpMean_of_ne_zero S.dist hp0.ne', finLpMean_of_ne_zero S.dist hp0.ne']
  exact Real.rpow_le_rpow (S.dist.expect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) p) h
    (inv_nonneg.mpr hp0.le)

/-- **Duality of reverse hypercontractivity**
[MosselOleszkiewiczSen2013, Proposition 5.3, pp. 13-14; Borell1982]: for `p, q < 1` and `t ≥ 0`,
if `‖f‖_p ≤ ‖T_t f‖_q` holds for all positive `f`, then `‖f‖_{q'} ≤ ‖T_t f‖_{p'}` also holds for
all positive `f`. -/
theorem reverseHC_conjExponent {p q t : ℝ} (hp : p < 1) (hq : q < 1) (ht : 0 ≤ t)
    (h : ∀ f : α → ℝ, (∀ x, 0 < f x) → finLpMean S.dist p f ≤ finLpMean S.dist q (S.semigroup t f))
    {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean S.dist (Real.conjExponent q) f ≤
      finLpMean S.dist (Real.conjExponent p) (S.semigroup t f) := by
  have hTf : ∀ x, 0 < S.semigroup t f x := fun x => S.semigroup_pos ht hf x
  obtain ⟨⟨g, hg, hg1, hEq⟩, _⟩ := finLpMean_isLeast_expect_mul S.dist
    (conjExponent_lt_one_of_lt_one hp) hTf
  rw [conjExponent_involutive hp.ne] at hg1
  rw [hEq]
  have hsym : (S.dist.expect fun x => S.semigroup t f x * g x) =
      S.dist.expect fun x => f x * S.semigroup t g x := by
    simp_rw [mul_comm (S.semigroup t f _)]
    exact S.semigroup_selfAdjoint t g f
  rw [hsym]
  have hTg : ∀ x, 0 < S.semigroup t g x := fun x => S.semigroup_pos ht hg x
  have hTg1 : 1 ≤ finLpMean S.dist q (S.semigroup t g) := hg1.trans (h g hg)
  exact (finLpMean_isLeast_expect_mul S.dist (conjExponent_lt_one_of_lt_one hq) hf).2
    ⟨S.semigroup t g, hTg, by rwa [conjExponent_involutive hq.ne], rfl⟩

/-- Left-factor generator `L₁ ⊗ Id` lifted to `(α × β → ℝ) →L[ℝ] (α × β → ℝ)`. -/
private noncomputable def liftGenLeft (S₁ : FiniteMarkovSemigroup α) (β : Type*) [Fintype β] :
    (α × β → ℝ) →L[ℝ] (α × β → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun g w => S₁.gen (fun a => g (a, w.2)) w.1
    map_add' := fun g₁ g₂ => funext fun w =>
      congrFun (S₁.gen.map_add (fun a => g₁ (a, w.2)) (fun a => g₂ (a, w.2))) w.1
    map_smul' := fun c g => funext fun w =>
      congrFun (S₁.gen.map_smul c (fun a => g (a, w.2))) w.1 }

/-- Right-factor generator `Id ⊗ L₂` lifted to `(α × β → ℝ) →L[ℝ] (α × β → ℝ)`. -/
private noncomputable def liftGenRight (α : Type*) [Fintype α] (S₂ : FiniteMarkovSemigroup β) :
    (α × β → ℝ) →L[ℝ] (α × β → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun g w => S₂.gen (fun b => g (w.1, b)) w.2
    map_add' := fun g₁ g₂ => funext fun w =>
      congrFun (S₂.gen.map_add (fun b => g₁ (w.1, b)) (fun b => g₂ (w.1, b))) w.2
    map_smul' := fun c g => funext fun w =>
      congrFun (S₂.gen.map_smul c (fun b => g (w.1, b))) w.2 }

/-- `L₁ ⊗ Id` and `Id ⊗ L₂` commute on `α × β → ℝ`. -/
private theorem liftGenLeft_comm_liftGenRight (S₁ : FiniteMarkovSemigroup α)
    (S₂ : FiniteMarkovSemigroup β) :
    liftGenLeft S₁ β * liftGenRight α S₂ = liftGenRight α S₂ * liftGenLeft S₁ β := by
  classical
  ext g w
  have hg : g = ∑ p : α × β, g p • Pi.single (M := fun _ => ℝ) p (1 : ℝ) := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => congrArg (g p * ·) ?_
  have hp1 (b : β) : (fun a => Pi.single (M := fun _ => ℝ) p (1 : ℝ) (a, b)) =
      (if b = p.2 then (1 : ℝ) else 0) • Pi.single p.1 1 := funext fun a => by
    by_cases ha : a = p.1 <;> by_cases hb : b = p.2 <;> simp [Prod.ext_iff, ha, hb]
  have hp2 (a : α) : (fun b => Pi.single (M := fun _ => ℝ) p (1 : ℝ) (a, b)) =
      (if a = p.1 then (1 : ℝ) else 0) • Pi.single p.2 1 := funext fun b => by
    by_cases ha : a = p.1 <;> by_cases hb : b = p.2 <;> simp [Prod.ext_iff, ha, hb]
  change S₁.gen (fun a => S₂.gen (fun b => Pi.single (M := fun _ => ℝ) p (1 : ℝ) (a, b)) w.2) w.1 =
    S₂.gen (fun b => S₁.gen (fun a => Pi.single (M := fun _ => ℝ) p (1 : ℝ) (a, b)) w.1) w.2
  simp_rw [hp1, hp2, map_smul, Pi.smul_apply, smul_eq_mul]
  have hL1 : (fun a => (if a = p.1 then (1 : ℝ) else 0) * S₂.gen (Pi.single p.2 1) w.2) =
      S₂.gen (Pi.single p.2 1) w.2 • Pi.single p.1 1 := funext fun a => by
    by_cases ha : a = p.1 <;> simp [ha]
  have hL2 : (fun b => (if b = p.2 then (1 : ℝ) else 0) * S₁.gen (Pi.single p.1 1) w.1) =
      S₁.gen (Pi.single p.1 1) w.1 • Pi.single p.2 1 := funext fun b => by
    by_cases hb : b = p.2 <;> simp [hb]
  rw [hL1, hL2, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm]

/-- Intertwining a lifted generator with a factor semigroup via an evaluation map. -/
private theorem exp_intertwine_apply {E γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype γ] (ev : E →L[ℝ] (γ → ℝ)) (A : E →L[ℝ] E)
    (S : FiniteMarkovSemigroup γ) (t : ℝ)
    (hconj : ev.comp (t • (-A)) = (t • (-S.gen.toContinuousLinearMap)).comp ev) (g : E) (z : γ) :
    ev (NormedSpace.exp (t • (-A)) g) z = S.semigroup t (ev g) z := by
  rw [semigroup_def]
  exact congrFun (map_exp_of_intertwine ev hconj g) z

/-- Factorization of the binary tensor semigroup:
`(S₁.tensor S₂).semigroup t f (a, b) = T_t^{(1)} (a' ↦ T_t^{(2)} (b' ↦ f (a', b')) b) a`. -/
theorem tensor_semigroup (S₁ : FiniteMarkovSemigroup α) (S₂ : FiniteMarkovSemigroup β)
    (t : ℝ) (f : α × β → ℝ) (z : α × β) :
    (S₁.tensor S₂).semigroup t f z =
      S₁.semigroup t (fun a => S₂.semigroup t (fun b => f (a, b)) z.2) z.1 := by
  set L₁ := liftGenLeft S₁ β
  set L₂ := liftGenRight α S₂
  have hcomm : Commute (t • (-L₁)) (t • (-L₂)) :=
    ((Commute.neg_right (Commute.neg_left
      (liftGenLeft_comm_liftGenRight S₁ S₂))).smul_left t).smul_right t
  have hsum : t • (-(S₁.tensor S₂).gen.toContinuousLinearMap) = t • (-L₁) + t • (-L₂) := by
    ext g w
    simp [tensor, L₁, L₂, liftGenLeft, liftGenRight, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  let ev₁ : (α × β → ℝ) →L[ℝ] (α → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun h a => h (a, z.2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hexp₁ : ev₁ (NormedSpace.exp (t • (-L₁)) (NormedSpace.exp (t • (-L₂)) f)) z.1 =
      S₁.semigroup t (ev₁ (NormedSpace.exp (t • (-L₂)) f)) z.1 :=
    exp_intertwine_apply ev₁ L₁ S₁ t (by
      ext h a
      simp [ev₁, L₁, liftGenLeft]) _ z.1
  have hexp_add := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    ((expSeries_radius_eq_top ℝ ((α × β → ℝ) →L[ℝ] (α × β → ℝ))).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ ((α × β → ℝ) →L[ℝ] (α × β → ℝ))).symm ▸ edist_lt_top _ _)
  rw [semigroup_def, hsum, hexp_add]
  change ev₁ (NormedSpace.exp (t • (-L₁)) (NormedSpace.exp (t • (-L₂)) f)) z.1 = _
  rw [hexp₁]
  congr 1
  refine funext fun a => ?_
  let ev₂ : (α × β → ℝ) →L[ℝ] (β → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun h b => h (a, b), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact exp_intertwine_apply ev₂ L₂ S₂ t (by
    ext h b
    simp [ev₂, L₂, liftGenRight]) f z.2

/-- Binary tensorization of reverse hypercontractivity
[MosselOleszkiewiczSen2013, Lemma 5.4, p. 14]. -/
theorem reverseHC_tensor {S₁ : FiniteMarkovSemigroup α} {S₂ : FiniteMarkovSemigroup β}
    {p q t : ℝ} (hqp : q ≤ p) (ht : 0 ≤ t)
    (h₁ : ∀ f : α → ℝ, (∀ x, 0 < f x) →
      finLpMean S₁.dist p f ≤ finLpMean S₁.dist q (S₁.semigroup t f))
    (h₂ : ∀ g : β → ℝ, (∀ y, 0 < g y) →
      finLpMean S₂.dist p g ≤ finLpMean S₂.dist q (S₂.semigroup t g))
    {f : α × β → ℝ} (hf : ∀ z, 0 < f z) :
    finLpMean (S₁.tensor S₂).dist p f ≤
      finLpMean (S₁.tensor S₂).dist q ((S₁.tensor S₂).semigroup t f) := by
  let G : α → β → ℝ := fun a b => S₂.semigroup t (fun b' => f (a, b')) b
  have hG : ∀ a b, 0 < G a b := fun a b => S₂.semigroup_pos ht (fun b' => hf (a, b')) b
  have hT (z : α × β) : (S₁.tensor S₂).semigroup t f z = S₁.semigroup t (fun a => G a z.2) z.1 :=
    tensor_semigroup S₁ S₂ t f z
  rw [tensor_dist]
  have hswap (u : α × β → ℝ) :
      finLpMean (S₁.dist.prod S₂.dist) q u =
        finLpMean S₂.dist q fun b => finLpMean S₁.dist q fun a => u (a, b) := by
    have hcomm (v : α × β → ℝ) :
        (S₁.dist.prod S₂.dist).expect v = (S₂.dist.prod S₁.dist).expect fun z => v (z.2, z.1) := by
      rw [FinDist.expect_prod, FinDist.expect_prod]
      exact expect_prod_comm S₁.dist S₂.dist fun a b => v (a, b)
    rw [← finLpMean_prod S₂.dist S₁.dist q fun z => u (z.2, z.1)]
    by_cases hq : q = 0
    · simp only [hq, finLpMean_zero, hcomm]
    · simp only [finLpMean_of_ne_zero _ hq, hcomm]
  rw [finLpMean_prod S₁.dist S₂.dist p f, hswap]
  simp_rw [hT]
  calc finLpMean S₁.dist p (fun a => finLpMean S₂.dist p fun b => f (a, b))
      ≤ finLpMean S₁.dist p (fun a => finLpMean S₂.dist q fun b => G a b) :=
        finLpMean_mono S₁.dist p (fun a => finLpMean_pos S₂.dist p fun b => hf (a, b))
          fun a => h₂ (fun b => f (a, b)) fun b => hf (a, b)
    _ ≤ finLpMean S₂.dist q (fun b => finLpMean S₁.dist p fun a => G a b) :=
        finLpMean_finLpMean_le S₁.dist S₂.dist hqp hG
    _ ≤ finLpMean S₂.dist q (fun b => finLpMean S₁.dist q (S₁.semigroup t fun a => G a b)) :=
        finLpMean_mono S₂.dist q (fun b => finLpMean_pos S₁.dist p fun a => hG a b)
          fun b => h₁ (fun a => G a b) fun a => hG a b

/-- **Tensorization of reverse hypercontractivity** [MosselOleszkiewiczSen2013, Lemma 5.4, p. 14]:
for `q ≤ p` and `t ≥ 0`, if each factor `S i` satisfies `‖f‖_p ≤ ‖T_t^{(i)} f‖_q` for all positive
`f`, then the product semigroup `FiniteMarkovSemigroup.pi S` satisfies `‖f‖_p ≤ ‖T_t f‖_q` for all
positive `f`. -/
theorem reverseHC_pi.{u, v} {ι : Type u} [Fintype ι] [DecidableEq ι] {γ : ι → Type v}
    [∀ i, Fintype (γ i)] (S : ∀ i, FiniteMarkovSemigroup (γ i)) {p q t : ℝ} (hqp : q ≤ p)
    (ht : 0 ≤ t)
    (hS : ∀ i (f : γ i → ℝ), (∀ x, 0 < f x) →
      finLpMean (S i).dist p f ≤ finLpMean (S i).dist q ((S i).semigroup t f))
    {f : (∀ i, γ i) → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean (FiniteMarkovSemigroup.pi S).dist p f ≤
      finLpMean (FiniteMarkovSemigroup.pi S).dist q
        ((FiniteMarkovSemigroup.pi S).semigroup t f) := by
  have haux : ∀ (n : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] {γ : ι → Type v}
      [∀ i, Fintype (γ i)] (S : ∀ i, FiniteMarkovSemigroup (γ i)) (hcard : Fintype.card ι = n),
      (∀ i (g : γ i → ℝ), (∀ x, 0 < g x) →
        finLpMean (S i).dist p g ≤ finLpMean (S i).dist q ((S i).semigroup t g)) →
      ∀ (f : (∀ i, γ i) → ℝ), (∀ x, 0 < f x) →
        finLpMean (FiniteMarkovSemigroup.pi S).dist p f ≤
          finLpMean (FiniteMarkovSemigroup.pi S).dist q
            ((FiniteMarkovSemigroup.pi S).semigroup t f) := by
    intro n
    induction n with
    | zero =>
      intro ι _ _ γ _ S hcard _ f hf
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      exact (FiniteMarkovSemigroup.pi S).finLpMean_le_semigroup_of_subsingleton p q t hf
    | succ n ih =>
      intro ι _ _ γ _ S hcard hfac f hf
      obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      rw [pi_eq_reindex_tensor S i₀]
      set e := (Equiv.piSplitAt i₀ γ).symm
      set R := (S i₀).tensor (pi fun j : {i // i ≠ i₀} => S j.val)
      have hsub : Fintype.card {i : ι // i ≠ i₀} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        omega
      rw [R.reindex_finLpMean e p f, R.reindex_finLpMean e q,
        show (R.reindex e).semigroup t f ∘ e = R.semigroup t (f ∘ e) from
          funext fun z => by simpa [Function.comp_def] using R.reindex_semigroup e t f (e z)]
      exact reverseHC_tensor hqp ht (hfac i₀) (ih (fun j => S j.val) hsub fun j => hfac j.val)
        fun z => hf (e z)
  exact haux (Fintype.card ι) S rfl hS f hf

/-! ### Section 6: Reverse hypercontractivity from `r`-log-Sobolev (MOS13 pp. 4, 14-15) -/

/-- Derivative of the MOS13 time schedule `s ↦ (C / 4) log ((1 - s) / (1 - p))`. -/
private theorem hasDerivAt_log_ratio {C p s : ℝ} (hp1 : p < 1) (hs1 : s < 1) :
    HasDerivAt (fun u => (C / 4) * Real.log ((1 - u) / (1 - p))) (C / (4 * (s - 1))) s := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs1
  have h2 : 0 < 1 - p := sub_pos.mpr hp1
  have hdiv : HasDerivAt (fun u => (1 - u) / (1 - p)) (-1 / (1 - p)) s := by
    simpa using ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).div_const (1 - p)
  convert (hdiv.log (div_pos h1 h2).ne').const_mul (C / 4) using 1
  field_simp [h1.ne', h2.ne', (show s - 1 ≠ 0 by linarith)]
  ring

/-- Forward direction of Proposition 6.1 on the positive segment `0 < q ≤ p ≤ r`. -/
private theorem reverseHC_of_satisfiesPLogSob_pos {r p q C t : ℝ} (hr1 : r < 1) (hC : 0 < C)
    (hLSI : S.SatisfiesPLogSob r C) (hq0 : 0 < q) (hqp : q ≤ p) (hpr : p ≤ r)
    (ht : (C / 4) * Real.log ((1 - q) / (1 - p)) ≤ t) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean S.dist p f ≤ finLpMean S.dist q (S.semigroup t f) := by
  set tpath : ℝ → ℝ := fun s => (C / 4) * Real.log ((1 - s) / (1 - p))
  have hp1 : p < 1 := hpr.trans_lt hr1
  have htpath_nn (s : ℝ) (hs : s ∈ Set.Icc q p) : 0 ≤ tpath s :=
    mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith [hs.2])))
  set φ : ℝ → ℝ := fun s => Real.log (finLpMean S.dist s (S.semigroup (tpath s) f))
  set φ' : ℝ → ℝ := fun s =>
    let u := S.semigroup (tpath s) f
    (S.entropy (fun x => u x ^ s) -
        s ^ 2 * (C / (4 * (s - 1))) * S.dirichlet (fun x => u x ^ (s - 1)) u) /
      (s ^ 2 * S.dist.expect fun x => u x ^ s)
  have hanti : AntitoneOn φ (Set.Icc q p) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ') (convex_Icc q p) (fun s hs => ?_)
      (fun s hs => ?_) (fun s hs => ?_)
    · exact (S.hasDerivAt_log_finLpMean_semigroup (hq0.trans_le hs.1).ne'
        (hasDerivAt_log_ratio hp1 (hs.2.trans_lt hp1))
        (htpath_nn s hs) hf).continuousAt.continuousWithinAt
    · have hs' : s ∈ Set.Icc q p := interior_subset hs
      exact (S.hasDerivAt_log_finLpMean_semigroup (hq0.trans_le hs'.1).ne'
        (hasDerivAt_log_ratio hp1 (hs'.2.trans_lt hp1)) (htpath_nn s hs') hf).hasDerivWithinAt
    · have hs' : s ∈ Set.Icc q p := interior_subset hs
      have hs0 : 0 < s := hq0.trans_le hs'.1
      have hs1 : s < 1 := hs'.2.trans_lt hp1
      have hs_lsi : S.SatisfiesPLogSob s C :=
        hLSI.mono hs0.le (hs'.2.trans hpr) (by linarith)
      rw [S.satisfiesPLogSob_of_ne_zero_ne_one_iff hs0.ne' hs1.ne] at hs_lsi
      set u := S.semigroup (tpath s) f
      have hu : ∀ x, 0 < u x := fun x => S.semigroup_pos (htpath_nn s hs') hf x
      have hnum : S.entropy (fun x => u x ^ s) -
          s ^ 2 * (C / (4 * (s - 1))) * S.dirichlet (fun x => u x ^ (s - 1)) u ≤ 0 := by
        have hc : s ^ 2 * (C / (4 * (s - 1))) = C * s ^ 2 / (4 * (s - 1)) := by ring
        rw [hc]
        linarith [hs_lsi u hu]
      have hden : 0 < s ^ 2 * S.dist.expect fun x => u x ^ s :=
        mul_pos (sq_pos_of_pos hs0) (S.expect_pos fun x => Real.rpow_pos_of_pos (hu x) s)
      exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  have htp : tpath p = 0 := by simp [tpath, div_self (show 1 - p ≠ 0 by linarith)]
  have hbase : finLpMean S.dist p f ≤ finLpMean S.dist q (S.semigroup (tpath q) f) := by
    have h1 : Real.log (finLpMean S.dist p f) ≤
        Real.log (finLpMean S.dist q (S.semigroup (tpath q) f)) := by
      simpa only [φ, htp, semigroup_zero] using hanti ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
    exact (Real.log_le_log_iff (finLpMean_pos S.dist p hf)
      (finLpMean_pos S.dist q fun x => S.semigroup_pos (htpath_nn q ⟨le_rfl, hqp⟩) hf x)).mp h1
  have hsplit : S.semigroup t f = S.semigroup (t - tpath q) (S.semigroup (tpath q) f) := by
    rw [← S.semigroup_add, sub_add_cancel]
  rw [hsplit]
  exact hbase.trans (S.finLpMean_le_finLpMean_semigroup (hqp.trans_lt hp1).le
    (sub_nonneg.mpr ht) fun x => S.semigroup_pos (htpath_nn q ⟨le_rfl, hqp⟩) hf x)

/-- Endpoint `q = 0` of Proposition 6.1: for `0 ≤ p₀ ≤ r < 1` and
`t₀ ≥ (C / 4) log (1 / (1 - p₀))`, `‖g‖_{p₀} ≤ ‖T_{t₀} g‖_0`. -/
private theorem reverseHC_to_zero {r p₀ C t₀ : ℝ} (hr1 : r < 1) (hC : 0 < C)
    (hLSI : S.SatisfiesPLogSob r C) (hp₀ : 0 ≤ p₀) (hpr₀ : p₀ ≤ r)
    (ht₀ : (C / 4) * Real.log (1 / (1 - p₀)) ≤ t₀) {g : α → ℝ} (hg : ∀ x, 0 < g x) :
    finLpMean S.dist p₀ g ≤ finLpMean S.dist 0 (S.semigroup t₀ g) := by
  rcases hp₀.eq_or_lt with rfl | hp₀pos
  · exact S.finLpMean_le_finLpMean_semigroup zero_le_one (by simpa using ht₀) hg
  · have ht₀nn : 0 ≤ t₀ := (mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))).trans ht₀
    have hseq : ∀ n : ℕ, finLpMean S.dist p₀ g ≤
        finLpMean S.dist (p₀ / (n + 2 : ℝ)) (S.semigroup t₀ g) := fun n => by
      have hqn : 0 < p₀ / (n + 2 : ℝ) := div_pos hp₀pos (by positivity)
      have hqle : p₀ / (n + 2 : ℝ) ≤ p₀ := div_le_self hp₀pos.le (by linarith)
      have ht_le : (C / 4) * Real.log ((1 - p₀ / (n + 2 : ℝ)) / (1 - p₀)) ≤ t₀ := by
        have hlog_le : Real.log ((1 - p₀ / (n + 2 : ℝ)) / (1 - p₀)) ≤ Real.log (1 / (1 - p₀)) :=
          Real.log_le_log (div_pos (by linarith) (by linarith))
            (div_le_div_of_nonneg_right (by linarith) (by linarith))
        exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans ht₀
      exact S.reverseHC_of_satisfiesPLogSob_pos hr1 hC hLSI hqn hqle hpr₀ ht_le hg
    have htend : Tendsto (fun n : ℕ => finLpMean S.dist (p₀ / (n + 2 : ℝ)) (S.semigroup t₀ g))
        atTop (𝓝 (finLpMean S.dist 0 (S.semigroup t₀ g))) := by
      have hdiv : Tendsto (fun n : ℕ => p₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ((continuous_finLpMean S.dist fun x => S.semigroup_pos ht₀nn hg x).tendsto 0).comp hdiv
    exact ge_of_tendsto htend (Eventually.of_forall hseq)

/-- **General reverse hypercontractivity from `r`-logSob (`r < 1`)**
[MosselOleszkiewiczSen2013, Proposition 6.1 forward, p. 14]: if `r < 1`, `S.SatisfiesPLogSob r C`,
`r' ≤ q ≤ p ≤ r`, and `t ≥ (C / 4) log ((1 - q) / (1 - p))`, then `‖f‖_p ≤ ‖T_t f‖_q` for every
positive `f`. -/
theorem reverseHC_of_satisfiesPLogSob_lt_one {r p q C t : ℝ} (hr1 : r < 1)
    (hLSI : S.SatisfiesPLogSob r C) (hr'q : Real.conjExponent r ≤ q) (hqp : q ≤ p)
    (hpr : p ≤ r) (ht : (C / 4) * Real.log ((1 - q) / (1 - p)) ≤ t) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) :
    finLpMean S.dist p f ≤ finLpMean S.dist q (S.semigroup t f) := by
  rcases le_or_gt C 0 with hC | hC
  · have : Subsingleton α := hLSI.subsingleton_of_nonpos hC
    exact S.finLpMean_le_semigroup_of_subsingleton p q t hf
  have hq1 : q < 1 := hqp.trans_lt (hpr.trans_lt hr1)
  have hp1 : p < 1 := hpr.trans_lt hr1
  by_cases hqpos : 0 < q
  · exact S.reverseHC_of_satisfiesPLogSob_pos hr1 hC hLSI hqpos hqp hpr ht hf
  · push Not at hqpos
    by_cases hpneg : p < 0
    · have ht_nn : 0 ≤ t := (mul_nonneg (by positivity)
        (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))).trans ht
      have hdual_t :
          (C / 4) * Real.log ((1 - Real.conjExponent p) / (1 - Real.conjExponent q)) ≤ t := by
        rw [one_sub_conjExponent hp1.ne, one_sub_conjExponent hq1.ne, inv_div_inv]
        exact ht
      have hstep := S.reverseHC_conjExponent (conjExponent_lt_one_of_lt_one hq1)
        (conjExponent_lt_one_of_lt_one hp1) ht_nn
        (fun g hg => S.reverseHC_of_satisfiesPLogSob_pos hr1 hC hLSI
          (conjExponent_pos_of_neg hpneg) (conjExponent_le_conjExponent_of_lt_one hqp hp1)
          (by simpa [conjExponent_involutive hr1.ne] using
            conjExponent_le_conjExponent_of_lt_one hr'q hq1)
          hdual_t hg) hf
      rwa [conjExponent_involutive hp1.ne, conjExponent_involutive hq1.ne] at hstep
    · push Not at hpneg
      set t₁ := (C / 4) * Real.log (1 / (1 - p))
      have ht₁_nn : 0 ≤ t₁ := mul_nonneg (by positivity)
        (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))
      have hadd : (C / 4) * Real.log (1 - q) + t₁ = (C / 4) * Real.log ((1 - q) / (1 - p)) := by
        rw [← mul_add, ← Real.log_mul (by linarith) (div_pos one_pos (by linarith)).ne',
          mul_one_div]
      have ht₂ : (C / 4) * Real.log (1 - q) ≤ t - t₁ := by linarith
      have hq'0 : 0 ≤ Real.conjExponent q :=
        hqpos.eq_or_lt.elim (fun h => by simp [h]) fun h => (conjExponent_pos_of_neg h).le
      have hq'r : Real.conjExponent q ≤ r := by
        simpa [conjExponent_involutive hr1.ne] using
          conjExponent_le_conjExponent_of_lt_one hr'q hq1
      have ht₂' : (C / 4) * Real.log (1 / (1 - Real.conjExponent q)) ≤ t - t₁ := by
        rwa [one_sub_conjExponent hq1.ne, one_div, inv_inv]
      have ht₂_nn : 0 ≤ t - t₁ :=
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))).trans ht₂
      rw [show S.semigroup t f = S.semigroup (t - t₁) (S.semigroup t₁ f) by
        rw [← S.semigroup_add, sub_add_cancel]]
      have hstep1 := S.reverseHC_to_zero hr1 hC hLSI hpneg hpr le_rfl hf
      have hstep2 := S.reverseHC_conjExponent (conjExponent_lt_one_of_lt_one hq1) zero_lt_one
        ht₂_nn (fun g hg => S.reverseHC_to_zero hr1 hC hLSI hq'0 hq'r ht₂' hg)
        (fun x => S.semigroup_pos ht₁_nn hf x)
      rw [conjExponent_zero, conjExponent_involutive hq1.ne] at hstep2
      exact hstep1.trans hstep2

/-- **Converse of Proposition 6.1** [MosselOleszkiewiczSen2013, Proposition 6.1 converse, p. 14]:
if `0 < r < 1` and `‖f‖_r ≤ ‖T_{(C/4) log ((1-q)/(1-r))} f‖_q` for all `0 < q < r` and positive
`f`, then `S.SatisfiesPLogSob r C`. -/
theorem satisfiesPLogSob_of_reverseHC_lt_one {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : ∀ {q : ℝ}, 0 < q → q < r → ∀ f : α → ℝ, (∀ x, 0 < f x) →
      finLpMean S.dist r f ≤
        finLpMean S.dist q (S.semigroup ((C / 4) * Real.log ((1 - q) / (1 - r))) f)) :
    S.SatisfiesPLogSob r C := by
  rw [S.satisfiesPLogSob_of_ne_zero_ne_one_iff hr0.ne' hr1.ne]
  intro f hf
  set tpath : ℝ → ℝ := fun q => (C / 4) * Real.log ((1 - q) / (1 - r))
  have htr : tpath r = 0 := by simp [tpath, div_self (show 1 - r ≠ 0 by linarith)]
  have hderiv := S.hasDerivAt_log_finLpMean_semigroup (t := tpath) hr0.ne'
    (hasDerivAt_log_ratio hr1 hr1) (htr.symm ▸ le_rfl) hf
  simp only [htr, semigroup_zero] at hderiv
  have hnonpos : (S.entropy (fun x => f x ^ r) -
      r ^ 2 * (C / (4 * (r - 1))) * S.dirichlet (fun x => f x ^ (r - 1)) f) /
      (r ^ 2 * S.dist.expect fun x => f x ^ r) ≤ 0 := by
    refine le_of_tendsto hderiv.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hr0)] with δ hδ
    have hq0 : 0 < r + δ := by linarith [hδ.1]
    have hqr : r + δ < r := by linarith [hδ.2]
    have hle := h hq0 hqr f hf
    have hlog : Real.log (finLpMean S.dist r f) ≤
        Real.log (finLpMean S.dist (r + δ) (S.semigroup (tpath (r + δ)) f)) :=
      Real.log_le_log (finLpMean_pos S.dist r hf) hle
    simp only [htr, semigroup_zero, smul_eq_mul, inv_mul_eq_div]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlog) hδ.2.le
  have hden : 0 < r ^ 2 * S.dist.expect fun x => f x ^ r :=
    mul_pos (sq_pos_of_pos hr0) (S.expect_pos fun x => Real.rpow_pos_of_pos (hf x) r)
  have hnum : S.entropy (fun x => f x ^ r) -
      r ^ 2 * (C / (4 * (r - 1))) * S.dirichlet (fun x => f x ^ (r - 1)) f ≤ 0 :=
    ((div_nonpos_iff.mp hnonpos).resolve_left (fun h' => by linarith [h'.2])).1
  have hcoeff : r ^ 2 * (C / (4 * (r - 1))) = C * r ^ 2 / (4 * (r - 1)) := by ring
  rw [hcoeff] at hnum
  linarith

/-- **General reverse hypercontractivity from `r`-logSob (`r ≥ 1`)**
[MosselOleszkiewiczSen2013, Theorem 1.10 & Corollary 6.3 forward, pp. 4, 15]: if `1 ≤ r` and
`S.SatisfiesPLogSob r C`, then for all `q ≤ p < 1`, `t ≥ (C / 4) log ((1 - q) / (1 - p))`, and
positive `f`, `‖f‖_p ≤ ‖T_t f‖_q`. -/
theorem reverseHC_of_satisfiesPLogSob {r p q C t : ℝ} (hr : 1 ≤ r)
    (hLSI : S.SatisfiesPLogSob r C) (hqp : q ≤ p) (hp1 : p < 1)
    (ht : (C / 4) * Real.log ((1 - q) / (1 - p)) ≤ t) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean S.dist p f ≤ finLpMean S.dist q (S.semigroup t f) := by
  have h1 : S.SatisfiesPLogSob 1 C := by
    by_cases hr2 : r ≤ 2
    · exact hLSI.mono zero_le_one hr hr2
    · push Not at hr2
      have hr'2 : Real.conjExponent r ≤ 2 := by
        rw [Real.conjExponent]
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      exact (hLSI.conjExponent (by linarith)).mono zero_le_one
        ((Real.HolderConjugate.conjExponent (by linarith)).symm.lt).le hr'2
  set q₀ := min q (-1)
  have hq₀_neg : q₀ < 0 := (min_le_right q (-1)).trans_lt (by norm_num)
  set s := max ((p + 1) / 2) (Real.conjExponent q₀)
  have hs0 : 0 < s := (conjExponent_pos_of_neg hq₀_neg).trans_le (le_max_right _ _)
  have hs1 : s < 1 :=
    max_lt (by linarith) (conjExponent_lt_one_of_lt_one (hq₀_neg.trans zero_lt_one))
  have hs'q : Real.conjExponent s ≤ q :=
    (show Real.conjExponent s ≤ q₀ by
      simpa [conjExponent_involutive (show q₀ ≠ 1 by linarith)] using
        conjExponent_le_conjExponent_of_lt_one
          (le_max_right ((p + 1) / 2) (Real.conjExponent q₀)) hs1).trans
      (min_le_left q (-1))
  exact S.reverseHC_of_satisfiesPLogSob_lt_one hs1 (h1.mono hs0.le hs1.le (by norm_num)) hs'q hqp
    ((by linarith : p ≤ (p + 1) / 2).trans (le_max_left _ _)) ht hf

/-- **Converse of Corollary 6.3** [MosselOleszkiewiczSen2013, Corollary 6.3 converse, p. 15]:
if `‖f‖_p ≤ ‖T_{(C/4) log ((1-q)/(1-p))} f‖_q` for all `0 < q < p < 1` and positive `f`, then
`S.SatisfiesPLogSob 1 C`. -/
theorem satisfiesPLogSob_one_of_reverseHC {C : ℝ}
    (h : ∀ {p q : ℝ}, 0 < q → q < p → p < 1 → ∀ f : α → ℝ, (∀ x, 0 < f x) →
      finLpMean S.dist p f ≤
        finLpMean S.dist q (S.semigroup ((C / 4) * Real.log ((1 - q) / (1 - p))) f)) :
    S.SatisfiesPLogSob 1 C := by
  rw [S.satisfiesPLogSob_one_iff]
  intro f hf
  have hr_lsi (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      S.entropy (fun x => f x ^ r) ≤
        (C * r ^ 2 / 4) * (S.dirichlet (fun x => f x ^ (r - 1)) f / (r - 1)) := by
    have hlsi := S.satisfiesPLogSob_of_reverseHC_lt_one hr0 hr1
      (fun hq0 hqr g hg => h hq0 hqr hr1 g hg)
    rw [S.satisfiesPLogSob_of_ne_zero_ne_one_iff hr0.ne' hr1.ne] at hlsi
    have hring : C * r ^ 2 / (4 * (r - 1)) * S.dirichlet (fun x => f x ^ (r - 1)) f =
        C * r ^ 2 / 4 * (S.dirichlet (fun x => f x ^ (r - 1)) f / (r - 1)) := by
      field_simp [sub_ne_zero.mpr hr1.ne]
    simpa only [hring] using hlsi f hf
  have hLHS : Tendsto (fun r : ℝ => S.entropy fun x => f x ^ r) (𝓝[<] 1) (𝓝 (S.entropy f)) := by
    have hcont : Continuous (fun r : ℝ => S.entropy fun x => f x ^ r) := by
      simp_rw [entropy_def, FinDist.expect]
      have hc1 : Continuous (fun r : ℝ =>
          ∑ x : α, S.dist.pmf x * (f x ^ r * Real.log (f x ^ r))) :=
        continuous_finsetSum Finset.univ fun x _ =>
          continuous_const.mul ((continuous_const.rpow continuous_id fun _ => Or.inl (hf x).ne').mul
            ((continuous_const.rpow continuous_id fun _ => Or.inl (hf x).ne').log
              fun r => (Real.rpow_pos_of_pos (hf x) r).ne'))
      have hc2 : Continuous (fun r : ℝ => ∑ x : α, S.dist.pmf x * f x ^ r) :=
        continuous_finsetSum Finset.univ fun x _ =>
          continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl (hf x).ne')
      exact hc1.sub (hc2.mul (hc2.log fun r =>
        (S.expect_pos fun x => Real.rpow_pos_of_pos (hf x) r).ne'))
    simpa only [Real.rpow_one] using
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdir_deriv : HasDerivAt (fun r : ℝ => S.dirichlet (fun x => f x ^ (r - 1)) f)
      (S.dirichlet f (fun x => Real.log (f x))) 1 := by
    rw [S.dirichlet_comm f]
    simp_rw [S.dirichlet_def, FinDist.expect]
    exact HasDerivAt.fun_sum fun x _ =>
      ((by
        rw [show (fun r : ℝ => f x ^ (r - 1)) = fun r => Real.exp (Real.log (f x) * (r - 1)) from
          funext fun r => Real.rpow_def_of_pos (hf x) (r - 1)]
        simpa using (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul (Real.log (f x))).exp :
        HasDerivAt (fun r : ℝ => f x ^ (r - 1)) (Real.log (f x)) 1).mul_const (S.gen f x)).const_mul
        (S.dist.pmf x)
  have hslope : Tendsto (fun r : ℝ => S.dirichlet (fun x => f x ^ (r - 1)) f / (r - 1))
      (𝓝[<] 1) (𝓝 (S.dirichlet f (fun x => Real.log (f x)))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdir_deriv).mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Set.Iio 1) fun _ hx => ne_of_lt hx)).congr'
      (Eventually.of_forall fun _ => by simp [slope_def_field])
  have hpoly : Tendsto (fun r : ℝ => C * r ^ 2 / 4) (𝓝[<] 1) (𝓝 (C / 4)) := by
    simpa using ((show Continuous (fun r : ℝ => C * r ^ 2 / 4) by fun_prop).continuousAt
      (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hLHS (hpoly.mul hslope) (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hr_lsi r hr.1 hr.2)

/-- **Two-function reverse hypercontractivity** [MosselOleszkiewiczSen2013, Corollary 6.4, p. 15]:
if `S.SatisfiesPLogSob 1 C`, then for all `0 < p, q < 1`, nonnegative `f, g`, and
`t ≥ -(C / 4) log ((1 - p)(1 - q))`, `‖f‖_p ‖g‖_q ≤ E[f · T_t g]`. -/
theorem two_function_reverseHC_of_satisfiesPLogSob_one {p q C t : ℝ}
    (hLSI : S.SatisfiesPLogSob 1 C) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (ht : -(C / 4) * Real.log ((1 - p) * (1 - q)) ≤ t) {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    finLpMean S.dist p f * finLpMean S.dist q g ≤
      S.dist.expect fun x => f x * S.semigroup t g x := by
  rcases le_or_gt C 0 with hC | hC
  · have : Subsingleton α := hLSI.subsingleton_of_nonpos hC
    obtain ⟨x₀⟩ := S.dist.nonempty
    rw [show f = fun _ => f x₀ from funext fun x => congrArg f (Subsingleton.elim x x₀),
      show g = fun _ => g x₀ from funext fun x => congrArg g (Subsingleton.elim x x₀),
      S.semigroup_const, S.dist.expect_const, finLpMean_of_nonneg S.dist hp0.ne' (fun _ => hf x₀),
      finLpMean_of_nonneg S.dist hq0.ne' (fun _ => hg x₀), S.dist.expect_const, S.dist.expect_const,
      Real.rpow_rpow_inv (hf x₀) hp0.ne', Real.rpow_rpow_inv (hg x₀) hq0.ne']
  have ht_nn : 0 ≤ t := by
    have hprod : (1 - p) * (1 - q) < 1 := by nlinarith
    have hlog : Real.log ((1 - p) * (1 - q)) ≤ 0 :=
      Real.log_nonpos (mul_pos (by linarith) (by linarith)).le hprod.le
    nlinarith
  have ht_eq : (C / 4) * Real.log ((1 - Real.conjExponent p) / (1 - q)) =
      -(C / 4) * Real.log ((1 - p) * (1 - q)) := by
    rw [one_sub_conjExponent hp1.ne, div_eq_mul_inv (1 - p)⁻¹, ← mul_inv, Real.log_inv]
    ring
  have hpos {u v : α → ℝ} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x) :
      finLpMean S.dist p u * finLpMean S.dist q v ≤
        S.dist.expect fun x => u x * S.semigroup t v x := by
    have hrhc := S.reverseHC_of_satisfiesPLogSob (p := q) (q := Real.conjExponent p) le_rfl hLSI
      ((conjExponent_neg_of_pos_of_lt_one hp0 hp1).trans hq0).le hq1 (ht_eq.symm ▸ ht) hv
    have hhold := finLpMean_mul_finLpMean_le_expect_mul S.dist hp1 hu
      (fun x => S.semigroup_pos ht_nn hv x)
    exact (mul_le_mul_of_nonneg_left hrhc (finLpMean_nonneg S.dist p u)).trans hhold
  have hseq (n : ℕ) :
      finLpMean S.dist p (fun x => f x + (n + 1 : ℝ)⁻¹) *
        finLpMean S.dist q (fun x => g x + (n + 1 : ℝ)⁻¹) ≤
      S.dist.expect fun x =>
        (f x + (n + 1 : ℝ)⁻¹) * S.semigroup t (fun y => g y + (n + 1 : ℝ)⁻¹) x :=
    hpos (fun x => by linarith [hf x, inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)])
      (fun x => by linarith [hg x, inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)])
  have hε0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n => inv_pos.mpr (by positivity))
  have hLHS := ((tendsto_finLpMean_add_const S.dist hp0 f).comp hε0).mul
    ((tendsto_finLpMean_add_const S.dist hq0 g).comp hε0)
  have hRHS : Tendsto (fun n : ℕ => S.dist.expect fun x =>
      (f x + ((n : ℝ) + 1)⁻¹) * S.semigroup t (fun y => g y + ((n : ℝ) + 1)⁻¹) x) atTop
      (𝓝 (S.dist.expect fun x => f x * S.semigroup t g x)) := by
    have hsimp (ε : ℝ) : (S.dist.expect fun x => (f x + ε) * S.semigroup t (fun y => g y + ε) x) =
        (S.dist.expect fun x => f x * S.semigroup t g x) +
          ε * (S.dist.expect f + S.dist.expect g + ε) := by
      rw [S.semigroup_add_fun, S.semigroup_const,
        show (fun x => (f x + ε) * (S.semigroup t g x + ε)) =
          fun x => f x * S.semigroup t g x + ε * f x + ε * S.semigroup t g x + ε * ε from
          funext fun _ => by ring,
        S.dist.expect_add, S.dist.expect_add, S.dist.expect_add, S.dist.expect_const_mul,
        S.dist.expect_const_mul, S.expect_semigroup, S.dist.expect_const]
      ring
    simp_rw [hsimp]
    have hcont : Continuous (fun ε : ℝ => (S.dist.expect fun x => f x * S.semigroup t g x) +
        ε * (S.dist.expect f + S.dist.expect g + ε)) := by fun_prop
    simpa only [Function.comp_def, zero_mul, add_zero] using
      ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).comp hε0
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hseq)

/-! ### Section 9: Mixing of large sets in Markov chains (MOS13 Theorem 1.14, pp. 5, 20) -/

/-- Under strictly positive weights, a probability-`1` event has indicator identically `1`. -/
private theorem indicator_one_eq_one_of_prob_eq_one {E : Set α}
    (hE : S.dist.prob (· ∈ E) = 1) (x : α) : E.indicator (1 : α → ℝ) x = 1 := by
  classical
  by_contra hne
  have hnot : x ∉ E := fun hx => hne (by simp [hx])
  have hlt : S.dist.prob (· ∈ E) < 1 := by
    rw [← S.dist.sum_eq_one, FinDist.prob]
    exact Finset.sum_lt_sum (fun y _ => by split_ifs <;> linarith [S.dist.nonneg y])
      ⟨x, Finset.mem_univ x, by simp [hnot, S.pmf_pos x]⟩
  linarith

/-- Expectation of `E.indicator 1` equals `S.dist.prob (· ∈ E)`. -/
private theorem expect_indicator_one_eq_prob (E : Set α) :
    S.dist.expect (E.indicator (1 : α → ℝ)) = S.dist.prob (· ∈ E) := by
  classical
  rw [S.dist.prob_eq_expect_ite]
  exact S.dist.expect_congr fun x => by by_cases hx : x ∈ E <;> simp [hx]

/-- **Mixing of large sets in reversible Markov chains**
[MosselOleszkiewiczSen2013, Theorem 1.14, pp. 5, 20]: if `S` satisfies `1`-logSob with constant
`C > 0`, `t > 0`, and sets `A, B ⊆ α` have probabilities at least `exp (-a² / 2)` and
`exp (-b² / 2)` with `a, b ≥ 0`, then
`exp (-(a² + 2 e^{-2t/C} a b + b²) / (2 (1 - e^{-4t/C}))) ≤ E[1_A · T_t 1_B]`.
Note: the strict hypothesis `0 < t` excludes the singular endpoint `t = 0`, where `1 - exp 0 = 0`
would make Lean's totalized division produce the unintended lower bound `1`. -/
theorem mixing_large_sets {C t a b : ℝ} (hC : 0 < C) (hLSI : S.SatisfiesPLogSob 1 C)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Set α}
    (hA : Real.exp (-(a ^ 2 / 2)) ≤ S.dist.prob (· ∈ A))
    (hB : Real.exp (-(b ^ 2 / 2)) ≤ S.dist.prob (· ∈ B)) :
    Real.exp (-((a ^ 2 + 2 * Real.exp (-(2 * t / C)) * a * b + b ^ 2) /
      (2 * (1 - Real.exp (-(4 * t / C)))))) ≤
      S.dist.expect fun x => A.indicator 1 x * S.semigroup t (B.indicator 1) x := by
  set ρ := Real.exp (-(2 * t / C))
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hρ2 : ρ ^ 2 = Real.exp (-(4 * t / C)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [← hρ2]
  have hd : 0 < 1 - ρ ^ 2 := by nlinarith
  have hle (c : ℝ) : Real.exp (-(c ^ 2 / (2 * (1 - ρ ^ 2)))) ≤ Real.exp (-(c ^ 2 / 2)) := by
    gcongr
    nlinarith
  rcases ha.eq_or_lt with rfl | ha0
  · have hA1 := S.indicator_one_eq_one_of_prob_eq_one
      (le_antisymm (S.dist.prob_le_one _) (by simpa using hA))
    simp only [hA1, one_mul, S.expect_semigroup, S.expect_indicator_one_eq_prob]
    exact le_trans (by simpa using hle b) hB
  rcases hb.eq_or_lt with rfl | hb0
  · have hB1 := S.indicator_one_eq_one_of_prob_eq_one
      (le_antisymm (S.dist.prob_le_one _) (by simpa using hB))
    simp only [show B.indicator (1 : α → ℝ) = fun _ => 1 from funext hB1, S.semigroup_const,
      mul_one, S.expect_indicator_one_eq_prob]
    exact le_trans (by simpa using hle a) hA
  set p := a * (1 - ρ ^ 2) / (a + ρ * b)
  set q := b * (1 - ρ ^ 2) / (ρ * a + b)
  have hab : 0 < a + ρ * b := by positivity
  have hba : 0 < ρ * a + b := by positivity
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have hpq : (1 - p) * (1 - q) = ρ ^ 2 := by
    dsimp only [p, q]
    field_simp [hab.ne', hba.ne']
    ring
  have ht_cond : -(C / 4) * Real.log ((1 - p) * (1 - q)) ≤ t := by
    rw [hpq, hρ2, Real.log_exp]
    linarith [show -(C / 4) * -(4 * t / C) = t by field_simp [hC.ne']]
  have h := S.two_function_reverseHC_of_satisfiesPLogSob_one hLSI hp0
    ((div_lt_one hab).mpr (by nlinarith)) hq0 ((div_lt_one hba).mpr (by nlinarith)) ht_cond
    (f := A.indicator 1) (g := B.indicator 1)
    (Set.indicator_nonneg fun _ _ => zero_le_one) (Set.indicator_nonneg fun _ _ => zero_le_one)
  rw [finLpMean_indicator_one S.dist hp0 A, finLpMean_indicator_one S.dist hq0 B] at h
  have hcomb := (mul_le_mul (Real.rpow_le_rpow (Real.exp_pos _).le hA (inv_nonneg.mpr hp0.le))
    (Real.rpow_le_rpow (Real.exp_pos _).le hB (inv_nonneg.mpr hq0.le))
    (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_nonneg (S.dist.prob_nonneg _) _)).trans h
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hcomb
  convert hcomb using 2
  dsimp only [p, q]
  field_simp [ha0.ne', hb0.ne', hd.ne', hab.ne', hba.ne']
  ring

end TensorAndRHC

/-! ### Non-vacuity and boundary examples -/

section Examples

private noncomputable def twoPointDist : FinDist ℝ Bool where
  pmf b := if b then 1 / 4 else 3 / 4
  nonneg b := by cases b <;> norm_num
  sum_eq_one := by norm_num [Fintype.sum_bool]

/-- Asymmetric two-point simple semigroup `L = Id - E` on `Bool` with weights `(1/4, 3/4)`. -/
private noncomputable def twoPointSimple : FiniteMarkovSemigroup Bool where
  dist := twoPointDist
  pmf_pos b := by cases b <;> norm_num [twoPointDist]
  gen := {
    toFun := fun f x => f x - twoPointDist.expect f
    map_add' := fun f g => funext fun x => by
      change f x + g x - twoPointDist.expect (fun y => f y + g y) =
        (f x - twoPointDist.expect f) + (g x - twoPointDist.expect g)
      rw [twoPointDist.expect_add]
      ring
    map_smul' := fun c f => funext fun x => by
      change c * f x - twoPointDist.expect (fun y => c * f y) = c * (f x - twoPointDist.expect f)
      rw [twoPointDist.expect_const_mul]
      ring }
  gen_one := funext fun _ => by simp [twoPointDist.expect_const]
  gen_selfAdjoint := fun f g => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_sub, twoPointDist.expect_sub,
      twoPointDist.expect_mul_const]
    rw [twoPointDist.expect_congr fun _ => mul_comm _ _]
    ring
  gen_pos_max := fun f x hx => by
    change 0 ≤ f x - twoPointDist.expect f
    linarith [twoPointDist.expect_mono hx, twoPointDist.expect_const (f x)]

/-- Non-vacuity witness: `twoPointSimple` satisfies `1`-logSob with constant `4` (and hence
`0`-logSob with constant `4` by Theorem 1.7 and reverse hypercontractivity by Theorem 1.10). -/
private theorem twoPointSimple_satisfiesPLogSob_one : twoPointSimple.SatisfiesPLogSob 1 4 := by
  rw [FiniteMarkovSemigroup.satisfiesPLogSob_one_iff]
  intro f hf
  have hlog : twoPointDist.expect (fun x => Real.log (f x)) ≤ Real.log (twoPointDist.expect f) := by
    simpa only [FinDist.expect, smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ) (w := twoPointDist.pmf) (p := f)
      (fun x _ => twoPointDist.nonneg x) twoPointDist.sum_eq_one (fun x _ => hf x)
  rw [FiniteMarkovSemigroup.entropy_def, FiniteMarkovSemigroup.dirichlet_def]
  simp only [twoPointSimple, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, twoPointDist.expect_sub,
    twoPointDist.expect_mul_const]
  have hmul := mul_le_mul_of_nonneg_left hlog (twoPointDist.expect_nonneg fun x => (hf x).le)
  norm_num
  linarith

private example : twoPointSimple.SatisfiesPLogSob 0 4 :=
  twoPointSimple_satisfiesPLogSob_one.mono le_rfl zero_le_one (by norm_num)

private example {t : ℝ} (ht : Real.log 2 ≤ t) :
    finLpMean twoPointDist (1 / 2) (fun b => if b then 1 else 4) ≤
      finLpMean twoPointDist 0 (twoPointSimple.semigroup t (fun b => if b then 1 else 4)) :=
  twoPointSimple.reverseHC_of_satisfiesPLogSob (p := 1 / 2) (q := 0) le_rfl
    twoPointSimple_satisfiesPLogSob_one (by norm_num) (by norm_num)
    (by
      rw [show (1 - (0 : ℝ)) / (1 - 1 / 2) = 2 by norm_num]
      linarith)
    (fun b => by cases b <;> norm_num)

end Examples

end FiniteMarkovSemigroup

end Cslib.Probability.ReverseHypercontractivity
