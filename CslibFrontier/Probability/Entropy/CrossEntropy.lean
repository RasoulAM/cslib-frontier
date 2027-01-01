/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy

/-!
# Cross-entropy for arbitrary discrete laws

Logarithmic loss is infinite when a model gives zero mass to an observed outcome.
A pointwise logarithm bound proves optimality of the true law without subtracting two
possibly infinite entropies.

## Main results

* `Cslib.Probability.PMF.extendedEntropy_le_crossEntropy` gives the lower bound.
* `Cslib.Probability.PMF.crossEntropy_eq_iff` characterizes all minimizers.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 24, Corollary 2.4.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α : Type*}

/-- Expected logarithmic loss in bits of the model `q` on data from `p`. A null outcome under
both laws contributes zero by the extended nonnegative convention `0 * ⊤ = 0`. -/
@[expose] noncomputable def crossEntropy (p q : PMF α) : ℝ≥0∞ :=
  ∑' a, p a * (if q a = 0 then ⊤ else ENNReal.ofReal (surprisal q a))

/-- The true law achieves its own entropy as expected logarithmic loss. -/
@[simp] theorem crossEntropy_self (p : PMF α) : crossEntropy p p = extendedEntropy p := by
  rw [crossEntropy, extendedEntropy_eq_tsum]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0 <;> simp [ha]

/-- If the model covers the support, the finite loss sum uses the ordinary information
content even at outcomes of probability zero. -/
theorem crossEntropy_eq_ofReal [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    crossEntropy p q = ENNReal.ofReal (∑ a, (p a).toReal * surprisal q a) := by
  rw [crossEntropy, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun a _ =>
    mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg q a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top a)]
  by_cases ha : p a = 0
  · simp [ha]
  rw [ite_eq_right (show q a ≠ 0 from h ha)]

private lemma strict_log_loss (p q : PMF α) (a : α) (hne : p a ≠ q a) :
    p a * ENNReal.ofReal (surprisal p a) + p a / ENNReal.ofReal (Real.log 2) <
      p a * (if q a = 0 then ⊤ else ENNReal.ofReal (surprisal q a)) +
        q a / ENNReal.ofReal (Real.log 2) := by
  have hl := Real.log_pos one_lt_two
  have hn := (ENNReal.ofReal_pos.mpr hl).ne'
  have hf (r : PMF α) : r a / ENNReal.ofReal (Real.log 2) ≠ ⊤ :=
    ENNReal.div_ne_top (r.apply_ne_top a) hn
  by_cases hq : q a = 0
  · rw [ite_eq_left hq, ENNReal.mul_top (hne.trans_eq hq), top_add]
    exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top, hf p⟩)
  rw [ite_eq_right hq]
  by_cases hp : p a = 0
  · simpa only [hp, zero_mul, ENNReal.zero_div, zero_add] using
      ENNReal.div_pos hq (ENNReal.ofReal_ne_top (r := Real.log 2))
  have hx := ENNReal.toReal_pos hp (p.apply_ne_top a)
  have hy := ENNReal.toReal_pos hq (q.apply_ne_top a)
  have hxy : (q a).toReal ≠ (p a).toReal :=
    fun h => hne ((ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp h.symm)
  have h := mul_lt_mul_of_pos_right
    (Real.log_lt_sub_one_of_pos (div_pos hy hx) (fun h => hxy ((div_eq_one_iff_eq hx.ne').mp h))) hx
  rw [Real.log_div hy.ne' hx.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at h
  rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top, hf p⟩)
      (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top, hf q⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top) (hf p),
    ENNReal.toReal_add (ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top) (hf q)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hl.le,
    ENNReal.toReal_ofReal (surprisal_nonneg _ _)]
  simp only [surprisal, Real.logb]
  field_simp
  linarith

private lemma log_loss_sum (p q : PMF α) :
    extendedEntropy p ≤ crossEntropy p q ∧
    (extendedEntropy p ≠ ⊤ → crossEntropy p q = extendedEntropy p → p = q) := by
  let c := ENNReal.ofReal (Real.log 2)
  have hc : 1 / c ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
  let f (a : α) := p a * ENNReal.ofReal (surprisal p a) + p a / c
  let g (a : α) := p a * (if q a = 0 then ⊤ else ENNReal.ofReal (surprisal q a)) + q a / c
  have hfg (a) : f a ≤ g a := by
    by_cases h : p a = q a
    · unfold f g surprisal
      rw [h]
      split
      · rename_i hz
        simp [hz]
      · exact le_rfl
    exact (strict_log_loss p q a h).le
  have hf : ∑' a, f a = extendedEntropy p + 1 / c := by
    simp only [f, extendedEntropy_eq_tsum, tsum_add, div_eq_mul_inv, ENNReal.tsum_mul_right,
      PMF.tsum_coe]
  have hg : ∑' a, g a = crossEntropy p q + 1 / c := by
    simp only [g, crossEntropy, tsum_add, div_eq_mul_inv, ENNReal.tsum_mul_right, PMF.tsum_coe]
  constructor
  · apply ENNReal.le_of_add_le_add_right hc
    rw [← hf, ← hg]
    exact tsum_le_tsum hfg
  · intro hp he
    ext a
    by_contra h
    have hl := ENNReal.tsum_lt_tsum (i := a) (hf ▸ ENNReal.add_ne_top.mpr ⟨hp, hc⟩)
      hfg (strict_log_loss p q a h)
    rw [hf, hg, he] at hl
    exact lt_irrefl _ hl

/-- No discrete model achieves lower expected log loss than the true law. -/
theorem extendedEntropy_le_crossEntropy (p q : PMF α) :
    extendedEntropy p ≤ crossEntropy p q :=
  (log_loss_sum p q).1

/-- For finite entropy the true law uniquely minimizes expected log loss
([PolyanskiyWu2025], Corollary 2.4). For infinite entropy every law attains infinite loss. -/
theorem crossEntropy_eq_iff (p q : PMF α) :
    crossEntropy p q = extendedEntropy p ↔ extendedEntropy p = ⊤ ∨ p = q := by
  refine ⟨fun he => or_iff_not_imp_left.mpr fun hp => (log_loss_sum p q).2 hp he, ?_⟩
  rintro (ht | rfl)
  · exact le_antisymm (ht ▸ le_top) (extendedEntropy_le_crossEntropy p q)
  exact crossEntropy_self p

end Cslib.Probability.PMF
