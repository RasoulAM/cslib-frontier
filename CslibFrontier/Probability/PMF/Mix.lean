/-
Copyright (c) 2026 Matthew Doty, Vinicius de Padua, Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Vinicius de Padua, Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Coin

/-!
# Binary convex mixtures of `PMF`s

Defines the binary convex mixture `Cslib.Probability.PMF.mix γ p q` of two discrete probability
distributions `p, q : PMF α` with weight `γ ∈ [0, 1]` via `Cslib.Probability.PMF.coin γ`, together
with its pointwise mass formulas, boundary evaluations, symmetry, kernel distribution, and
outer-measure identity.

## Main definitions

* `Cslib.Probability.PMF.mix`: binary mixture `γ · p + (1 - γ) · q` of two `PMF`s.

## Main results

* `Cslib.Probability.PMF.mix_apply`, `Cslib.Probability.PMF.mix_apply_toReal`: pointwise `ℝ≥0∞`
  and real-valued mass formulas.
* `Cslib.Probability.PMF.mix_zero`, `Cslib.Probability.PMF.mix_one`,
  `Cslib.Probability.PMF.mix_self`, `Cslib.Probability.PMF.mix_symm`: endpoint, idempotence, and
  complement-symmetry identities.
* `Cslib.Probability.PMF.mix_bind`, `Cslib.Probability.PMF.bind_mix`,
  `Cslib.Probability.PMF.mix_map`: kernel and pushforward linearity.
* `Cslib.Probability.PMF.support_subset_mix_left`,
  `Cslib.Probability.PMF.support_subset_mix_right`: component support inclusion for positive
  mixture weights.
* `Cslib.Probability.PMF.toOuterMeasure_mix`: event-probability linearity.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal unitInterval

variable {α β : Type*}

/-- Binary convex mixture of discrete distributions: sample `p` with probability `γ` and `q` with
probability `1 - γ`. -/
@[expose] noncomputable def mix (γ : I) (p q : PMF α) : PMF α :=
  (coin γ).bind fun b => if b then p else q

theorem mix_eq_coin_bind (γ : I) (p q : PMF α) :
    mix γ p q = (coin γ).bind fun b => if b then p else q :=
  rfl

/-- Pointwise extended-nonnegative mass of a binary mixture:
`mix γ p q a = ENNReal.ofReal γ * p a + ENNReal.ofReal (1 - γ) * q a`. -/
theorem mix_apply (γ : I) (p q : PMF α) (a : α) :
    mix γ p q a = ENNReal.ofReal γ * p a + ENNReal.ofReal (1 - γ) * q a := by
  rw [mix, PMF.bind_apply, tsum_bool]
  simp only [coin_apply, Bool.false_eq_true, ↓reduceIte, add_comm]

/-- Pointwise real-valued mass of a binary mixture:
`(mix γ p q a).toReal = γ * (p a).toReal + (1 - γ) * (q a).toReal`. -/
theorem mix_apply_toReal (γ : I) (p q : PMF α) (a : α) :
    (mix γ p q a).toReal = (γ : ℝ) * (p a).toReal + (1 - γ) * (q a).toReal := by
  rw [mix, bind_apply_toReal, Fintype.sum_bool]
  simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]

/-- Mixing with weight `0` returns the second distribution. -/
@[simp] theorem mix_zero (p q : PMF α) : mix 0 p q = q := by
  ext a
  simp [mix_apply]

/-- Mixing with weight `1` returns the first distribution. -/
@[simp] theorem mix_one (p q : PMF α) : mix 1 p q = p := by
  ext a
  simp [mix_apply]

/-- Mixing a distribution with itself leaves it unchanged. -/
@[simp] theorem mix_self (γ : I) (p : PMF α) : mix γ p p = p := by
  ext a
  rw [mix_apply, ← add_mul, ← ENNReal.ofReal_add γ.property.1 (sub_nonneg.mpr γ.property.2),
    add_sub_cancel, ENNReal.ofReal_one, one_mul]

/-- Swapping the components of a mixture complements the mixing weight. -/
theorem mix_symm (γ : I) (p q : PMF α) : mix γ p q = mix (unitInterval.symm γ) q p := by
  ext a
  simp only [mix_apply, unitInterval.coe_symm_eq, sub_sub_cancel, add_comm]

/-- Binding a Markov kernel distributes over a binary mixture. -/
theorem mix_bind (γ : I) (p q : PMF α) (K : α → PMF β) :
    (mix γ p q).bind K = mix γ (p.bind K) (q.bind K) := by
  rw [mix, mix, PMF.bind_bind]
  congr 1 with b
  cases b <;> rfl

/-- Binding a binary-mixture kernel distributes over the mixture weight. -/
theorem bind_mix {ι : Type*} (μ : PMF ι) (γ : I) (p q : ι → PMF α) :
    μ.bind (fun i => mix γ (p i) (q i)) = mix γ (μ.bind p) (μ.bind q) := by
  ext a
  simp only [PMF.bind_apply, mix_apply, mul_add, tsum_add, ← ENNReal.tsum_mul_left,
    mul_left_comm]

/-- Deterministic pushforward distributes over a binary mixture. -/
theorem mix_map (γ : I) (p q : PMF α) (f : α → β) :
    (mix γ p q).map f = mix γ (p.map f) (q.map f) := by
  simpa only [PMF.map] using mix_bind γ p q (PMF.pure ∘ f)

/-- A binary mixture with weight `0 < γ` contains the support of its first component. -/
theorem support_subset_mix_left {γ : I} (hγ : (0 : ℝ) < γ) (p q : PMF α) :
    p.support ⊆ (mix γ p q).support := fun a ha => by
  rw [PMF.mem_support_iff, mix_apply]
  have h1 : ENNReal.ofReal γ * p a ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hγ).ne' ((PMF.mem_support_iff p a).mp ha)
  exact fun h => h1 (add_eq_zero.mp h).1

/-- A binary mixture with weight `γ < 1` contains the support of its second component. -/
theorem support_subset_mix_right {γ : I} (hγ : (γ : ℝ) < 1) (p q : PMF α) :
    q.support ⊆ (mix γ p q).support := by
  rw [mix_symm]
  exact support_subset_mix_left (sub_pos.mpr hγ) q p

/-- Event probabilities under a binary mixture are the weighted average of component event
probabilities. -/
theorem toOuterMeasure_mix (γ : I) (p q : PMF α) (S : Set α) :
    (mix γ p q).toOuterMeasure S =
      ENNReal.ofReal γ * p.toOuterMeasure S + ENNReal.ofReal (1 - γ) * q.toOuterMeasure S := by
  rw [mix, PMF.toOuterMeasure_bind_apply, tsum_bool]
  simp only [coin_apply, Bool.false_eq_true, ↓reduceIte, add_comm]

end Cslib.Probability.PMF
