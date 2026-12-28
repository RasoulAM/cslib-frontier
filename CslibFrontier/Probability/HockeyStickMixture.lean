/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.HockeyStick
public import CslibFrontier.Probability.PMF.Mix
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Mixture contraction and joint convexity for hockey-stick divergence

This module establishes the discrete-distribution hockey-stick divergence inequalities underlying
privacy amplification by subsampling, using binary convex mixtures `Cslib.Probability.PMF.mix`
from `CslibFrontier.Probability.PMF.Mix`:

* **Joint convexity** (`hockeyStick_bind_mixture_le`, `hockeyStick_bind_mixture_le_of_le`): for any
  factor `c : ℝ≥0∞` (including `c = ⊤`), mixing law `μ : PMF ι`, and kernels `p, q : ι → PMF α`,
  `hockeyStick c (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * hockeyStick c (p i) (q i)`.
* **Advanced joint convexity / mixture contraction** (`hockeyStick_mix_le_add`,
  `hockeyStick_mix_le`): for `1 ≤ α`, `γ ∈ [0, 1]`, and `α' = 1 + γ * (α - 1)`,
  `hockeyStick α' (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤`
  `γ * max (hockeyStick α μ₁ μ₁') (hockeyStick α μ₁ μ₀)`
  (and for finite `α`, the convex-combination refinement weighted by `(1 - γ) * (α - 1) / α` and
  `α' / α`).
* **One-sided add/remove contraction** (`hockeyStick_mix_right`, `hockeyStick_right_mix_le`):
  exact equality `hockeyStick α' (mix γ μ₁ μ₀) μ₀ = γ * hockeyStick α μ₁ μ₀` and the companion
  upper bound `hockeyStick α' μ₀ (mix γ μ₁ μ₀) ≤ γ * hockeyStick α μ₀ μ₁`.

## Main results

* `Cslib.Probability.PMF.hockeyStick_bind_mixture_le`,
  `Cslib.Probability.PMF.hockeyStick_bind_mixture_le_of_le`: joint convexity of hockey-stick
  divergence under arbitrary discrete mixtures.
* `Cslib.Probability.PMF.hockeyStick_mix_le_add`,
  `Cslib.Probability.PMF.hockeyStick_mix_le`: two-sided hockey-stick mixture contraction.
* `Cslib.Probability.PMF.hockeyStick_mix_right`,
  `Cslib.Probability.PMF.hockeyStick_right_mix_le`: one-sided hockey-stick mixture contraction.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal unitInterval

section JointConvexity

variable {ι α β : Type*}

/-- **Joint convexity of hockey-stick divergence**: for any scale factor `c : ℝ≥0∞` (including
`c = ⊤`), mixing law `μ : PMF ι`, and families `p, q : ι → PMF α`,
`hockeyStick c (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * hockeyStick c (p i) (q i)`. -/
theorem hockeyStick_bind_mixture_le (c : ℝ≥0∞) (μ : PMF ι) (p q : ι → PMF α) :
    hockeyStick c (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * hockeyStick c (p i) (q i) := by
  have hpt (a : α) :
      (μ.bind p) a - c * (μ.bind q) a ≤ ∑' i, μ i * (p i a - c * q i a) := by
    rw [tsub_le_iff_left, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    calc μ i * p i a
        ≤ μ i * (c * q i a + (p i a - c * q i a)) := by gcongr; exact le_add_tsub
      _ = c * (μ i * q i a) + μ i * (p i a - c * q i a) := by ring
  calc hockeyStick c (μ.bind p) (μ.bind q)
      ≤ ∑' a, ∑' i, μ i * (p i a - c * q i a) := tsum_le_tsum hpt
    _ = ∑' i, ∑' a, μ i * (p i a - c * q i a) := tsum_comm
    _ = ∑' i, μ i * hockeyStick c (p i) (q i) := by
        simp only [ENNReal.tsum_mul_left, hockeyStick]

/-- **Uniform mixture bound for hockey-stick divergence**: if `hockeyStick c (p i) (q i) ≤ δ` on
the support of `μ`, then `hockeyStick c (μ.bind p) (μ.bind q) ≤ δ`. -/
theorem hockeyStick_bind_mixture_le_of_le (c : ℝ≥0∞) (μ : PMF ι) (p q : ι → PMF α) {δ : ℝ≥0∞}
    (h : ∀ i ∈ μ.support, hockeyStick c (p i) (q i) ≤ δ) :
    hockeyStick c (μ.bind p) (μ.bind q) ≤ δ := by
  calc hockeyStick c (μ.bind p) (μ.bind q)
      ≤ ∑' i, μ i * hockeyStick c (p i) (q i) := hockeyStick_bind_mixture_le c μ p q
    _ ≤ ∑' i, μ i * δ := tsum_mul_mono_support μ h
    _ = δ := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

end JointConvexity

section MixtureContraction

variable {β : Type*}

private theorem ofReal_add_ofReal_one_sub (γ : I) :
    ENNReal.ofReal (γ : ℝ) + ENNReal.ofReal (1 - (γ : ℝ)) = 1 := by
  rw [← ENNReal.ofReal_add γ.property.1 (sub_nonneg.mpr γ.property.2), add_sub_cancel,
    ENNReal.ofReal_one]

/-- **Convex-combination hockey-stick mixture contraction**: for finite `1 ≤ α`, `γ ∈ [0, 1]`, and
`α' = 1 + γ * (α - 1)`,
`hockeyStick α' (mix γ μ₁ μ₀) (mix γ μ₁' μ₀)` is at most `γ` times the convex combination of
`hockeyStick α μ₁ μ₀` (with weight `(1 - γ) * (α - 1) / α`) and `hockeyStick α μ₁ μ₁'` (with
weight `α' / α`). -/
theorem hockeyStick_mix_le_add {α : ℝ≥0∞} (hα : 1 ≤ α) (hα_top : α ≠ ⊤) (γ : I)
    (μ₀ μ₁ μ₁' : PMF β) :
    hockeyStick (1 + ENNReal.ofReal γ * (α - 1)) (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤
      ENNReal.ofReal γ *
        (ENNReal.ofReal (1 - γ) * (α - 1) * α⁻¹ * hockeyStick α μ₁ μ₀ +
          (1 + ENNReal.ofReal γ * (α - 1)) * α⁻¹ * hockeyStick α μ₁ μ₁') := by
  set g : ℝ≥0∞ := ENNReal.ofReal (γ : ℝ)
  set gc : ℝ≥0∞ := ENNReal.ofReal (1 - (γ : ℝ))
  set α' : ℝ≥0∞ := 1 + g * (α - 1)
  have hg_sum : g + gc = 1 := ofReal_add_ofReal_one_sub γ
  have hα0 : α ≠ 0 := (zero_lt_one.trans_le hα).ne'
  have hα_split : 1 + (α - 1) = α := add_tsub_cancel_of_le hα
  have hcoeff : g * gc * (α - 1) + g * α' = g * α := by
    calc g * gc * (α - 1) + g * α'
        = g * (1 + (g + gc) * (α - 1)) := by dsimp only [α']; ring
      _ = g * α := by rw [hg_sum, one_mul, hα_split]
  have hpt (a : β) :
      mix γ μ₁ μ₀ a - α' * mix γ μ₁' μ₀ a ≤
        g * (gc * (α - 1) * α⁻¹ * (μ₁ a - α * μ₀ a) +
          α' * α⁻¹ * (μ₁ a - α * μ₁' a)) := by
    rw [tsub_le_iff_left]
    have hmul :
        α * mix γ μ₁ μ₀ a ≤
          α * (α' * mix γ μ₁' μ₀ a +
            g * (gc * (α - 1) * α⁻¹ * (μ₁ a - α * μ₀ a) +
              α' * α⁻¹ * (μ₁ a - α * μ₁' a))) := by
      have hscaled :
          α * (g * (gc * (α - 1) * α⁻¹ * (μ₁ a - α * μ₀ a) +
              α' * α⁻¹ * (μ₁ a - α * μ₁' a))) =
            g * gc * (α - 1) * (μ₁ a - α * μ₀ a) + g * α' * (μ₁ a - α * μ₁' a) := by
        have hcancel : ∀ x : ℝ≥0∞, α * (x * α⁻¹) = x := fun x => by
          rw [mul_left_comm, ENNReal.mul_inv_cancel hα0 hα_top, mul_one]
        calc α * (g * (gc * (α - 1) * α⁻¹ * (μ₁ a - α * μ₀ a) +
                α' * α⁻¹ * (μ₁ a - α * μ₁' a)))
            = g * (α * (gc * (α - 1) * α⁻¹) * (μ₁ a - α * μ₀ a) +
                α * (α' * α⁻¹) * (μ₁ a - α * μ₁' a)) := by ring
          _ = g * (gc * (α - 1) * (μ₁ a - α * μ₀ a) + α' * (μ₁ a - α * μ₁' a)) := by
              rw [hcancel (gc * (α - 1)), hcancel α']
          _ = g * gc * (α - 1) * (μ₁ a - α * μ₀ a) + g * α' * (μ₁ a - α * μ₁' a) := by ring
      calc α * mix γ μ₁ μ₀ a
          = α * (gc * μ₀ a) + (g * gc * (α - 1) + g * α') * μ₁ a := by
              rw [mix_apply, hcoeff]; ring
        _ = α * (gc * μ₀ a) + g * gc * (α - 1) * μ₁ a + g * α' * μ₁ a := by ring
        _ ≤ α * (gc * μ₀ a) +
              g * gc * (α - 1) * (α * μ₀ a + (μ₁ a - α * μ₀ a)) +
              g * α' * (α * μ₁' a + (μ₁ a - α * μ₁' a)) := by
              gcongr <;> exact le_add_tsub
        _ = α * (α' * (g * μ₁' a + gc * μ₀ a)) +
              (g * gc * (α - 1) * (μ₁ a - α * μ₀ a) + g * α' * (μ₁ a - α * μ₁' a)) := by
              dsimp only [α']; ring
        _ = α * (α' * mix γ μ₁' μ₀ a +
              g * (gc * (α - 1) * α⁻¹ * (μ₁ a - α * μ₀ a) +
                α' * α⁻¹ * (μ₁ a - α * μ₁' a))) := by
              rw [mul_add, ← hscaled, mix_apply]; dsimp only [g, gc]; ring
    exact (ENNReal.mul_le_mul_iff_right hα0 hα_top).mp hmul
  calc hockeyStick α' (mix γ μ₁ μ₀) (mix γ μ₁' μ₀)
      ≤ ∑' a, g * (gc * (α - 1) * α⁻¹ * (μ₁ a - α * μ₀ a) +
          α' * α⁻¹ * (μ₁ a - α * μ₁' a)) := tsum_le_tsum hpt
    _ = g * (gc * (α - 1) * α⁻¹ * hockeyStick α μ₁ μ₀ +
          α' * α⁻¹ * hockeyStick α μ₁ μ₁') := by
        rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          hockeyStick, hockeyStick]

/-- **Two-sided hockey-stick mixture contraction (advanced joint convexity)**: for all `1 ≤ α`
(including `α = ⊤`), `γ ∈ [0, 1]`, and `α' = 1 + γ * (α - 1)`,
`hockeyStick α' (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤`
`γ * max (hockeyStick α μ₁ μ₁') (hockeyStick α μ₁ μ₀)`. -/
theorem hockeyStick_mix_le {α : ℝ≥0∞} (hα : 1 ≤ α) (γ : I) (μ₀ μ₁ μ₁' : PMF β) :
    hockeyStick (1 + ENNReal.ofReal γ * (α - 1)) (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤
      ENNReal.ofReal γ * max (hockeyStick α μ₁ μ₁') (hockeyStick α μ₁ μ₀) := by
  rcases eq_or_ne α ⊤ with rfl | hα_top
  · rcases eq_or_ne (γ : ℝ) 0 with hγ0 | hγ0
    · have hγ : γ = 0 := Subtype.ext hγ0
      subst hγ
      simp [hockeyStick_self le_rfl]
    · have hg0 : ENNReal.ofReal (γ : ℝ) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne γ.property.1 (Ne.symm hγ0))).ne'
      have htop : 1 + ENNReal.ofReal (γ : ℝ) * (⊤ - 1 : ℝ≥0∞) = ⊤ := by
        rw [ENNReal.top_sub ENNReal.one_ne_top, ENNReal.mul_top hg0, add_top]
      rw [htop]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
      rw [hockeyStick, hockeyStick, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a => ?_
      rcases eq_or_ne (μ₁' a) 0 with h1' | h1'
      · rcases eq_or_ne (μ₀ a) 0 with h0 | h0
        · simp [mix_apply, h1', h0]
        · rcases eq_or_ne (γ : ℝ) 1 with hγ1 | hγ1
          · have hγ : γ = 1 := Subtype.ext hγ1
            subst hγ
            simp [h1']
          · have hpos : mix γ μ₁' μ₀ a ≠ 0 := by
              rw [mix_apply, h1', mul_zero, zero_add]
              exact mul_ne_zero
                (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_of_le_of_ne γ.property.2 hγ1))).ne' h0
            rw [ENNReal.top_mul hpos, tsub_eq_zero_of_le le_top]
            exact zero_le
      · have hpos : mix γ μ₁' μ₀ a ≠ 0 := by
          rw [mix_apply]
          exact ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos hg0 h1') le_self_add)
        rw [ENNReal.top_mul hpos, tsub_eq_zero_of_le le_top]
        exact zero_le
  · set g : ℝ≥0∞ := ENNReal.ofReal (γ : ℝ)
    set gc : ℝ≥0∞ := ENNReal.ofReal (1 - (γ : ℝ))
    set α' : ℝ≥0∞ := 1 + g * (α - 1)
    have hα0 : α ≠ 0 := (zero_lt_one.trans_le hα).ne'
    have hweights : gc * (α - 1) * α⁻¹ + α' * α⁻¹ = 1 := by
      calc gc * (α - 1) * α⁻¹ + α' * α⁻¹
          = (1 + (g + gc) * (α - 1)) * α⁻¹ := by dsimp only [α']; ring
        _ = α * α⁻¹ := by rw [ofReal_add_ofReal_one_sub γ, one_mul, add_tsub_cancel_of_le hα]
        _ = 1 := ENNReal.mul_inv_cancel hα0 hα_top
    calc hockeyStick α' (mix γ μ₁ μ₀) (mix γ μ₁' μ₀)
        ≤ g * (gc * (α - 1) * α⁻¹ * hockeyStick α μ₁ μ₀ +
            α' * α⁻¹ * hockeyStick α μ₁ μ₁') := hockeyStick_mix_le_add hα hα_top γ μ₀ μ₁ μ₁'
      _ ≤ g * (gc * (α - 1) * α⁻¹ * max (hockeyStick α μ₁ μ₁') (hockeyStick α μ₁ μ₀) +
            α' * α⁻¹ * max (hockeyStick α μ₁ μ₁') (hockeyStick α μ₁ μ₀)) := by
            gcongr
            · exact le_max_right _ _
            · exact le_max_left _ _
      _ = g * max (hockeyStick α μ₁ μ₁') (hockeyStick α μ₁ μ₀) := by
            rw [← add_mul, hweights, one_mul]

/-- **One-sided hockey-stick mixture contraction (add direction, exact equality)**: for all `1 ≤ α`
(including `α = ⊤`) and `γ ∈ [0, 1]`,
`hockeyStick (1 + γ * (α - 1)) (mix γ μ₁ μ₀) μ₀ = γ * hockeyStick α μ₁ μ₀`. -/
theorem hockeyStick_mix_right {α : ℝ≥0∞} (hα : 1 ≤ α) (γ : I) (μ₀ μ₁ : PMF β) :
    hockeyStick (1 + ENNReal.ofReal γ * (α - 1)) (mix γ μ₁ μ₀) μ₀ =
      ENNReal.ofReal γ * hockeyStick α μ₁ μ₀ := by
  set g : ℝ≥0∞ := ENNReal.ofReal (γ : ℝ)
  set gc : ℝ≥0∞ := ENNReal.ofReal (1 - (γ : ℝ))
  have hg_sum : g + gc = 1 := ofReal_add_ofReal_one_sub γ
  rw [hockeyStick, hockeyStick, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rcases eq_or_ne (μ₀ a) 0 with h0 | h0
  · simp [mix_apply, h0, g]
  · rcases eq_or_ne α ⊤ with rfl | hα_top
    · rcases eq_or_ne (γ : ℝ) 0 with hγ0 | hγ0
      · have hγ : γ = 0 := Subtype.ext hγ0
        subst hγ
        simp [g]
      · have hg0 : g ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne γ.property.1 (Ne.symm hγ0))).ne'
        rw [ENNReal.top_sub ENNReal.one_ne_top, ENNReal.mul_top hg0, add_top,
          ENNReal.top_mul h0, tsub_eq_zero_of_le le_top, tsub_eq_zero_of_le le_top, mul_zero]
    · have hα' : 1 + g * (α - 1) = gc + g * α := by
        calc 1 + g * (α - 1)
            = gc + g + g * (α - 1) := by rw [add_comm gc g, hg_sum]
          _ = gc + g * (1 + (α - 1)) := by ring
          _ = gc + g * α := by rw [add_tsub_cancel_of_le hα]
      have hfin : gc * μ₀ a ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (μ₀.apply_ne_top a)
      rw [mix_apply, hα', add_mul, add_comm (g * μ₁ a) (gc * μ₀ a),
        tsub_add_eq_tsub_tsub, ENNReal.add_sub_cancel_left hfin, mul_assoc,
        ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top)]

/-- **One-sided hockey-stick mixture contraction (remove direction)**: for all `1 ≤ α` (including
`α = ⊤`) and `γ ∈ [0, 1]`,
`hockeyStick (1 + γ * (α - 1)) μ₀ (mix γ μ₁ μ₀) ≤ γ * hockeyStick α μ₀ μ₁`. -/
theorem hockeyStick_right_mix_le {α : ℝ≥0∞} (hα : 1 ≤ α) (γ : I) (μ₀ μ₁ : PMF β) :
    hockeyStick (1 + ENNReal.ofReal γ * (α - 1)) μ₀ (mix γ μ₁ μ₀) ≤
      ENNReal.ofReal γ * hockeyStick α μ₀ μ₁ := by
  simpa only [mix_self, hockeyStick_self hα, max_eq_left zero_le] using
    hockeyStick_mix_le hα γ μ₀ μ₀ μ₁

end MixtureContraction

/-! ### Boundary and non-vacuity witnesses -/

/-- Joint convexity (`hockeyStick_bind_mixture_le`) on concrete binary kernels mixed by a fair
coin. -/
private example :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let p : Bool → PMF Bool := fun b => if b then PMF.pure true else coin γ
    let q : Bool → PMF Bool := fun _ => coin γ
    hockeyStick 3 ((coin γ).bind p) ((coin γ).bind q) ≤
      ∑' b : Bool, coin γ b * hockeyStick 3 (p b) (q b) :=
  hockeyStick_bind_mixture_le 3 (coin ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩) _ _

/-- Convex-combination bound (`hockeyStick_mix_le_add`) at finite `α = 3`, `γ = 1/2` on concrete
`PMF Bool` distributions. -/
private example :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let α : ℝ≥0∞ := 3
    let α' : ℝ≥0∞ := 1 + ENNReal.ofReal γ * (α - 1)
    let μ₀ : PMF Bool := coin γ
    let μ₁ : PMF Bool := PMF.pure true
    let μ₁' : PMF Bool := PMF.pure false
    hockeyStick α' (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤
      ENNReal.ofReal γ *
        ((ENNReal.ofReal (1 - (γ : ℝ)) * (α - 1) / α) * hockeyStick α μ₁ μ₀ +
          (α' / α) * hockeyStick α μ₁ μ₁') :=
  hockeyStick_mix_le_add (α := 3) (by norm_num) (by simp)
    ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ _ _ _

/-- Two-sided mixture contraction (`hockeyStick_mix_le`) at both finite `α = 3` and `α = ⊤`
(including `γ = 1/2` and `γ = 1`). -/
private example :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let μ₀ : PMF Bool := coin γ
    let μ₁ : PMF Bool := PMF.pure true
    let μ₁' : PMF Bool := PMF.pure false
    hockeyStick (1 + ENNReal.ofReal γ * (3 - 1)) (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤
        ENNReal.ofReal γ * max (hockeyStick 3 μ₁ μ₁') (hockeyStick 3 μ₁ μ₀) ∧
      hockeyStick (1 + ENNReal.ofReal γ * (⊤ - 1)) (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤
        ENNReal.ofReal γ * max (hockeyStick ⊤ μ₁ μ₁') (hockeyStick ⊤ μ₁ μ₀) ∧
      hockeyStick (1 + ENNReal.ofReal (1 : I) * (⊤ - 1)) (mix 1 μ₁ μ₀) (mix 1 μ₁' μ₀) ≤
        ENNReal.ofReal (1 : I) * max (hockeyStick ⊤ μ₁ μ₁') (hockeyStick ⊤ μ₁ μ₀) :=
  ⟨hockeyStick_mix_le (by norm_num) _ _ _ _,
   hockeyStick_mix_le le_top _ _ _ _,
   hockeyStick_mix_le le_top _ _ _ _⟩

/-- One-sided add/remove contractions (`hockeyStick_mix_right` exact equality and
`hockeyStick_right_mix_le`) at both finite `α = 3` and `α = ⊤`. -/
private example :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let μ₀ : PMF Bool := coin γ
    let μ₁ : PMF Bool := PMF.pure true
    hockeyStick (1 + ENNReal.ofReal γ * (3 - 1)) (mix γ μ₁ μ₀) μ₀ =
        ENNReal.ofReal γ * hockeyStick 3 μ₁ μ₀ ∧
      hockeyStick (1 + ENNReal.ofReal γ * (⊤ - 1)) (mix γ μ₁ μ₀) μ₀ =
        ENNReal.ofReal γ * hockeyStick ⊤ μ₁ μ₀ ∧
      hockeyStick (1 + ENNReal.ofReal γ * (3 - 1)) μ₀ (mix γ μ₁ μ₀) ≤
        ENNReal.ofReal γ * hockeyStick 3 μ₀ μ₁ ∧
      hockeyStick (1 + ENNReal.ofReal γ * (⊤ - 1)) μ₀ (mix γ μ₁ μ₀) ≤
        ENNReal.ofReal γ * hockeyStick ⊤ μ₀ μ₁ :=
  ⟨hockeyStick_mix_right (by norm_num) _ _ _,
   hockeyStick_mix_right le_top _ _ _,
   hockeyStick_right_mix_le (by norm_num) _ _ _,
   hockeyStick_right_mix_le le_top _ _ _⟩

end Cslib.Probability.PMF
