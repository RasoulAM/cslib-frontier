/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Guruswami–Sudan decoding radius

For lists of size `l` and interpolation multiplicity `r`, the Guruswami–Sudan decoder of a code of
relative minimum distance `1 - R` corrects every fraction of errors below `gsRadius l r R`.
Sudan's decoder is the case `r = 1`. This file compares the radii for different `l` and `r`. The
best radius over `r` grows with `l` and tends to `1 - √R`.

## Main definitions

* `Cslib.Code.gsRadius`: the radius for a list size and a multiplicity.
* `Cslib.Code.gsRadiusMax`: the largest radius for a list size.

## Main results

* `Cslib.Code.gsRadius_le_succ_iff`, `Cslib.Code.gsRadius_le_succ_succ_iff`,
  `Cslib.Code.gsRadius_le_succ_left_iff`: the rates at which a larger `r` or `l` helps.
* `Cslib.Code.gsRadiusMax_le_succ`, `Cslib.Code.tendsto_gsRadiusMax`: monotonicity and the limit.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §§9.4–9.5 and Problems 9.5–9.7.
-/

public section

namespace Cslib.Code

/-- The radius `Θ_{l,r}(R)` of the Guruswami–Sudan decoder, [Roth2006], §9.5, for lists of size `l`
and multiplicity `r`. -/
@[expose] noncomputable def gsRadius (l r : ℕ) (R : ℝ) : ℝ :=
  1 - (r + 1) / (2 * (l + 1)) - l / (2 * r) * R

/-- [Roth2006], Problem 9.6(1), p. 292: when a larger multiplicity helps. -/
theorem gsRadius_le_succ_iff {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) (R : ℝ) :
    gsRadius l r R ≤ gsRadius l (r + 1) R ↔ (r * (r + 1) : ℝ) / (l * (l + 1)) ≤ R := by
  have h1 : (0 : ℝ) < l := by exact_mod_cast hl
  have h2 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [div_le_iff₀ (by positivity), ← sub_nonneg, ← sub_nonneg (b := (r * (r + 1) : ℝ))]
  have : gsRadius l (r + 1) R - gsRadius l r R =
      (R * (l * (l + 1)) - r * (r + 1)) * (1 / (2 * (l + 1) * r * (r + 1))) := by
    simp only [gsRadius]; push_cast; field_simp; ring
  rw [this, mul_nonneg_iff_of_pos_right (by positivity)]

/-- [Roth2006], Problem 9.6(2), p. 292. The source also allows `r = l`, but there the two sides are
equal for every `R`, by `gsRadius_self`. -/
theorem gsRadius_le_succ_succ_iff {l r : ℕ} (hr : 1 ≤ r) (hrl : r < l) (R : ℝ) :
    gsRadius l r R ≤ gsRadius (l + 1) (r + 1) R ↔
      (r * (r + 1) : ℝ) / ((l + 1) * (l + 2)) ≤ R := by
  have h2 : (0 : ℝ) < r := by exact_mod_cast hr
  have h3 : (0 : ℝ) < l - r := sub_pos.mpr (by exact_mod_cast hrl)
  rw [div_le_iff₀ (by positivity), ← sub_nonneg, ← sub_nonneg (b := (r * (r + 1) : ℝ))]
  have : gsRadius (l + 1) (r + 1) R - gsRadius l r R =
      (R * ((l + 1) * (l + 2)) - r * (r + 1)) *
        ((l - r) / (2 * (l + 1) * (l + 2) * r * (r + 1))) := by
    simp only [gsRadius]; push_cast; field_simp; ring
  rw [this, mul_nonneg_iff_of_pos_right (by positivity)]

/-- With multiplicity `l` the radius is half the relative distance, [Roth2006], Example 9.1. -/
theorem gsRadius_self {l : ℕ} (hl : 1 ≤ l) (R : ℝ) : gsRadius l l R = (1 - R) / 2 := by
  have h1 : (0 : ℝ) < l := by exact_mod_cast hl
  simp only [gsRadius]; field_simp; ring

/-- [Roth2006], Problem 9.6(3), p. 293: when a larger list helps. The case `r = 1` is Problem 9.5,
where the bound is `2 / ((l + 1) * (l + 2))`. -/
theorem gsRadius_le_succ_left_iff {l r : ℕ} (hr : 1 ≤ r) (R : ℝ) :
    gsRadius l r R ≤ gsRadius (l + 1) r R ↔
      R ≤ (r * (r + 1) : ℝ) / ((l + 1) * (l + 2)) := by
  have h2 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [le_div_iff₀ (by positivity), ← sub_nonneg, ← sub_nonneg (b := R * _)]
  have : gsRadius (l + 1) r R - gsRadius l r R =
      (r * (r + 1) - R * ((l + 1) * (l + 2))) * (1 / (2 * (l + 1) * (l + 2) * r)) := by
    simp only [gsRadius]; push_cast; field_simp; ring
  rw [this, mul_nonneg_iff_of_pos_right (by positivity)]

/-- The radius `Θ_l(R)` of [Roth2006], (9.15): the largest `gsRadius l r R` over `1 ≤ r ≤ l`. It is
zero for `l = 0`. -/
@[expose] noncomputable def gsRadiusMax (l : ℕ) (R : ℝ) : ℝ := ⨆ r : Set.Icc 1 l, gsRadius l r R

/-- There are no multiplicities for `l = 0`. -/
@[simp] theorem gsRadiusMax_zero_left (R : ℝ) : gsRadiusMax 0 R = 0 := by
  have : IsEmpty (Set.Icc 1 0) := ⟨fun p => by simpa using p.property⟩
  exact Real.iSup_of_isEmpty _

/-- Each `gsRadius l r R` is at most the maximum. -/
theorem gsRadius_le_gsRadiusMax {l r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) (R : ℝ) :
    gsRadius l r R ≤ gsRadiusMax l R :=
  le_ciSup (f := fun r : Set.Icc 1 l => gsRadius l r R) (Set.finite_range _).bddAbove ⟨r, hr, hrl⟩

/-- [Roth2006], Problem 9.7(1), p. 293: the radius grows with the list size. -/
theorem gsRadiusMax_le_succ {l : ℕ} (hl : 1 ≤ l) (R : ℝ) :
    gsRadiusMax l R ≤ gsRadiusMax (l + 1) R := by
  have : Nonempty (Set.Icc 1 l) := ⟨⟨1, le_rfl, hl⟩⟩
  refine ciSup_le fun ⟨r, hr, hrl⟩ => ?_
  rcases le_total R ((r * (r + 1) : ℝ) / ((l + 1) * (l + 2))) with h | h
  · exact ((gsRadius_le_succ_left_iff hr R).mpr h).trans (gsRadius_le_gsRadiusMax hr (by omega) R)
  · refine le_trans ?_ (gsRadius_le_gsRadiusMax (r := r + 1) (by omega) (by omega) R)
    rcases hrl.lt_or_eq with h' | rfl
    · exact (gsRadius_le_succ_succ_iff hr h' R).mpr h
    · rw [gsRadius_self hr, gsRadius_self (by omega)]

/-- The radius is at most the Johnson radius `1 - √R`, which is `johnsonRadiusLimit (1 - R)`. -/
theorem gsRadiusMax_le {l : ℕ} (hl : 1 ≤ l) {R : ℝ} (hR : 0 ≤ R) :
    gsRadiusMax l R ≤ 1 - √R := by
  have : Nonempty (Set.Icc 1 l) := ⟨⟨1, le_rfl, hl⟩⟩
  refine ciSup_le fun ⟨r, hr, hrl⟩ => ?_
  have h1 : (0 : ℝ) < l := by exact_mod_cast hl
  have h2 : (0 : ℝ) < r := by exact_mod_cast hr
  have h3 : (r : ℝ) ≤ l := by exact_mod_cast hrl
  have h4 : (r : ℝ) / l ≤ (r + 1) / (l + 1) := by rw [div_le_div_iff₀ h1 (by positivity)]; linarith
  have h5 : 2 * √R ≤ r / l + l / r * R := by
    have h : r / l + l / r * R - 2 * √R = (r - l * √R) ^ 2 / (l * r) := by
      have := Real.sq_sqrt hR
      field_simp
      rw [sub_sq, mul_pow, this]; ring
    linarith [show 0 ≤ (r - l * √R) ^ 2 / (l * r) by positivity]
  have h6 : gsRadius l r R = 1 - ((r + 1) / (l + 1) + l / r * R) / 2 := by
    simp only [gsRadius]; field_simp; ring
  rw [h6]; linarith

/-- The radius is within `1 / l` of the Johnson radius. -/
theorem le_gsRadiusMax {l : ℕ} (hl : 1 ≤ l) {R : ℝ} (hR1 : R ≤ 1) :
    1 - √R - 1 / l ≤ gsRadiusMax l R := by
  have h1 : (0 : ℝ) < l := by exact_mod_cast hl
  have hs := Real.sqrt_nonneg R
  have hs1 : √R ≤ 1 := Real.sqrt_le_one.mpr hR1
  let r := max 1 ⌈l * √R⌉₊
  have hr : 1 ≤ r := le_max_left _ _
  have hrl : r ≤ l := max_le hl (Nat.ceil_le.mpr (by nlinarith))
  have h2 : (0 : ℝ) < r := by exact_mod_cast hr
  have hlo : l * √R ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hhi : (r : ℝ) ≤ l * √R + 1 := by
    rw [Nat.cast_max]
    exact max_le (by norm_num; positivity) (Nat.ceil_lt_add_one (by positivity)).le
  refine le_trans ?_ (gsRadius_le_gsRadiusMax hr hrl R)
  have h3 : ((r : ℝ) + 1) / (2 * (l + 1)) ≤ √R / 2 + 1 / l := by
    have : √R / 2 + 1 / l = (l * √R + 2) / (2 * l) := by field_simp
    rw [this]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have h4 : (l : ℝ) / (2 * r) * R ≤ √R / 2 := by
    rcases le_total R 0 with hR | hR
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hR).trans (by positivity)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.mul_self_sqrt hR, mul_le_mul_of_nonneg_left hlo hs]
  rw [gsRadius]; linarith

/-- [Roth2006], Problem 9.7(2), p. 293: the radius tends to the Johnson radius `1 - √R`. -/
theorem tendsto_gsRadiusMax {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    Filter.Tendsto (gsRadiusMax · R) Filter.atTop (nhds (1 - √R)) := by
  have h : Filter.Tendsto (fun l : ℕ => 1 - √R - 1 / (l : ℝ)) Filter.atTop (nhds (1 - √R)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
  · exact le_gsRadiusMax hl hR1
  · exact gsRadiusMax_le hl hR

end Cslib.Code
