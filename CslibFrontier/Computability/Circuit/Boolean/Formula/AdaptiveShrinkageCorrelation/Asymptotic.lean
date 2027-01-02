/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.KaneWilliamsB
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.FiniteBound
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic non-explicit adaptive-shrinkage agreement and correlation bounds

This module instantiates the finite-parameter adaptive-shrinkage agreement upper bound
(`card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`) in the asymptotic regime `β ∈ (0, 1 / 2)` and
`δ > 0`, giving a non-explicit average-case hardness step toward [KomargodskiRaz2013] for
canonical De Morgan formulas (`Cslib.Circuits.Formula signature`) of leaf size
`< N ^ (5 / 2 - 3 * β - δ)` on `kaneWilliamsB`, together with a two-sided correlation corollary
via `Formula.not` and an unconditional existential instantiation of small-bias rows via
`exists_isSmallBias_kaneWilliamsRows` [AlonGoldreichHastadPeralta1992].

Unlike the explicit function in [KomargodskiRaz2013], neither the small-bias row map `r_rows` nor
`kaneWilliamsB` is certified uniform or polynomial-time computable here. Moreover, the asymptotic
theorems apply only at the sparse parametrized input lengths `N = n + k * ℓ` (with
`r = ⌊n ^ β⌋₊`, `k = 16 * r`, and `ℓ = n / k`), not at arbitrary input lengths.

## Main results

* `Cslib.Circuits.Boolean.card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr`: non-explicit
  one-sided `1 / 2 + 2 ^ (-3 * r)` (informally `1 / 2 + 2 ^ (-Ω(N ^ β))`) agreement upper bound at
  sparse input lengths `N = n + k * ℓ` and leaf size `< N ^ (5 / 2 - 3 * β - δ)` for canonical
  `Formula signature`, universally over every `2 ^ (-7 * r)`-biased row family (a non-explicit
  step toward [KomargodskiRaz2013]).
* `Cslib.Circuits.Boolean.abs_agree_kaneWilliamsB_sub_half_lt_of_leafSize_lt_exp_corr`: two-sided
  non-explicit correlation corollary
  `|(#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) / 2 ^ N - 1 / 2| < 2 ^ (-3 * r)`
  at sparse lengths `N = n + k * ℓ`, derived by applying the one-sided agreement upper bound to
  both `F` and `F.not`.
* `Cslib.Circuits.Boolean.exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr`:
  non-explicit existentially instantiated one-sided agreement upper bound at sparse lengths
  `N = n + k * ℓ`, witnessing `r_rows` together with its `IsSmallBias` guarantee via
  `exists_isSmallBias_kaneWilliamsRows` (without certifying polynomial-time or uniform
  computability of `r_rows` or `kaneWilliamsB`) [AlonGoldreichHastadPeralta1992],
  [KomargodskiRaz2013].

## Implementation notes

* The asymptotic parameter choices (`δ'`, `ε₀`, `η`, `θ`, `A_M`, `C_K`, `C_log`, `C_sh`) and
  their derived large-`n` threshold inequalities are bundled in private structures
  `AsymptoticSetup`, `ThresholdBounds`, `BlockDimBounds`, `LeafTargetBounds`, and
  `LiveRatioBounds`, replacing long positional parameter lists and multi-way conjunctions.
* Public theorem statements bind `r`, `k`, `ℓ` via equality hypotheses
  `r = ⌊(n : ℝ) ^ β⌋₊ → k = 16 * r → ℓ = n / k → ...` rather than inline `let` bindings so
  callers specialize directly with `rfl` without dependent-type zeta-expansion friction.

## References

* [AlonGoldreichHastadPeralta1992]
* [KaneWilliams2016]
* [KomargodskiRaz2013]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Function Probability
open Cslib.Circuits.Boolean.WeightedThreshold
open Cslib.Circuits.Formula.Hastad

/-! ### Elementary real-power and logarithm helpers -/

private theorem le_rpow_of_rpow_inv_le {C x α : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hx : C ^ α⁻¹ ≤ x) : C ≤ x ^ α := by
  calc C = (C ^ α⁻¹) ^ α := (Real.rpow_inv_rpow hC hα.ne').symm
    _ ≤ x ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hC _) hx hα.le

private theorem nat_clog_le_two_mul_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 k) with hc | hc
  · rw [hc, Nat.cast_zero]
    linarith [Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  · have hlt : (2 : ℝ) ^ (Nat.clog 2 k - 1) < k := by
      exact_mod_cast lt_of_not_ge fun h =>
        Nat.not_lt_of_ge ((Nat.clog_le_iff_le_pow one_lt_two).mpr h) (Nat.sub_lt hc Nat.one_pos)
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow, Nat.cast_sub hc, Nat.cast_one] at hlog
    cast_nlinarith [Real.log_two_gt_d9]

private theorem mul_log_le_rpow_of_le_half_rpow {c β x : ℝ} (hc : 0 ≤ c) (hβ : 0 < β)
    (hx : 0 < x) (h : 2 * c / β ≤ x ^ (β / 2)) :
    c * Real.log x ≤ x ^ β := by
  have hl := Real.log_le_rpow_div hx.le (half_pos hβ)
  calc c * Real.log x ≤ c * (x ^ (β / 2) / (β / 2)) := mul_le_mul_of_nonneg_left hl hc
    _ = (2 * c / β) * x ^ (β / 2) := by field_simp
    _ ≤ x ^ (β / 2) * x ^ (β / 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x ^ β := by
        rw [← Real.rpow_add hx]
        congr 1
        ring

/-! ### Asymptotic parameter schedule and threshold bounds -/

/-- Valid exponent pair `(β, δ)` generating the derived asymptotic constants for the
Komargodski–Raz parameter regime. -/
private structure AsymptoticSetup where
  β : ℝ
  δ : ℝ
  hβ0 : 0 < β
  hβhalf : β < 1 / 2
  hδ0 : 0 < δ

namespace AsymptoticSetup

private noncomputable def δ' (s : AsymptoticSetup) : ℝ := min s.δ ((1 - 2 * s.β) / 4)
private noncomputable def ε₀ (s : AsymptoticSetup) : ℝ := s.δ' / 6
private noncomputable def η (s : AsymptoticSetup) : ℝ := s.δ' / 8
private noncomputable def θ (s : AsymptoticSetup) : ℝ := (1 - 2 * s.β) / 2
private noncomputable def A_M (s : AsymptoticSetup) : ℝ := 8 / (s.ε₀ ^ 2 * (1 - 2 * s.β))
private noncomputable def C_K (s : AsymptoticSetup) : ℕ := ⌈4 * s.A_M + 10⌉₊
private noncomputable def C_log (s : AsymptoticSetup) : ℝ := 1 + 2 / s.η
private noncomputable def C_sh (s : AsymptoticSetup) : ℝ :=
  8 * (8 * s.C_log) * (66 * (s.C_K : ℝ)) ^ ((3 / 2 : ℝ) * (1 - 2 * s.ε₀))

private theorem hδ'_pos (s : AsymptoticSetup) : 0 < s.δ' :=
  lt_min s.hδ0 (by linarith [s.hβhalf])

private theorem hδ'_le_δ (s : AsymptoticSetup) : s.δ' ≤ s.δ := min_le_left _ _

private theorem hδ'_le (s : AsymptoticSetup) : s.δ' ≤ (1 - 2 * s.β) / 4 := min_le_right _ _

private theorem hε₀_pos (s : AsymptoticSetup) : 0 < s.ε₀ := by
  have := s.hδ'_pos
  unfold ε₀
  positivity

private theorem hε₀_lt_half (s : AsymptoticSetup) : s.ε₀ < 1 / 2 := by
  have := s.hδ'_le
  have := s.hβ0
  unfold ε₀
  linarith

private theorem hη_pos (s : AsymptoticSetup) : 0 < s.η := by
  have := s.hδ'_pos
  unfold η
  positivity

private theorem hη_lt_one (s : AsymptoticSetup) : 0 < 1 - s.η := by
  have := s.hδ'_le
  have := s.hβ0
  unfold η
  linarith

private theorem hθ_pos (s : AsymptoticSetup) : 0 < s.θ := by
  have := s.hβhalf
  unfold θ
  linarith

private theorem hAM_pos (s : AsymptoticSetup) : 0 < s.A_M := by
  have hε := s.hε₀_pos
  have h12 : 0 < 1 - 2 * s.β := by linarith [s.hβhalf]
  unfold A_M
  positivity

private theorem hCK_ge (s : AsymptoticSetup) : 4 * s.A_M + 10 ≤ (s.C_K : ℝ) :=
  Nat.le_ceil _

private theorem hCK10 (s : AsymptoticSetup) : 10 ≤ s.C_K := by
  have hge := s.hCK_ge
  have hAM := s.hAM_pos
  exact_mod_cast (show (10 : ℝ) ≤ (s.C_K : ℝ) by linarith)

private theorem hCK1 (s : AsymptoticSetup) : (1 : ℝ) ≤ (s.C_K : ℝ) :=
  Nat.one_le_cast.mpr (le_trans (by decide) s.hCK10)

private theorem hClog_pos (s : AsymptoticSetup) : 0 < s.C_log := by
  have := s.hη_pos
  unfold C_log
  positivity

private theorem hCsh_pos (s : AsymptoticSetup) : 0 < s.C_sh := by
  have := s.hClog_pos
  have := s.hCK1
  unfold C_sh
  positivity

/-- The seven large-`n` power thresholds needed to instantiate the finite bound. -/
private structure ThresholdBounds (s : AsymptoticSetup) (n : ℕ) : Prop where
  x_ge_16 : 16 ≤ (n : ℝ)
  pow_β_ge_10 : (10 : ℝ) ≤ (n : ℝ) ^ s.β
  pow_θ_ge : 66 * (s.C_K : ℝ) ≤ (n : ℝ) ^ s.θ
  pow_half_β_ge : 32 / s.β ≤ (n : ℝ) ^ (s.β / 2)
  pow_η_ge_13 : (13 : ℝ) ≤ (n : ℝ) ^ s.η
  pow_one_sub_η_ge : 8 * s.C_log ≤ (n : ℝ) ^ (1 - s.η)
  pow_δ'_ge : s.C_sh ≤ (n : ℝ) ^ (3 / 8 * s.δ')

/-- Concrete threshold `n₀` beyond which `s.ThresholdBounds n` holds for all `n ≥ n₀`. -/
private noncomputable def threshold (s : AsymptoticSetup) : ℕ :=
  let B1 : ℝ := max 16 ((10 : ℝ) ^ s.β⁻¹)
  let B2 : ℝ := max ((66 * (s.C_K : ℝ)) ^ s.θ⁻¹) ((32 / s.β) ^ (s.β / 2)⁻¹)
  let B3 : ℝ := max ((13 : ℝ) ^ s.η⁻¹) ((8 * s.C_log) ^ (1 - s.η)⁻¹)
  let B4 : ℝ := s.C_sh ^ (3 / 8 * s.δ')⁻¹
  ⌈max (max B1 B2) (max B3 B4)⌉₊

private theorem thresholdBounds_of_le (s : AsymptoticSetup) {n : ℕ} (hn : s.threshold ≤ n) :
    s.ThresholdBounds n := by
  let B1 : ℝ := max 16 ((10 : ℝ) ^ s.β⁻¹)
  let B2 : ℝ := max ((66 * (s.C_K : ℝ)) ^ s.θ⁻¹) ((32 / s.β) ^ (s.β / 2)⁻¹)
  let B3 : ℝ := max ((13 : ℝ) ^ s.η⁻¹) ((8 * s.C_log) ^ (1 - s.η)⁻¹)
  let B4 : ℝ := s.C_sh ^ (3 / 8 * s.δ')⁻¹
  have hnR : max (max B1 B2) (max B3 B4) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr hn)
  have hB1 : B1 ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hnR)
  have hB2 : B2 ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hnR)
  have hB3 : B3 ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hnR)
  have hB4 : B4 ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hnR)
  have hβ0 := s.hβ0
  have hδ' := s.hδ'_pos
  have hClog := s.hClog_pos
  exact {
    x_ge_16 := (le_max_left _ _).trans hB1
    pow_β_ge_10 := le_rpow_of_rpow_inv_le hβ0 (by norm_num) ((le_max_right _ _).trans hB1)
    pow_θ_ge := le_rpow_of_rpow_inv_le s.hθ_pos (by positivity) ((le_max_left _ _).trans hB2)
    pow_half_β_ge :=
      le_rpow_of_rpow_inv_le (by positivity) (by positivity) ((le_max_right _ _).trans hB2)
    pow_η_ge_13 := le_rpow_of_rpow_inv_le s.hη_pos (by norm_num) ((le_max_left _ _).trans hB3)
    pow_one_sub_η_ge :=
      le_rpow_of_rpow_inv_le s.hη_lt_one (by positivity) ((le_max_right _ _).trans hB3)
    pow_δ'_ge := le_rpow_of_rpow_inv_le (by positivity) s.hCsh_pos.le hB4
  }

/-- Derived block-dimension inequalities at message length `n`. -/
private structure BlockDimBounds (s : AsymptoticSetup) (n : ℕ) : Prop where
  r_ge_10 : 10 ≤ ⌊(n : ℝ) ^ s.β⌋₊
  log_gt_one : 1 < Real.log (n : ℝ)
  eight_log_le_r : 8 * Real.log (n : ℝ) ≤ (⌊(n : ℝ) ^ s.β⌋₊ : ℝ)
  CK_mul_pow_le : 66 * (s.C_K : ℝ) * (n : ℝ) ^ (2 * s.β) ≤ (n : ℝ)
  sixtySix_pow_le : 66 * (n : ℝ) ^ (2 * s.β) ≤ (n : ℝ)
  ell_ge_one : 1 ≤ n / (16 * ⌊(n : ℝ) ^ s.β⌋₊)
  Ny_ge_half : (n : ℝ) / 2 ≤ ((16 * ⌊(n : ℝ) ^ s.β⌋₊ * (n / (16 * ⌊(n : ℝ) ^ s.β⌋₊)) : ℕ) : ℝ)
  log_k_le_r : Real.log ((16 * ⌊(n : ℝ) ^ s.β⌋₊ : ℕ) : ℝ) ≤ (⌊(n : ℝ) ^ s.β⌋₊ : ℝ)

/-- Derived target leaf-size bounds for `L_T = n / (4 * (4 + clog 2 (16 * r)))`. -/
private structure LeafTargetBounds (s : AsymptoticSetup) (n : ℕ) : Prop where
  LT_ge_one : 1 ≤ n / (4 * (4 + Nat.clog 2 (16 * ⌊(n : ℝ) ^ s.β⌋₊)))
  LT_ge_rpow :
    (n : ℝ) ^ (1 - s.η) / (8 * s.C_log) ≤
      ((n / (4 * (4 + Nat.clog 2 (16 * ⌊(n : ℝ) ^ s.β⌋₊))) : ℕ) : ℝ)
  count_lt :
    n / (4 * (4 + Nat.clog 2 (16 * ⌊(n : ℝ) ^ s.β⌋₊))) *
        (4 + Nat.clog 2 (16 * ⌊(n : ℝ) ^ s.β⌋₊)) +
      16 * ⌊(n : ℝ) ^ s.β⌋₊ + 9 * ⌊(n : ℝ) ^ s.β⌋₊ + 6 < n

/-- Derived live-variable ratio bounds for `K_live = C_K * r * (16 * r)`. -/
private structure LiveRatioBounds (s : AsymptoticSetup) (n : ℕ) : Prop where
  two_K_le :
    2 * (s.C_K * ⌊(n : ℝ) ^ s.β⌋₊ * (16 * ⌊(n : ℝ) ^ s.β⌋₊)) ≤
      16 * ⌊(n : ℝ) ^ s.β⌋₊ * (n / (16 * ⌊(n : ℝ) ^ s.β⌋₊))
  p_inv_ge_full :
    (n : ℝ) ^ (1 - 2 * s.β) / (66 * (s.C_K : ℝ)) ≤
      ((16 * ⌊(n : ℝ) ^ s.β⌋₊ * (n / (16 * ⌊(n : ℝ) ^ s.β⌋₊)) + 1 : ℕ) : ℝ) /
        ((2 * (s.C_K * ⌊(n : ℝ) ^ s.β⌋₊ * (16 * ⌊(n : ℝ) ^ s.β⌋₊)) + 1 : ℕ) : ℝ)
  p_inv_ge_pow :
    (n : ℝ) ^ s.θ ≤
      ((16 * ⌊(n : ℝ) ^ s.β⌋₊ * (n / (16 * ⌊(n : ℝ) ^ s.β⌋₊)) + 1 : ℕ) : ℝ) /
        ((2 * (s.C_K * ⌊(n : ℝ) ^ s.β⌋₊ * (16 * ⌊(n : ℝ) ^ s.β⌋₊)) + 1 : ℕ) : ℝ)

end AsymptoticSetup

/-! ### Asymptotic verification of shrinkage and block-death inequalities -/

private theorem asymp_shrink_ratio_le (s : AsymptoticSetup) {x p_inv : ℝ} {L_T L₀ : ℕ}
    (hx16 : 16 ≤ x) (hLTpos : 1 ≤ L_T)
    (hL₀_le : (L₀ : ℝ) ≤ 8 * x ^ (5 / 2 - 3 * s.β - s.δ'))
    (hLT_ge : x ^ (1 - s.η) / (8 * s.C_log) ≤ (L_T : ℝ))
    (hp_inv_ge_full : x ^ (1 - 2 * s.β) / (66 * (s.C_K : ℝ)) ≤ p_inv)
    (hT7 : s.C_sh ≤ x ^ (3 / 8 * s.δ')) :
    (L₀ : ℝ) / (L_T : ℝ) ≤ p_inv ^ ((3 / 2 : ℝ) * (1 - 2 * s.ε₀)) := by
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hClog_pos := s.hClog_pos
  have hLT_posR : (0 : ℝ) < L_T := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hLT_posR]
  set a : ℝ := (3 / 2 : ℝ) * (1 - 2 * s.ε₀)
  have ha_pos : 0 < a := by
    have := s.hε₀_lt_half
    simp only [a]
    nlinarith
  have hCK_pos : 0 < 66 * (s.C_K : ℝ) := by linarith [s.hCK1]
  have hp_rpow : x ^ ((1 - 2 * s.β) * a) / (66 * (s.C_K : ℝ)) ^ a ≤ p_inv ^ a := by
    real_log [hp_inv_ge_full]
  have hexp_ge : 5 / 2 - 3 * s.β - s.δ' + 3 / 8 * s.δ' ≤ (1 - s.η) + (1 - 2 * s.β) * a := by
    have := s.hβ0
    have := s.hδ'_pos
    have := s.hδ'_le
    simp only [a, AsymptoticSetup.η, AsymptoticSetup.ε₀]
    nlinarith
  have hpow_ge : x ^ (5 / 2 - 3 * s.β - s.δ') * x ^ (3 / 8 * s.δ') ≤
      x ^ (1 - s.η) * x ^ ((1 - 2 * s.β) * a) := by real_log [hexp_ge]
  have hprod_ge : 8 * x ^ (5 / 2 - 3 * s.β - s.δ') ≤
      (x ^ (1 - s.η) / (8 * s.C_log)) * (x ^ ((1 - 2 * s.β) * a) / (66 * (s.C_K : ℝ)) ^ a) := by
    have hden_pos : 0 < (8 * s.C_log) * (66 * (s.C_K : ℝ)) ^ a := by positivity
    rw [div_mul_div_comm, le_div_iff₀ hden_pos]
    calc 8 * x ^ (5 / 2 - 3 * s.β - s.δ') * ((8 * s.C_log) * (66 * (s.C_K : ℝ)) ^ a)
        = s.C_sh * x ^ (5 / 2 - 3 * s.β - s.δ') := by
          unfold AsymptoticSetup.C_sh
          ring
      _ ≤ x ^ (3 / 8 * s.δ') * x ^ (5 / 2 - 3 * s.β - s.δ') := by gcongr
      _ = x ^ (5 / 2 - 3 * s.β - s.δ') * x ^ (3 / 8 * s.δ') := mul_comm _ _
      _ ≤ x ^ (1 - s.η) * x ^ ((1 - 2 * s.β) * a) := hpow_ge
  calc (L₀ : ℝ) ≤ 8 * x ^ (5 / 2 - 3 * s.β - s.δ') := hL₀_le
    _ ≤ (x ^ (1 - s.η) / (8 * s.C_log)) * (x ^ ((1 - 2 * s.β) * a) / (66 * (s.C_K : ℝ)) ^ a) :=
        hprod_ge
    _ ≤ (L_T : ℝ) * p_inv ^ a := mul_le_mul hLT_ge hp_rpow (by positivity) (Nat.cast_nonneg _)
    _ = p_inv ^ a * (L_T : ℝ) := mul_comm _ _

private theorem asymp_shrink_tail_le (s : AsymptoticSetup) {x p : ℝ} {r M : ℕ}
    (hx16 : 16 ≤ x) (hr10 : 10 ≤ r) (hp_pos : 0 < p) (hp_inv_ge_pow : x ^ s.θ ≤ p⁻¹)
    (hM_ge : 8 * (r : ℝ) / (s.ε₀ ^ 2 * (1 - 2 * s.β) * Real.log x) ≤ (M : ℝ)) :
    p ^ ((3 / 2 : ℝ) * s.ε₀ ^ 2 * (M : ℝ)) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hε₀pos := s.hε₀_pos
  have h12β : 0 < 1 - 2 * s.β := by linarith [s.hβhalf]
  have hexp_ge : ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤
      (3 / 2 : ℝ) * s.ε₀ ^ 2 * (M : ℝ) * (s.θ * Real.log x) := by
    have hMmul : 8 * (r : ℝ) ≤ s.ε₀ ^ 2 * (1 - 2 * s.β) * Real.log x * (M : ℝ) :=
      (div_le_iff₀' (by positivity)).mp hM_ge
    have h6r : 6 * (r : ℝ) ≤ (3 / 2 : ℝ) * s.ε₀ ^ 2 * (M : ℝ) * (s.θ * Real.log x) := by
      unfold AsymptoticSetup.θ
      linarith
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hrR : (10 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr10
    have h3r : ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤ 6 * (r : ℝ) := by
      cast_nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    linarith
  real_log [hp_inv_ge_pow, hexp_ge,
    show (0 : ℝ) ≤ (3 / 2 : ℝ) * s.ε₀ ^ 2 * (M : ℝ) by positivity]

/-- Verify the shrinkage-failure inequality of `card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`
under the asymptotic parameter choices. -/
private theorem asymp_shrink_bound (s : AsymptoticSetup) {x : ℝ} {r k ℓ M K_live L_T L₀ : ℕ}
    (hx16 : 16 ≤ x) (hr10 : 10 ≤ r) (hM2 : 2 ≤ M)
    (hLTpos : 1 ≤ L_T) (hKpos : 1 ≤ K_live) (hNypos : 1 ≤ k * ℓ)
    (hL₀_le : (L₀ : ℝ) ≤ 8 * x ^ (5 / 2 - 3 * s.β - s.δ'))
    (hLT_ge : x ^ (1 - s.η) / (8 * s.C_log) ≤ (L_T : ℝ))
    (hp_inv_ge_pow : x ^ s.θ ≤ ((k * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ))
    (hp_inv_ge_full : x ^ (1 - 2 * s.β) / (66 * (s.C_K : ℝ)) ≤
      ((k * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ))
    (hM_ge : 8 * (r : ℝ) / (s.ε₀ ^ 2 * (1 - 2 * s.β) * Real.log x) ≤ (M : ℝ))
    (hT7 : s.C_sh ≤ x ^ (3 / 8 * s.δ')) :
    ((L₀ : ℝ) / (L_T : ℝ)) ^ (s.ε₀ * (M : ℝ)) *
      (((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)) ^
        ((3 / 2 : ℝ) * (1 - s.ε₀) * (s.ε₀ * (M : ℝ))) ≤
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r) := by
  have hε₀pos := s.hε₀_pos
  have hlam_pos : 0 < s.ε₀ * (M : ℝ) := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    positivity
  let p : ℝ := ((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < ((2 * K_live + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < ((k * ℓ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hp_inv_eq : p⁻¹ = ((k * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ) := inv_div _ _
  have hL0_div_le : (L₀ : ℝ) / (L_T : ℝ) ≤ p⁻¹ ^ ((3 / 2 : ℝ) * (1 - 2 * s.ε₀)) :=
    asymp_shrink_ratio_le s hx16 hLTpos hL₀_le hLT_ge (hp_inv_eq ▸ hp_inv_ge_full) hT7
  have hcomb : ((L₀ : ℝ) / (L_T : ℝ)) ^ (s.ε₀ * (M : ℝ)) *
      p ^ ((3 / 2 : ℝ) * (1 - s.ε₀) * (s.ε₀ * (M : ℝ))) ≤
      p ^ ((3 / 2 : ℝ) * s.ε₀ ^ 2 * (M : ℝ)) := by
    rcases Nat.eq_zero_or_pos L₀ with rfl | hL₀pos
    · simp only [Nat.cast_zero, zero_div, Real.zero_rpow hlam_pos.ne', zero_mul]
      positivity
    · have hL₀r : (0 : ℝ) < L₀ := Nat.cast_pos.mpr hL₀pos
      have hLTr : (0 : ℝ) < L_T := Nat.cast_pos.mpr hLTpos
      real_log [hL0_div_le]
  exact hcomb.trans (asymp_shrink_tail_le s hx16 hr10 hp_pos (hp_inv_eq ▸ hp_inv_ge_pow) hM_ge)

/-- Verify the block-death inequality of `card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage` under
the asymptotic parameter choices. -/
private theorem asymp_block_bound (s : AsymptoticSetup) {x : ℝ} {r M L₀ : ℕ}
    (hr10 : 10 ≤ r) (hL₀2 : 2 ≤ L₀) (hx16 : 16 ≤ x)
    (hL₀_le : (L₀ : ℝ) ≤ x ^ (4 : ℕ))
    (hM_le : (M : ℝ) ≤ s.A_M * (r : ℝ) / Real.log x + 2)
    (hlogx_le : 8 * Real.log x ≤ (r : ℝ))
    (hlogk_le : Real.log ((16 * r : ℕ) : ℝ) ≤ (r : ℝ)) :
    ((16 * r : ℕ) : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ *
      Real.exp (-((((s.C_K * r * (16 * r) : ℕ) : ℝ)) / ((16 * r : ℕ) : ℝ))) ≤
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hrR : (10 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr10
  have hL₀pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr (by omega)
  have hlogL₀ : Real.log (L₀ : ℝ) ≤ 4 * Real.log x := by real_log [hL₀_le]
  have hlogL₀_nn : 0 ≤ Real.log (L₀ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ L₀ by omega))
  have hMlog : (M : ℝ) * Real.log (L₀ : ℝ) ≤ (4 * s.A_M + 1) * (r : ℝ) := by
    calc (M : ℝ) * Real.log (L₀ : ℝ)
        ≤ (s.A_M * (r : ℝ) / Real.log x + 2) * (4 * Real.log x) :=
          mul_le_mul hM_le hlogL₀ hlogL₀_nn (by
            have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
            linarith)
      _ = 4 * s.A_M * (r : ℝ) + 8 * Real.log x := by
          field_simp
          ring
      _ ≤ (4 * s.A_M + 1) * (r : ℝ) := by linarith
  have hHmax : (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) ≤ (4 * s.A_M + 2) * (r : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) * Real.log (L₀ : ℝ))).le
    linarith
  have hk_pos : (0 : ℝ) < ((16 * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_eq :
      (((s.C_K * r * (16 * r) : ℕ) : ℝ)) / ((16 * r : ℕ) : ℝ) = (s.C_K : ℝ) * (r : ℝ) := by
    push_cast
    field_simp
  rw [hdiv_eq]
  have hCK_ge := s.hCK_ge
  have hlog_sum : Real.log ((16 * r : ℕ) : ℝ) +
      (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * Real.log 2 +
      ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤ (s.C_K : ℝ) * (r : ℝ) := by
    have hH2 : (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * Real.log 2 ≤ (4 * s.A_M + 2) * (r : ℝ) := by
      have : (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * Real.log 2 ≤
          (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg _)
      linarith
    have h3r : ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤ 4 * (r : ℝ) := by
      have : ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤ ((3 * r + 3 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg _)
      cast_linarith
    nlinarith
  real_log [hlog_sum]

private theorem asymp_verify_block_dims (s : AsymptoticSetup) {n : ℕ}
    (ht : s.ThresholdBounds n) : s.BlockDimBounds n := by
  let r := ⌊(n : ℝ) ^ s.β⌋₊
  let k := 16 * r
  let ℓ := n / k
  have hxpos : (0 : ℝ) < n := by linarith [ht.x_ge_16]
  have hx1 : (1 : ℝ) ≤ n := by linarith [ht.x_ge_16]
  have hr10 : 10 ≤ r := Nat.le_floor (by exact_mod_cast ht.pow_β_ge_10)
  have hr_le : (r : ℝ) ≤ (n : ℝ) ^ s.β := Nat.floor_le (Real.rpow_nonneg hxpos.le s.β)
  have hr_ge : (n : ℝ) ^ s.β / 2 ≤ (r : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) ^ s.β), ht.pow_β_ge_10]
  have hlogx_gt1 : 1 < Real.log (n : ℝ) := by
    have h16 : (4 : ℝ) * Real.log 2 = Real.log 16 := by
      calc (4 : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by
              rw [Real.log_pow]
              norm_num
        _ = Real.log 16 := by norm_num
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 16) ht.x_ge_16, Real.log_two_gt_d9]
  have h8log : 8 * Real.log (n : ℝ) ≤ (r : ℝ) := by
    have h16log : 16 * Real.log (n : ℝ) ≤ (n : ℝ) ^ s.β :=
      mul_log_le_rpow_of_le_half_rpow (by norm_num) s.hβ0 hxpos (by
        have h32 : 2 * (16 : ℝ) / s.β = 32 / s.β := by ring
        rw [h32]
        exact ht.pow_half_β_ge)
    linarith
  have hCK_r2_le : 66 * (s.C_K : ℝ) * (n : ℝ) ^ (2 * s.β) ≤ (n : ℝ) := by
    have hexp : (n : ℝ) ^ s.θ * (n : ℝ) ^ (2 * s.β) ≤ (n : ℝ) := by
      rw [← Real.rpow_add hxpos]
      have hsum : s.θ + 2 * s.β ≤ 1 := by
        unfold AsymptoticSetup.θ
        linarith [s.hβhalf]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 hsum).trans_eq (Real.rpow_one _)
    exact (mul_le_mul_of_nonneg_right ht.pow_θ_ge (Real.rpow_nonneg hxpos.le _)).trans hexp
  have hxβ_le_2β : (n : ℝ) ^ s.β ≤ (n : ℝ) ^ (2 * s.β) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [s.hβ0])
  have h66 : 66 * (n : ℝ) ^ (2 * s.β) ≤ (n : ℝ) := by
    have hCK1 := s.hCK1
    calc 66 * (n : ℝ) ^ (2 * s.β) = 66 * 1 * (n : ℝ) ^ (2 * s.β) := by ring
      _ ≤ 66 * (s.C_K : ℝ) * (n : ℝ) ^ (2 * s.β) := by gcongr
      _ ≤ (n : ℝ) := hCK_r2_le
  have hk_le_quarter : (k : ℝ) ≤ (n : ℝ) / 4 := by
    simp only [k]
    cast_linarith
  have hk_le_n : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ n by linarith)
  have hℓ1 : 1 ≤ ℓ := Nat.div_pos hk_le_n (by omega)
  have hNy_ge : (n : ℝ) / 2 ≤ ((k * ℓ : ℕ) : ℝ) := by
    have hlt : n < k * ℓ + k := by
      simpa [Nat.mul_add] using Nat.lt_mul_div_succ n (by omega : 0 < k)
    have hgt : ((n - k : ℕ) : ℝ) ≤ ((k * ℓ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub hk_le_n] at hgt
    linarith
  have hlogk_le : Real.log (k : ℝ) ≤ (r : ℝ) := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (show (k : ℝ) ≤ n by exact hk_le_quarter.trans (by linarith))]
  exact ⟨hr10, hlogx_gt1, h8log, hCK_r2_le, h66, hℓ1, hNy_ge, hlogk_le⟩

private theorem asymp_verify_LT_bounds (s : AsymptoticSetup) {n : ℕ}
    (ht : s.ThresholdBounds n) (hd : s.BlockDimBounds n) : s.LeafTargetBounds n := by
  let r := ⌊(n : ℝ) ^ s.β⌋₊
  let k := 16 * r
  let D := 4 + Nat.clog 2 k
  let L_T := n / (4 * D)
  have hxpos : (0 : ℝ) < n := by linarith [ht.x_ge_16]
  have hClog_pos := s.hClog_pos
  have hr10 : 10 ≤ r := hd.r_ge_10
  have hr_le : (r : ℝ) ≤ (n : ℝ) ^ s.β := Nat.floor_le (Real.rpow_nonneg hxpos.le s.β)
  have hxβ_le_2β : (n : ℝ) ^ s.β ≤ (n : ℝ) ^ (2 * s.β) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [ht.x_ge_16]) (by linarith [s.hβ0])
  have hk_eq : (k : ℝ) = 16 * (r : ℝ) := by exact_mod_cast rfl
  -- Step 1: bound the Polish encoding overhead `D = 4 + clog 2 k ≤ C_log * n ^ η`.
  have hD_le : (D : ℝ) ≤ s.C_log * (n : ℝ) ^ s.η := by
    have hclog := nat_clog_le_two_mul_log_add_one (show 1 ≤ k by omega)
    have hlogk := Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (show (k : ℝ) ≤ n by linarith [hd.sixtySix_pow_le])
    have hlogx_rpow := Real.log_le_rpow_div hxpos.le s.hη_pos
    have hdiv : 2 * ((n : ℝ) ^ s.η / s.η) = (2 / s.η) * (n : ℝ) ^ s.η := by ring
    simp only [D, AsymptoticSetup.C_log]
    cast_linarith [ht.pow_η_ge_13]
  have h8D_le_x : 8 * (D : ℝ) ≤ (n : ℝ) := by
    calc 8 * (D : ℝ) ≤ (8 * s.C_log) * (n : ℝ) ^ s.η := by linarith
      _ ≤ (n : ℝ) ^ (1 - s.η) * (n : ℝ) ^ s.η :=
          mul_le_mul_of_nonneg_right ht.pow_one_sub_η_ge (by positivity)
      _ = (n : ℝ) := by rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
  -- Step 2: deduce `1 ≤ L_T`, the asymptotic lower bound on `L_T`, and the counting budget.
  have hLT1 : 1 ≤ L_T := by
    refine Nat.div_pos ((Nat.cast_le (α := ℝ)).mp ?_) (by omega)
    push_cast
    linarith
  have hLT_ge : (n : ℝ) ^ (1 - s.η) / (8 * s.C_log) ≤ (L_T : ℝ) := by
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hdiv_ge : (n : ℝ) / (8 * (D : ℝ)) ≤ (L_T : ℝ) := by
      have hlt : n < 4 * D * (L_T + 1) := Nat.lt_mul_div_succ n (by omega)
      have h1 : (n : ℝ) ≤ 4 * (D : ℝ) * (L_T : ℝ) + 4 * (D : ℝ) :=
        by exact_mod_cast (show n ≤ 4 * D * L_T + 4 * D by linarith)
      have h4D : 4 * (D : ℝ) ≤ 4 * (D : ℝ) * (L_T : ℝ) := by
        nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hLT1]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hden : (n : ℝ) ^ (1 - s.η) / (8 * s.C_log) ≤ (n : ℝ) / (8 * (D : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (n : ℝ) ^ (1 - s.η) * (8 * (D : ℝ))
          ≤ (n : ℝ) ^ (1 - s.η) * (8 * (s.C_log * (n : ℝ) ^ s.η)) := by gcongr
        _ = ((n : ℝ) ^ (1 - s.η) * (n : ℝ) ^ s.η) * (8 * s.C_log) := by ring
        _ = (n : ℝ) * (8 * s.C_log) := by rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
    exact hden.trans hdiv_ge
  have hcount : L_T * D + k + 9 * r + 6 < n := by
    have h1 : 4 * (L_T * D) ≤ n := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_div_le n (4 * D)
    have h2N : 2 * (k + 9 * r + 6) ≤ n := by
      refine (Nat.cast_le (α := ℝ)).mp ?_
      have : (10 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr10
      push_cast
      linarith [hd.sixtySix_pow_le]
    have hn16 : 16 ≤ n := by exact_mod_cast ht.x_ge_16
    omega
  exact ⟨hLT1, hLT_ge, hcount⟩

private theorem asymp_verify_p_inv_bounds (s : AsymptoticSetup) {n : ℕ}
    (ht : s.ThresholdBounds n) (hd : s.BlockDimBounds n) : s.LiveRatioBounds n := by
  let r := ⌊(n : ℝ) ^ s.β⌋₊
  let ℓ := n / (16 * r)
  let K_live := s.C_K * r * (16 * r)
  have hxpos : (0 : ℝ) < n := by linarith [ht.x_ge_16]
  have hx1 : (1 : ℝ) ≤ n := by linarith [ht.x_ge_16]
  have hβ0 := s.hβ0
  have hr_le : (r : ℝ) ≤ (n : ℝ) ^ s.β := Nat.floor_le (Real.rpow_nonneg hxpos.le s.β)
  have hr2 : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * s.β) := by
    have hsq : ((n : ℝ) ^ s.β) ^ (2 : ℕ) = (n : ℝ) ^ (2 * s.β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      congr 1
      ring
    exact hsq ▸ pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
  have h2K_eq : ((2 * K_live : ℕ) : ℝ) = 32 * (s.C_K : ℝ) * (r : ℝ) ^ 2 := by
    simp only [K_live]
    push_cast
    ring
  have h32 : 32 * (s.C_K : ℝ) * (r : ℝ) ^ 2 ≤ 32 * (s.C_K : ℝ) * (n : ℝ) ^ (2 * s.β) :=
    mul_le_mul_of_nonneg_left hr2 (by positivity)
  have hK2 : 2 * K_live ≤ 16 * r * ℓ := by
    have h2K_le : ((2 * K_live : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 0 ≤ (s.C_K : ℝ) * (n : ℝ) ^ (2 * s.β) := by positivity
      linarith [hd.CK_mul_pow_le]
    exact_mod_cast h2K_le.trans hd.Ny_ge_half
  have h2K1_le : ((2 * K_live + 1 : ℕ) : ℝ) ≤ 33 * (s.C_K : ℝ) * (n : ℝ) ^ (2 * s.β) := by
    have h1 : (1 : ℝ) ≤ (s.C_K : ℝ) * (n : ℝ) ^ (2 * s.β) :=
      one_le_mul_of_one_le_of_one_le s.hCK1 (Real.one_le_rpow hx1 (by positivity))
    cast_linarith
  have hden66 : 0 < 66 * (s.C_K : ℝ) := by linarith [s.hCK1]
  have hp_inv_ge_full : (n : ℝ) ^ (1 - 2 * s.β) / (66 * (s.C_K : ℝ)) ≤
      ((16 * r * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hden66 (Nat.cast_pos.mpr (by omega))]
    have hnum : (n : ℝ) / 2 ≤ ((16 * r * ℓ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [hd.Ny_ge_half]
    have hmul : (n : ℝ) ^ (1 - 2 * s.β) * (n : ℝ) ^ (2 * s.β) = (n : ℝ) := by
      rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
    calc (n : ℝ) ^ (1 - 2 * s.β) * ((2 * K_live + 1 : ℕ) : ℝ)
        ≤ (n : ℝ) ^ (1 - 2 * s.β) * (33 * (s.C_K : ℝ) * (n : ℝ) ^ (2 * s.β)) := by gcongr
      _ = ((n : ℝ) ^ (1 - 2 * s.β) * (n : ℝ) ^ (2 * s.β)) / 2 * (66 * (s.C_K : ℝ)) := by ring
      _ ≤ ((16 * r * ℓ + 1 : ℕ) : ℝ) * (66 * (s.C_K : ℝ)) := by
          rw [hmul]
          gcongr
  refine ⟨hK2, hp_inv_ge_full, le_trans ?_ hp_inv_ge_full⟩
  rw [le_div_iff₀ hden66]
  have hT3 := ht.pow_θ_ge
  calc (n : ℝ) ^ s.θ * (66 * (s.C_K : ℝ)) ≤ (n : ℝ) ^ s.θ * (n : ℝ) ^ s.θ := by gcongr
    _ = (n : ℝ) ^ (1 - 2 * s.β) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        unfold AsymptoticSetup.θ
        ring

private theorem asymp_verify_L0_le_rpow (s : AsymptoticSetup) {n k ℓ L : ℕ}
    (hx16 : 16 ≤ (n : ℝ)) (hNy_le : k * ℓ ≤ n)
    (hL_lt : (L : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (5 / 2 - 3 * s.β - s.δ)) :
    ((max L 2 : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ (5 / 2 - 3 * s.β - s.δ') := by
  have hxpos : (0 : ℝ) < n := by linarith
  have hx1 : (1 : ℝ) ≤ n := by linarith
  have hβ0 := s.hβ0
  have hδ'_pos := s.hδ'_pos
  have hδ'_le_δ := s.hδ'_le_δ
  have hδ'_le := s.hδ'_le
  have hN_le : ((n + k * ℓ : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by cast_linarith
  have hN_ge1 : (1 : ℝ) ≤ ((n + k * ℓ : ℕ) : ℝ) := by
    have : 16 ≤ n := by exact_mod_cast hx16
    exact_mod_cast (show 1 ≤ n + k * ℓ by omega)
  have hF_le1 : (L : ℝ) ≤ (2 * (n : ℝ)) ^ (5 / 2 - 3 * s.β - s.δ') :=
    hL_lt.le.trans ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans
      (Real.rpow_le_rpow (by linarith) hN_le (by linarith)))
  have h2pow :
      (2 * (n : ℝ)) ^ (5 / 2 - 3 * s.β - s.δ') ≤ 8 * (n : ℝ) ^ (5 / 2 - 3 * s.β - s.δ') := by
    rw [Real.mul_rpow (by norm_num) hxpos.le]
    have h2le : (2 : ℝ) ^ (5 / 2 - 3 * s.β - s.δ') ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show 5 / 2 - 3 * s.β - s.δ' ≤ (3 : ℝ) by linarith)).trans (by norm_num)
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hxpos.le _)
  have h2_le : (2 : ℝ) ≤ 8 * (n : ℝ) ^ (5 / 2 - 3 * s.β - s.δ') := by
    linarith [Real.one_le_rpow hx1 (show 0 ≤ 5 / 2 - 3 * s.β - s.δ' by linarith)]
  simp only [Nat.cast_max, Nat.cast_ofNat]
  exact max_le (hF_le1.trans h2pow) h2_le

private theorem asymp_verify_L0_le_pow_four (s : AsymptoticSetup) {n L₀ : ℕ}
    (hx16 : 16 ≤ (n : ℝ)) (hL₀_le : (L₀ : ℝ) ≤ 8 * (n : ℝ) ^ (5 / 2 - 3 * s.β - s.δ')) :
    (L₀ : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
  have hx1 : (1 : ℝ) ≤ n := by linarith
  have h1 : (n : ℝ) ^ (5 / 2 - 3 * s.β - s.δ') ≤ (n : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [s.hβ0, s.hδ'_pos])
  have h2 : 8 * (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
    calc 8 * (n : ℝ) ^ (3 : ℝ)
        = 8 * (n : ℝ) ^ (3 : ℕ) := by norm_cast
      _ ≤ (n : ℝ) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (n : ℝ) ^ 4 := by ring
  exact hL₀_le.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2)

private theorem asymp_verify_heavy_cond (s : AsymptoticSetup) {n r M : ℕ}
    (hr10 : 10 ≤ r) (hlogx_gt1 : 1 < Real.log (n : ℝ))
    (hM_le : (M : ℝ) ≤ s.A_M * (r : ℝ) / Real.log (n : ℝ) + 2) :
    (3 / 2 : ℝ) * (1 - s.ε₀) * (M : ℝ) ≤ ((2 * (s.C_K * r * (16 * r)) : ℕ) : ℝ) := by
  have hAM_pos := s.hAM_pos
  have hAM_div := div_le_self (by positivity : 0 ≤ s.A_M * (r : ℝ)) hlogx_gt1.le
  have hrR : (10 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr10
  have hCKr : (s.C_K : ℝ) * (r : ℝ) ≤ ((2 * (s.C_K * r * (16 * r)) : ℕ) : ℝ) := by
    exact_mod_cast (show s.C_K * r ≤ 2 * (s.C_K * r * (16 * r)) by
      calc s.C_K * r = s.C_K * r * 1 := (mul_one _).symm
        _ ≤ s.C_K * r * (2 * (16 * r)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (s.C_K * r * (16 * r)) := by ring)
  have h2M : (3 / 2 : ℝ) * (1 - s.ε₀) * (M : ℝ) ≤ 2 * (M : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [s.hε₀_pos]) (Nat.cast_nonneg M)
  have h4AM := mul_le_mul_of_nonneg_right s.hCK_ge (Nat.cast_nonneg r)
  have : 0 ≤ s.A_M * (r : ℝ) := by positivity
  linarith

/-- Given the asymptotic threshold bounds on `n`, verify all numerical hypotheses of
`card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`. -/
private theorem asymp_verify_params (s : AsymptoticSetup) {n : ℕ}
    (ht : s.ThresholdBounds n)
    (r_rows : BitString (16 * ⌊(n : ℝ) ^ s.β⌋₊) → BitString n)
    (hrows : IsSmallBias ((1 / 2) ^ (7 * ⌊(n : ℝ) ^ s.β⌋₊))
      ((PMF.uniformOfFintype (BitString (16 * ⌊(n : ℝ) ^ s.β⌋₊))).map r_rows))
    (F : DMFormula (n + (16 * ⌊(n : ℝ) ^ s.β⌋₊) * (n / (16 * ⌊(n : ℝ) ^ s.β⌋₊))))
    (hF_lt : (F.leafSize : ℝ) <
      ((n + (16 * ⌊(n : ℝ) ^ s.β⌋₊) * (n / (16 * ⌊(n : ℝ) ^ s.β⌋₊)) : ℕ) : ℝ) ^
        (5 / 2 - 3 * s.β - s.δ)) :
    (#{w | F.eval w = kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ s.β⌋₊)) w} : ℝ) <
      (1 / 2 + (1 / 2 : ℝ) ^ (3 * ⌊(n : ℝ) ^ s.β⌋₊)) *
        (2 : ℝ) ^ (n + (16 * ⌊(n : ℝ) ^ s.β⌋₊) * (n / (16 * ⌊(n : ℝ) ^ s.β⌋₊))) := by
  let r := ⌊(n : ℝ) ^ s.β⌋₊
  let k := 16 * r
  let ℓ := n / k
  have hd := asymp_verify_block_dims s ht
  have hlt := asymp_verify_LT_bounds s ht hd
  have hlr := asymp_verify_p_inv_bounds s ht hd
  have hAM_pos := s.hAM_pos
  have hlogx_gt1 := hd.log_gt_one
  let M : ℕ := max 2 ⌈s.A_M * (r : ℝ) / Real.log (n : ℝ)⌉₊
  have hM_le : (M : ℝ) ≤ s.A_M * (r : ℝ) / Real.log (n : ℝ) + 2 := by
    have h1 := (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ s.A_M * (r : ℝ) / Real.log (n : ℝ))).le
    have h2 : (0 : ℝ) ≤ s.A_M * (r : ℝ) / Real.log (n : ℝ) := by positivity
    simp only [M, Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith)
  have hM_ge : 8 * (r : ℝ) / (s.ε₀ ^ 2 * (1 - 2 * s.β) * Real.log (n : ℝ)) ≤ (M : ℝ) := by
    have hge : s.A_M * (r : ℝ) / Real.log (n : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rwa [AsymptoticSetup.A_M, div_mul_eq_mul_div, div_div] at hge
  have hL₀_le := asymp_verify_L0_le_rpow s ht.x_ge_16 (Nat.mul_div_le n k) hF_lt
  have hL₀_x4 := asymp_verify_L0_le_pow_four s ht.x_ge_16 hL₀_le
  have hr10 : 10 ≤ r := hd.r_ge_10
  have hCK10 := s.hCK10
  exact card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage (by omega) (le_max_left _ _) hlr.two_K_le
    s.hε₀_pos s.hε₀_lt_half (asymp_verify_heavy_cond s hr10 hd.log_gt_one hM_le) hlt.LT_ge_one
    r_rows hrows F
    (asymp_shrink_bound s ht.x_ge_16 hr10 (le_max_left _ _) hlt.LT_ge_one
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (Nat.mul_pos (by omega) hd.ell_ge_one)
      hL₀_le hlt.LT_ge_rpow hlr.p_inv_ge_pow hlr.p_inv_ge_full hM_ge ht.pow_δ'_ge)
    (asymp_block_bound s hr10 (le_max_right _ _) ht.x_ge_16 hL₀_x4 hM_le hd.eight_log_le_r
      hd.log_k_le_r)
    hlt.count_lt

/-! ### Non-explicit adaptive-shrinkage agreement and correlation headlines -/

/-- **Non-explicit one-sided agreement upper bound for canonical De Morgan `Formula signature`**
(a non-explicit step toward [KomargodskiRaz2013]): for every `0 < β < 1 / 2` and `0 < δ`, for all
sufficiently large `n` at the sparse input lengths `N = n + k * ℓ` (`r = ⌊n ^ β⌋₊`, `k = 16 * r`,
`ℓ = n / k`), every `2 ^ (-7 * r)`-biased row map `r_rows : BitString k → BitString n` and every
De Morgan formula `F : Cslib.Circuits.Formula signature N` of leaf size
`< (N : ℝ) ^ (5 / 2 - 3 * β - δ)` agrees with `kaneWilliamsB r_rows ℓ` on strictly fewer than a
`1 / 2 + 2 ^ (-3 * r)` fraction of all uniform inputs. Neither `r_rows` nor `kaneWilliamsB` is
certified uniform or polynomial-time computable here. -/
theorem card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr
    {β δ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hδ0 : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {n r k ℓ : ℕ}, n₀ ≤ n →
      r = ⌊(n : ℝ) ^ β⌋₊ → k = 16 * r → ℓ = n / k →
      ∀ r_rows : BitString k → BitString n,
        IsSmallBias ((1 / 2) ^ (7 * r)) ((PMF.uniformOfFintype (BitString k)).map r_rows) →
      ∀ F : Cslib.Circuits.Formula signature (n + k * ℓ),
        (F.leafSize : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (5 / 2 - 3 * β - δ) →
        (#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) <
          (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + k * ℓ) := by
  let s : AsymptoticSetup := ⟨β, δ, hβ0, hβhalf, hδ0⟩
  refine ⟨s.threshold, fun {n r k ℓ} hn₀ hr hk hℓ r_rows hrows F hF_lt => ?_⟩
  subst hr hk hℓ
  have hN := asymp_verify_params s (s.thresholdBounds_of_le hn₀) r_rows hrows
    (DMFormula.ofFormula F)
    (lt_of_le_of_lt (Nat.cast_le.mpr (DMFormula.leafSize_ofFormula_le F)) hF_lt)
  have heq :
      Finset.univ.filter (fun w =>
        F.eval interpretation w = kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ β⌋₊)) w) =
      Finset.univ.filter (fun w =>
        (DMFormula.ofFormula F).eval w = kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ β⌋₊)) w) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, DMFormula.eval_ofFormula]
  rw [heq]
  exact hN

/-- **Two-sided non-explicit correlation upper bound for canonical De Morgan `Formula signature`**
(a non-explicit step toward [KomargodskiRaz2013]): applying
`card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr` to both `F` and `F.not` (which preserves
`leafSize`) shows that for every `0 < β < 1 / 2` and `0 < δ`, for all sufficiently large `n` at
the sparse input lengths `N = n + k * ℓ` (`r = ⌊n ^ β⌋₊`, `k = 16 * r`, `ℓ = n / k`), every
`2 ^ (-7 * r)`-biased row map `r_rows : BitString k → BitString n`, and every
`F : Cslib.Circuits.Formula signature N` of leaf size `< (N : ℝ) ^ (5 / 2 - 3 * β - δ)`, the
uniform agreement fraction satisfies
`|(#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) / 2 ^ N - 1 / 2| < 2 ^ (-3 * r)`.
Neither `r_rows` nor `kaneWilliamsB` is certified uniform or polynomial-time computable here. -/
theorem abs_agree_kaneWilliamsB_sub_half_lt_of_leafSize_lt_exp_corr
    {β δ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hδ0 : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {n r k ℓ : ℕ}, n₀ ≤ n →
      r = ⌊(n : ℝ) ^ β⌋₊ → k = 16 * r → ℓ = n / k →
      ∀ r_rows : BitString k → BitString n,
        IsSmallBias ((1 / 2) ^ (7 * r)) ((PMF.uniformOfFintype (BitString k)).map r_rows) →
      ∀ F : Cslib.Circuits.Formula signature (n + k * ℓ),
        (F.leafSize : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (5 / 2 - 3 * β - δ) →
        |(#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) /
            (2 : ℝ) ^ (n + k * ℓ) - 1 / 2| <
          (1 / 2 : ℝ) ^ (3 * r) := by
  obtain ⟨n₀, hn₀⟩ := card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr hβ0 hβhalf hδ0
  refine ⟨n₀, fun {n r k ℓ} hn hr hk hℓ r_rows hrows F hF_lt => ?_⟩
  have hpos := hn₀ hn hr hk hℓ r_rows hrows F hF_lt
  have hneg := hn₀ hn hr hk hℓ r_rows hrows F.not (by simpa only [Formula.leafSize_not] using hF_lt)
  have hnot_eq :
      Finset.univ.filter (fun w => F.not.eval interpretation w = kaneWilliamsB r_rows ℓ w) =
      Finset.univ.filter (fun w => ¬ F.eval interpretation w = kaneWilliamsB r_rows ℓ w) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rw [Formula.eval_not]
    cases F.eval interpretation w <;> cases kaneWilliamsB r_rows ℓ w <;> decide
  have hsum :
      (#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) +
        (#{w | F.not.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) =
      (2 : ℝ) ^ (n + k * ℓ) := by
    rw [hnot_eq]
    exact_mod_cast (card_filter_add_card_filter_not
      (s := (univ : Finset (BitString (n + k * ℓ))))
      (fun w => F.eval interpretation w = kaneWilliamsB r_rows ℓ w)).trans (by simp)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + k * ℓ) := by positivity
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2pos]
    linarith
  · rw [sub_lt_iff_lt_add', div_lt_iff₀ h2pos]
    linarith

/-- **Existentially instantiated non-explicit one-sided agreement upper bound for canonical De
Morgan `Formula signature`** (a non-explicit step toward [KomargodskiRaz2013]): combines
`card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr` and `exists_isSmallBias_kaneWilliamsRows`
([AlonGoldreichHastadPeralta1992]) to witness a `2 ^ (-7 * r)`-biased row map `r_rows` at the
sparse input lengths `N = n + k * ℓ` (`r = ⌊n ^ β⌋₊`, `k = 16 * r`, `ℓ = n / k`) for all
sufficiently large `n`. Neither `r_rows` nor `kaneWilliamsB` is certified uniform or
polynomial-time computable here. -/
theorem exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr
    {β δ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hδ0 : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {n r k ℓ : ℕ}, n₀ ≤ n →
      r = ⌊(n : ℝ) ^ β⌋₊ → k = 16 * r → ℓ = n / k →
      ∃ r_rows : BitString k → BitString n,
        IsSmallBias ((1 / 2) ^ (7 * r)) ((PMF.uniformOfFintype (BitString k)).map r_rows) ∧
        ∀ F : Cslib.Circuits.Formula signature (n + k * ℓ),
          (F.leafSize : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (5 / 2 - 3 * β - δ) →
          (#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) <
            (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + k * ℓ) := by
  obtain ⟨n₁, hn₁⟩ := card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr hβ0 hβhalf hδ0
  let B : ℝ := max (max 2 ((2 : ℝ) ^ β⁻¹)) ((8 / β) ^ (β / 2)⁻¹)
  refine ⟨max n₁ ⌈B⌉₊, fun {n r k ℓ} hn hr hk hℓ => ?_⟩
  subst hr hk hℓ
  have hn_n1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn_B : B ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hx2 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hn_B)
  have hxpos : (0 : ℝ) < n := by linarith
  have h2β : (2 : ℝ) ≤ (n : ℝ) ^ β :=
    le_rpow_of_rpow_inv_le hβ0 (by norm_num)
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn_B))
  have h8β : 8 / β ≤ (n : ℝ) ^ (β / 2) :=
    le_rpow_of_rpow_inv_le (by positivity) (by positivity) ((le_max_right _ _).trans hn_B)
  have hr1 : 1 ≤ ⌊(n : ℝ) ^ β⌋₊ :=
    Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) ^ β by linarith))
  have hn_2r : n ≤ 2 ^ ⌊(n : ℝ) ^ β⌋₊ := by
    have h4log : 4 * Real.log (n : ℝ) ≤ (n : ℝ) ^ β :=
      mul_log_le_rpow_of_le_half_rpow (by norm_num) hβ0 hxpos (by
        have h8 : 2 * (4 : ℝ) / β = 8 / β := by ring
        rw [h8]
        exact h8β)
    have hr_ge : (n : ℝ) ^ β / 2 ≤ (⌊(n : ℝ) ^ β⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ β)]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : Real.log (n : ℝ) ≤ (⌊(n : ℝ) ^ β⌋₊ : ℝ) * Real.log 2 := by nlinarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hxpos, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
    exact_mod_cast hexp
  obtain ⟨r_rows, hrows⟩ := exists_isSmallBias_kaneWilliamsRows hr1 hn_2r
  exact ⟨r_rows, hrows, hn₁ hn_n1 rfl rfl rfl r_rows hrows⟩

end Cslib.Circuits.Boolean
