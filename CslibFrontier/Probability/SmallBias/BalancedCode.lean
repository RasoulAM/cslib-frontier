/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SmallBias.Code
import CslibFrontier.Probability.SmallBias.ShiftMixing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Amplifying the bias bound from a balanced code

We correct two conventions in Exercise 2.15 of [GuruswamiRudraSudan2025]. The sample
space uses uniform seeds instead of a set. Different seeds can give the same output. Only
nonempty parities are tested, since the empty parity has bias one.
-/

public section

namespace Cslib.BitString

open Cslib.Probability

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Nonempty σ]

/-- Use the columns of a linear encoder as a sample space. -/
theorem exists_smallBias_of_balanced (C : (ι → Bool) →ₗ[Bool] σ → Bool)
    (hi : Function.Injective C) {δ : ℝ}
    (h : ∀ w ∈ LinearMap.range C, w ≠ 0 →
      (1 - δ) * Fintype.card σ / 2 ≤ hammingNorm w ∧
        (hammingNorm w : ℝ) ≤ (1 + δ) * Fintype.card σ / 2) :
    ∃ G : σ → ι → Bool, IsSmallBias δ ((PMF.uniformOfFintype σ).map G) := by
  refine ⟨fun s i => C (Pi.single i true) s, ?_⟩
  rw [isSmallBias_map_iff_hammingDist_sampleCode, sampleCode_ofCode]
  intro u v hn
  rw [hammingDist_eq_hammingNorm]
  exact h _ ((LinearMap.range C).add_mem
    ((LinearMap.range C).neg_mem (LinearMap.mem_range_self _ u))
    (LinearMap.mem_range_self _ v)) (neg_add_eq_zero.not.mpr (hi.ne hn))

/-- Taking this many independent columns gives an explicit seed count of
`|σ| ^ ⌈log(1/ε) / log(1/(2γ))⌉` for each fixed imbalance `0 < γ < 1/2`. -/
theorem exists_smallBias_of_weight_interval (C : (ι → Bool) →ₗ[Bool] σ → Bool)
    (hi : Function.Injective C) {γ ε : ℝ} (hg : 0 < γ) (hg' : γ < 1 / 2) (he : 0 < ε)
    (h : ∀ w ∈ LinearMap.range C, w ≠ 0 →
      (1 / 2 - γ) * Fintype.card σ ≤ hammingNorm w ∧
        (hammingNorm w : ℝ) ≤ (1 / 2 + γ) * Fintype.card σ) :
    ∃ G : (Fin ⌈Real.log (1 / ε) / Real.log (1 / (2 * γ))⌉₊ → σ) → ι → Bool,
      IsSmallBias ε ((PMF.uniformOfFintype _).map G) := by
  obtain ⟨g, hb⟩ := exists_smallBias_of_balanced C hi (δ := 2 * γ) (by
    intro w hw hn
    obtain ⟨hl, hu⟩ := h w hw hn
    constructor <;> linarith)
  let d := ⌈Real.log (1 / ε) / Real.log (1 / (2 * γ))⌉₊
  have hp : 0 < 2 * γ := by positivity
  have hlog : 0 < Real.log (1 / (2 * γ)) :=
    Real.log_pos ((one_lt_div hp).mpr (by linarith))
  have hle : (2 * γ) ^ d ≤ ε := by
    have hd : Real.log (1 / ε) ≤ d * Real.log (1 / (2 * γ)) :=
      (div_le_iff₀ hlog).mp (Nat.le_ceil _)
    rw [Real.log_div one_ne_zero he.ne', Real.log_div one_ne_zero hp.ne', Real.log_one] at hd
    rw [← Real.log_le_log_iff (pow_pos hp _) he, Real.log_pow]
    linarith
  have hb' := isSmallBias_xorDist (d := d) (ε := fun _ => 2 * γ) (fun _ => hb)
  rw [← map_sum_uniformOfFintype_eq_xorDist (fun _ : Fin d => g),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb'
  exact ⟨_, fun S hs => (hb' S hs).trans hle⟩

end Cslib.BitString
