/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Streaming.GapHammingLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Client tests for `CslibFrontier.Computability.Streaming.GapHammingLowerBound`

Strict-`module` concrete parameter witnesses exercising every public declaration in
`CslibFrontier.Computability.Streaming.GapHammingLowerBound`: one-way `INDEX`, `GHD_N`, exact
and approximate `GHD_N → F_k` reductions, the small-universe `Ω(M)` regime, and the `Ω(ε⁻²)`
lower bounds for `F₀` and `F₂`.
-/

namespace CslibFrontierTests.Streaming.GapHammingLowerBound

open Cslib.Streaming

/-- Concrete finite `INDEX` witness: the identity encoder/decoder on `4` bits has zero mismatch
and satisfies `oneWay_index_lower_bound_exp` at `η = 1 / 4`. -/
example : (2 : ℝ) * (1 / 4) * Real.exp (2 * (1 / 4 : ℝ) ^ 2 * 4) ≤ (2 : ℝ) ^ 4 :=
  oneWay_index_lower_bound_exp (ℓ := 4) (b := 4) (η := 1 / 4) (by norm_num) (by norm_num) id id
    (by simp; norm_num)

/-- Concrete `INDEX` lower bound: zero-error encoding (`η = 1 / 4`) on `ℓ = 16` bits satisfies
`(1 / 2) * exp 2 ≤ 2 ^ b`, forcing `b ≥ 2`. -/
example {b : ℕ} (enc : Cslib.BitString 16 → Cslib.BitString b)
    (dec : Cslib.BitString b → Cslib.BitString 16)
    (herr : (∑ x : Cslib.BitString 16, (hammingDist x (dec (enc x)) : ℝ)) ≤
      (1 / 2 - 2 * (1 / 4 : ℝ)) * 16 * 2 ^ 16) :
    2 ≤ b := by
  have h := oneWay_index_lower_bound_exp (η := 1 / 4) (by norm_num) (by norm_num) enc dec herr
  have hsimp : 2 * (1 / 4 : ℝ) ^ 2 * (16 : ℕ) = 2 := by norm_num
  rw [hsimp] at h
  have he2 : (5 : ℝ) ≤ Real.exp 2 := by
    have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  have hpow : (2 : ℝ) < (2 : ℝ) ^ b := by linarith
  by_contra hb
  have hb1 : b ≤ 1 := by omega
  have hle : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hb1
  norm_num at hle
  linarith

/-- Send the input and compare the distance to an integer separating the promises. -/
private theorem sendInput {N k : ℕ} {g : ℝ}
    (hnear : (N : ℝ) / 2 - g < (k : ℝ) + 1) (hfar : (k : ℝ) < (N : ℝ) / 2 + g) :
    SolvesOneWayGapHamming (N := N) (b := N)
      (PMF.pure (id, fun u v => decide (hammingDist u v ≤ k))) g 0 := by
  constructor <;> intro u v h <;> rw [PMF.toOuterMeasure_pure_apply]
  · have hlt : hammingDist u v < k + 1 := by exact_mod_cast h.trans_lt hnear
    have hnot : ¬ k < hammingDist u v := by omega
    simp [hnot]
  · have hgt : k < hammingDist u v := by exact_mod_cast hfar.trans_le h
    have hnot : ¬ hammingDist u v ≤ k := by omega
    simp [hnot]

/-- Sending the full two-bit input solves `GHD_2` with gap `1 / 2` and error zero. -/
example :
    SolvesOneWayGapHamming (N := 2) (b := 2)
      (PMF.pure (id, fun u v => decide (hammingDist u v ≤ 1))) (1 / 2) 0 :=
  sendInput (k := 1) (by norm_num) (by norm_num)

/-- At odd length the zero-gap promises are disjoint. This solver witnesses the exact
parameters of the lower bound below, including distances 500 and 501. -/
example :
    SolvesOneWayGapHamming (N := 1001) (b := 1001)
      (PMF.pure (id, fun u v => decide (hammingDist u v ≤ 500))) 0 0 :=
  sendInput (k := 500) (by norm_num) (by norm_num)

/-- The parametric bound with 25 INDEX coordinates rules out a zero-bit message. -/
example {b : ℕ}
    (μ : PMF ((Cslib.BitString 1001 → Cslib.BitString b) ×
      (Cslib.BitString b → Cslib.BitString 1001 → Bool)))
    (hμ : SolvesOneWayGapHamming μ 0 0) : 1 ≤ b := by
  have hval : -2 * ((1001 : ℕ) / (2 * Real.sqrt (2 * (2 * ((12 : ℕ) : ℝ) + 1))) - 0) ^ 2 /
      (1001 : ℕ) = -((1001 : ℝ) / 100) := by
    rw [sub_zero, div_pow, mul_pow, Real.sq_sqrt] <;> norm_num
  have htail : Real.exp (-((1001 : ℝ) / 100)) ≤ 1 / 10 := by
    rw [Real.exp_neg]
    have he : (10 : ℝ) ≤ Real.exp (1001 / 100) := by
      linarith [Real.add_one_le_exp ((1001 : ℝ) / 100)]
    exact (inv_anti₀ (by norm_num) he).trans_eq (by norm_num)
  have h := oneWay_gapHamming_lower_bound (N := 1001) (r := 12) (g := 0) (δ := 0)
    (τ := 1 / 10) (η := 1 / 5) (by decide) (by norm_num) (by norm_num) (by positivity)
    (by rw [hval]; exact htail) μ hμ
  by_contra hb
  have hb0 : b = 0 := by omega
  rw [hb0, pow_zero] at h
  norm_num at h
  linarith [Real.add_one_le_exp (2 : ℝ)]

/-- Concrete `GHD_N` witness: solving `GHD_{100000}` with gap `√100000` and error `1 / 3`
requires `b ≥ 12` bits. -/
example {b : ℕ}
    (μ : PMF ((Cslib.BitString 100000 → Cslib.BitString b) ×
      (Cslib.BitString b → Cslib.BitString 100000 → Bool)))
    (hμ : SolvesOneWayGapHamming μ (Real.sqrt 100000) (1 / 3)) :
    12 ≤ b := by
  have h := oneWay_gapHamming_lower_bound_one_third μ hμ
  omega

/-- Concrete exact-algorithm (`ε = 0`) witness exercising
`solvesOneWayGapHamming_of_solves_freqMoment` directly for exact `F₀` streaming. -/
example {σ : Type*} {N b : ℕ} (μ : Randomized σ (Fin N × Bool) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - freqMoment 0 s| ≤ (0 : ℝ) * freqMoment 0 s) (2 * N))
    (hspace : μ.SpaceLE N b) :
    ∃ ν : PMF ((Cslib.BitString N → Cslib.BitString b) ×
        (Cslib.BitString b → Cslib.BitString N → Bool)),
      SolvesOneWayGapHamming ν 1 (1 / 3) :=
  solvesOneWayGapHamming_of_solves_freqMoment (k := 0) (ε := 0) (g := 1) (by decide) le_rfl
    (by norm_num) (by norm_num) μ hμ hspace

/-- Concrete small-universe (`Ω(M)`) witness exercising `le_of_approx_freqMoment_fin_one_third`
where `M = 200000 < 1 / (5 * ε²)` (`ε = 1 / 10000`, `N = 100000`): forces `b ≥ 12`. -/
example {σ : Type*} {b : ℕ} (μ : Randomized σ (Fin 200000) ℝ)
    (hμ : μ.Solves (1 / 3)
      (fun s ans => |ans - freqMoment 3 s| ≤ (1 / 10000 : ℝ) * freqMoment 3 s) 200000)
    (hspace : μ.SpaceLE 100000 b) :
    12 ≤ b := by
  have h := le_of_approx_freqMoment_fin_one_third (M := 200000) (N := 100000) (k := 3)
    (ε := 1 / 10000) (by decide) (by norm_num) (by decide) (by norm_num) μ hμ hspace
  omega

/-- Concrete `F₀` witness: `(1 ± 1/1000)`-approximating distinct elements over `Fin 200000` with
error `1 / 3` requires `b ≥ 12` bits of memory. -/
example {σ : Type*} {b : ℕ} (μ : Randomized σ (Fin 200000) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - s.toFinset.card| ≤ (1 / 1000 : ℝ) * s.toFinset.card)
      200000)
    (hspace : μ.SpaceLE 100000 b) :
    12 ≤ b := by
  have h := inv_sq_le_of_approx_distinctElements_one_third (ε := 1 / 1000)
    (by norm_num) (by norm_num) μ hμ hspace
  have hb : (11 : ℝ) < b := by linarith
  exact_mod_cast hb

/-- Concrete `F₂` witness: `(1 ± 1/1000)`-approximating the second frequency moment over
`Fin 200000` with error `1 / 3` requires `b ≥ 12` bits of memory. -/
example {σ : Type*} {b : ℕ} (μ : Randomized σ (Fin 200000) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - freqMoment 2 s| ≤ (1 / 1000 : ℝ) * freqMoment 2 s)
      200000)
    (hspace : μ.SpaceLE 100000 b) :
    12 ≤ b := by
  have h := inv_sq_le_of_approx_freqMoment_one_third (k := 2) (by decide) (ε := 1 / 1000)
    (by norm_num) (by norm_num) μ hμ hspace
  have hb : (11 : ℝ) < b := by linarith
  exact_mod_cast hb

/-- Concrete large-`ε` (`ε = 1 > 1 / 2`) witness with no abstract hypotheses: the constant-zero
algorithm on `Unit` state solves `(1 ± 1)`-distinct-elements over `Fin 1` in `0` bits, exercising
`inv_sq_le_of_approx_distinctElements_one_third` without any upper bound on `ε`. -/
example : (1 : ℝ) / (10 * (1 : ℝ) ^ 2) ≤ 7056 * (0 : ℕ) + 21313 := by
  let A : Algorithm Unit (Fin 1) ℝ := ⟨(), fun _ _ => (), fun _ => 0⟩
  have hsol : Randomized.Solves (PMF.pure A) (1 / 3)
      (fun s ans => |ans - s.toFinset.card| ≤ (1 : ℝ) * s.toFinset.card) 1 :=
    (Randomized.solves_pure A fun s _ => by simp [A, Algorithm.run]).mono (by norm_num) le_rfl
  have hsp : Randomized.SpaceLE (PMF.pure A) (1 / 2) 0 :=
    Randomized.spaceLE_pure ⟨fun _ => Fin.elim0, fun _ _ _ _ _ => rfl⟩
  exact inv_sq_le_of_approx_distinctElements_one_third (ε := 1) (by norm_num) (by norm_num)
    (PMF.pure A) hsol hsp

end CslibFrontierTests.Streaming.GapHammingLowerBound
