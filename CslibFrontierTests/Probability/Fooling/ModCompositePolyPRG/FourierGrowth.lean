/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth

/-!
# Tests for Fourier growth bounds for low-degree modular polynomials

Concrete evaluations of `truncMod`, `twoPointMap`, `freqSupp`, `zmodChi_two_eq_chi`,
`modLowDegree`, `levelOneNorm_domain_reduction`, `levelOneNorm_modLowDegree_le` (including the
composite `r > m.minFac` case `m = 6, r = 3`), and `levelOneNorm_bool_lowDegree_le` on composite
modulus `6`.
-/

namespace CslibFrontierTests.Probability.Fooling.ModCompositePolyPRG.FourierGrowth

open Cslib.Probability.ModCompositePolyPRG Cslib.Fourier Finset
open Cslib.BitString hiding fourierCoeff

/-- Concrete `truncMod 5 3` boundary checks: values `< 3` embed faithfully, values `≥ 3` map to
`0`. -/
example :
    truncMod 5 3 (0 : ZMod 5) = 0 ∧
      truncMod 5 3 (2 : ZMod 5) = 2 ∧
      truncMod 5 3 (3 : ZMod 5) = 0 ∧
      truncMod 5 3 (4 : ZMod 5) = 0 := by
  decide

/-- Concrete `twoPointMap` checks: `0` maps to `a` and every nonzero input maps to `b`. -/
example :
    twoPointMap (1 : ZMod 3) (2 : ZMod 3) (0 : ZMod 2) = 1 ∧
      twoPointMap (1 : ZMod 3) (2 : ZMod 3) (1 : ZMod 2) = 2 ∧
      twoPointMap (0 : ZMod 6) (5 : ZMod 6) (2 : ZMod 3) = 5 := by
  decide

/-- Concrete `freqSupp` check on `Fin 3 → ZMod 3`. -/
example : freqSupp ![(1 : ZMod 3), 0, 2] = {0, 2} := by
  decide

/-- Concrete `zmodChi_two_eq_chi` evaluation: for `S = {0}` and `x = ![true, false]`,
`zmodPiChar ![1, 0] (toZModSpace (Fin 2) x) = -1`. -/
example :
    zmodPiChar (fun i : Fin 2 => if i ∈ ({0} : Finset (Fin 2)) then (1 : ZMod 2) else 0)
      (toZModSpace (Fin 2) ![true, false]) = -1 := by
  rw [zmodChi_two_eq_chi]
  simp [chi]

/-- Concrete composite-modulus (`m = 6`, `r = 2`, `d = 1`, `k = 1`) instantiation of
`levelOneNorm_modLowDegree_le` on the linear polynomial `P(x) = liftMod 2 6 (x 0)`. -/
example :
    levelL1 (fun x : Fin 2 → ZMod 2 => ZMod.stdAddChar (liftMod 2 6 (x 0))) 1 ≤
      ((2 : ℝ) - 1) / 6 * (2 : ℝ) ^ 36 := by
  have : Fact (1 < 6) := ⟨by decide⟩
  have hmem : (fun x : Fin 2 → ZMod 2 => liftMod 2 6 (x 0)) ∈ modLowDegree 2 6 (Fin 2) 1 := by
    rw [mem_modLowDegree_iff]
    exact ⟨MvPolynomial.X 0, (MvPolynomial.totalDegree_X (R := ZMod 6) 0).le, fun x => by simp⟩
  have h := levelOneNorm_modLowDegree_le (m := 6) (r := 2) hmem 1
  simpa using h

/-- Concrete composite-modulus `r > m.minFac` (`m = 6`, `r = 3`, `d = 1`, `k = 1`) instantiation of
`levelOneNorm_modLowDegree_le` on `P(x) = liftMod 3 6 (x 0)`. -/
example :
    levelL1 (fun x : Fin 2 → ZMod 3 => ZMod.stdAddChar (liftMod 3 6 (x 0))) 1 ≤
      ((3 : ℝ) - 1) / 6 * (2 : ℝ) ^ 36 := by
  have : Fact (1 < 6) := ⟨by decide⟩
  have hmem : (fun x : Fin 2 → ZMod 3 => liftMod 3 6 (x 0)) ∈ modLowDegree 3 6 (Fin 2) 1 := by
    rw [mem_modLowDegree_iff]
    exact ⟨MvPolynomial.X 0, (MvPolynomial.totalDegree_X (R := ZMod 6) 0).le, fun x => by simp⟩
  have h := levelOneNorm_modLowDegree_le (m := 6) (r := 3) hmem 1
  simpa using h

/-- Concrete `levelOneNorm_domain_reduction` check with `r > m.minFac` (`m = 6`, `p = 2`, `r = 3`,
`d = 1`, `k = 1`), yielding the exact Lemma 3.2 factor `2 * (3 - 1) / (2 - 1) = 4`. -/
example (M : ℝ)
    (hupper : ∀ Q ∈ modLowDegree 2 6 (Fin 2) 1,
      levelL1 (fun u => ZMod.stdAddChar (Q u)) 1 ≤ M) :
    levelL1 (fun x : Fin 2 → ZMod 3 => ZMod.stdAddChar (liftMod 3 6 (x 0))) 1 ≤
      (2 * ((3 : ℝ) - 1) / (2 - 1)) * M := by
  have : Fact (1 < 6) := ⟨by decide⟩
  have hmem : (fun x : Fin 2 → ZMod 3 => liftMod 3 6 (x 0)) ∈ modLowDegree 3 6 (Fin 2) 1 := by
    rw [mem_modLowDegree_iff]
    exact ⟨MvPolynomial.X 0, (MvPolynomial.totalDegree_X (R := ZMod 6) 0).le, fun x => by simp⟩
  have h := levelOneNorm_domain_reduction (m := 6) (p := 2) (r := 3) (d := 1) (k := 1)
    le_rfl (by decide) hupper hmem
  simpa using h

/-- Concrete composite-modulus (`m = 6`, `d = 1`, `k = 1`) Boolean-cube Fourier growth bound via
`levelOneNorm_bool_lowDegree_le` on the degree-1 mod-6 function `x ↦ if x 0 then 1 else 0`. -/
example :
    ∑ S : Finset (Fin 2) with #S = 1,
      ‖((2 : ℂ) ^ Fintype.card (Fin 2))⁻¹ *
        ∑ x : Fin 2 → Bool,
          ZMod.stdAddChar (if x 0 then (1 : ZMod 6) else 0) * chi ℂ S x‖ ≤
      (2 : ℝ) ^ 36 / 6 := by
  have : Fact (1 < 6) := ⟨by decide⟩
  have hmem : (fun x : Fin 2 → Bool => if x 0 then (1 : ZMod 6) else 0) ∈
      lowDegree (ZMod 6) (Fin 2) 1 := by
    rw [mem_lowDegree_iff_comp_mem_modLowDegree, mem_modLowDegree_iff]
    refine ⟨MvPolynomial.X 0, (MvPolynomial.totalDegree_X (R := ZMod 6) 0).le, fun y => ?_⟩
    simp only [MvPolynomial.aeval_X, liftMod]
    change ((y 0).val : ZMod 6) = if bitEquiv (y 0) = true then 1 else 0
    generalize y 0 = a
    fin_cases a <;> decide
  have h := levelOneNorm_bool_lowDegree_le (m := 6) hmem 1
  simpa using h

end CslibFrontierTests.Probability.Fooling.ModCompositePolyPRG.FourierGrowth
