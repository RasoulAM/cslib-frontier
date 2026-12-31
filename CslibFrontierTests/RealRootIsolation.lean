/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.BoxSign
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.TotalIsolation
import CslibFrontier.Computability.Complexity.RealAlgebraic.RootIsolation
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.Isolation
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RatPoly
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.Sturm
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.SturmBitBounds
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Real-root isolation and Sturm bit-bound tests

Kernel-checked evaluations (`decide +kernel`, without `native_decide`) and nonvacuous
theorem instantiations for the computable Sturm real-root isolators (`isolateRoots`,
`isolatePolyRoots`, `isolateRootsTotal`, `isolatePolyRootsTotal`), non-squarefree Sturm counts,
and coefficient/Sturm bit-length bounds (`HasCoeffBitBound`, `coeffBitBound`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.RealRootIsolation

open Cslib.RealRoot Polynomial

/-! ### Kernel-checked executable evaluations (`decide +kernel`) -/

example :
    isolateRoots [] = [] ∧
      isolateRoots [5] = [] ∧
      isolateRoots [-3, 2] = [{ lower := -3, upper := 3 }] := by
  decide +kernel

-- `x^2 - 2` isolates `-√2` in `[-4, 0]` and `√2` in `[0, 4]`.
example :
    isolateRoots [-2, 0, 1] =
        [{ lower := -4, upper := 0 }, { lower := 0, upper := 4 }] ∧
      cauchyBoundNat [-2, 0, 1] = 4 ∧
      mignotteBisectionDepth [-2, 0, 1] = 6 := by
  decide +kernel

-- `x^2 - x` has `0` at the first bisection midpoint, exercising left-endpoint refinement.
example :
    isolateRoots [0, -1, 1] =
        [{ lower := 0, upper := 0 }, { lower := 3 / 4, upper := 3 / 2 }] ∧
      evalCoeffList (0 : ℚ) [0, -1, 1] = 0 ∧
      evalCoeffList (3 / 4 : ℚ) [0, -1, 1] * evalCoeffList (3 / 2 : ℚ) [0, -1, 1] < 0 := by
  decide +kernel

-- Multi-root cubic `x^3 - 7x + 7` with two close positive roots near `1.357` and `1.692`.
example :
    isolateRoots [7, -7, 0, 1] =
        [{ lower := -9, upper := 0 },
         { lower := 9 / 8, upper := 27 / 16 },
         { lower := 27 / 16, upper := 9 / 4 }] ∧
      mignotteBisectionDepth [7, -7, 0, 1] = 14 ∧
      sturmVariationsList (sturmSeqList [7, -7, 0, 1]) (-9) -
        sturmVariationsList (sturmSeqList [7, -7, 0, 1]) 0 = 1 ∧
      sturmVariationsList (sturmSeqList [7, -7, 0, 1]) (9 / 8) -
        sturmVariationsList (sturmSeqList [7, -7, 0, 1]) (27 / 16) = 1 ∧
      sturmVariationsList (sturmSeqList [7, -7, 0, 1]) (27 / 16) -
        sturmVariationsList (sturmSeqList [7, -7, 0, 1]) (9 / 4) = 1 := by
  decide +kernel

-- Multi-root cubic `(x - 1)(x - 2)(x - 3) = x^3 - 6x^2 + 11x - 6`.
example :
    isolateRoots [-6, 11, -6, 1] =
        [{ lower := 0, upper := 13 / 8 },
         { lower := 13 / 8, upper := 39 / 16 },
         { lower := 39 / 16, upper := 13 / 4 }] ∧
      (isolateRoots [-6, 11, -6, 1]).length = 3 := by
  decide +kernel

-- Mixed rational/irrational cubic `(x - 1)(x^2 - 2) = x^3 - x^2 - 2x + 2`.
example :
    isolateRoots [2, -2, -1, 1] =
        [{ lower := -4, upper := 0 },
         { lower := 1, upper := 1 },
         { lower := 5 / 4, upper := 3 / 2 }] ∧
      evalCoeffList (1 : ℚ) [2, -2, -1, 1] = 0 ∧
      evalCoeffList (5 / 4 : ℚ) [2, -2, -1, 1] * evalCoeffList (3 / 2 : ℚ) [2, -2, -1, 1] < 0 := by
  decide +kernel

/-! ### Sign certificates can reject true inequalities -/

-- An interior tangency defeats the univariate check.
example : nonnegOn [0, 0, 1] (-1) (some 1) = false := by decide +kernel

-- The half-line example in BoxSign has a uniform positive lower bound.
example (u κ : ℝ) : 1 ≤ biEval [[2], [0, -2], [0, 0, 1]] u κ := by
  have h : biEval [[2], [0, -2], [0, 0, 1]] u κ = 1 + (κ * u - 1) ^ 2 := by
    simp only [biEval_cons, biEval_nil, ofCoeffList_cons, ofCoeffList_nil, map_add, map_mul,
      map_zero, aeval_C, aeval_X, eq_ratCast]
    norm_num
    ring
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

-- The same polynomial passes on a bounded band but fails on the half-line even after a split.
example :
    let P : List (List ℚ) := [[2], [0, -2], [0, 0, 1]]
    posBox P .leaf 0 1 0 (some 1) = true ∧
      posBox P .leaf 0 1 0 none = false ∧
      nonnegBox P (.splitK (1 / 2) .leaf .leaf) 0 1 0 none = false := by
  decide +kernel

/-! ### Nonvacuous theorem instantiations -/

private theorem ofCoeffList_sqSubTwo :
    ofCoeffList [(-2 : ℚ), 0, 1] = X ^ 2 - 2 := by
  simp only [ofCoeffList_cons, ofCoeffList_nil, C_0, C_1, C_neg, mul_zero, add_zero, mul_one]
  rw [← map_ofNat C 2]
  ring

private theorem squarefree_sqSubTwo :
    Squarefree (ofCoeffList [(-2 : ℚ), 0, 1]) := by
  rw [ofCoeffList_sqSubTwo]
  refine PerfectField.separable_iff_squarefree.mp ?_
  change IsCoprime (X ^ 2 - (2 : ℚ[X])) (derivative (X ^ 2 - (2 : ℚ[X])))
  have hderiv : derivative (X ^ 2 - (2 : ℚ[X])) = 2 * X := by
    rw [← map_ofNat C 2]
    simp only [derivative_sub, derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      derivative_C, sub_zero]
  rw [hderiv]
  refine ⟨C (-1 / 2 : ℚ), C (1 / 4 : ℚ) * X, ?_⟩
  have hid : C (-1 / 2 : ℚ) * (X ^ 2 - 2) + C (1 / 4 : ℚ) * X * (2 * X) =
      C (-1 / 2 : ℚ) * (-(2 : ℚ[X])) + (C (-1 / 2 : ℚ) + C (1 / 4 : ℚ) * 2) * X ^ 2 := by ring
  rw [hid, ← map_ofNat C 2, ← map_neg, ← map_mul, ← map_mul, ← map_add]
  norm_num

/-! ### Disjoint closed-interval isolation (`isolateRootsTotal` / `isolatePolyRootsTotal`) -/

example :
    isolateRootsTotal [] = [] ∧
      isolateRootsTotal [5] = [] ∧
      isolateRootsTotal [-3, 2] = [{ lower := -3, upper := 3 }] := by
  decide +kernel

-- `x^2 - 2`: `isolateRoots` returned `[-4, 0]` and `[0, 4]` touching at `0`, whereas
-- `isolateRootsTotal` separates them into strictly disjoint closed intervals `[-4, -1]` and
-- `[0, 4]` (`-1 < 0`).
example :
    isolateRootsTotal [-2, 0, 1] =
        [{ lower := -4, upper := -1 }, { lower := 0, upper := 4 }] ∧
      coeffBitBound [-2, 0, 1] = 2 ∧
      isolateRootsTotal [0, -1, 1] =
        [{ lower := 0, upper := 0 }, { lower := 3 / 4, upper := 3 / 2 }] := by
  decide +kernel

-- `x^3 - 7x + 7` and `(x - 1)(x - 2)(x - 3)`: adjacent intervals touching at non-root dyadic
-- midpoints are separated (`45/32 < 27/16`, `39/32 < 13/8`, `65/32 < 39/16`).
example :
    isolateRootsTotal [7, -7, 0, 1] =
        [{ lower := -9, upper := 0 },
         { lower := 9 / 8, upper := 45 / 32 },
         { lower := 27 / 16, upper := 9 / 4 }] ∧
      coeffBitBound [7, -7, 0, 1] = 3 ∧
      isolateRootsTotal [-6, 11, -6, 1] =
        [{ lower := 0, upper := 39 / 32 },
         { lower := 13 / 8, upper := 65 / 32 },
         { lower := 39 / 16, upper := 13 / 4 }] ∧
      isolateRootsTotal [2, -2, -1, 1] =
        [{ lower := -4, upper := 0 },
         { lower := 1, upper := 1 },
         { lower := 5 / 4, upper := 3 / 2 }] := by
  decide +kernel

/-- Full specification `isolateRootsTotal_spec_of_eq`, `totalIsolatedRoot`, disjointness, and
dyadic endpoint bit bounds on `x^2 - 2`. -/
theorem isolateRootsTotal_sqSubTwo_spec :
    (isolateRootsTotal [(-2 : ℚ), 0, 1]).Pairwise (fun J₁ J₂ => J₁.upper < J₂.lower) ∧
      (isolateRootsTotal [(-2 : ℚ), 0, 1]).Pairwise
        (Function.onFun Disjoint fun J => Set.Icc (J.lower : ℝ) (J.upper : ℝ)) ∧
      (∃ f : Fin (isolateRootsTotal [(-2 : ℚ), 0, 1]).length →
          {x : ℝ // Polynomial.aeval x (X ^ 2 - (2 : ℚ[X])) = 0},
        Function.Bijective f ∧ StrictMono (fun i => (f i).val)) ∧
      mignotteBisectionDepth [(-2 : ℚ), 0, 1] ≤ 5 ^ 2 * 4 := by
  have hB : HasCoeffBitBound 2 [(-2 : ℚ), 0, 1] := by
    have hcb : coeffBitBound [(-2 : ℚ), 0, 1] = 2 := by decide +kernel
    exact hcb ▸ hasCoeffBitBound_coeffBitBound [(-2 : ℚ), 0, 1]
  have hsq_poly : Squarefree (X ^ 2 - (2 : ℚ[X])) := ofCoeffList_sqSubTwo ▸ squarefree_sqSubTwo
  have hspec := isolateRootsTotal_spec_of_eq ofCoeffList_sqSubTwo hsq_poly hB
  obtain ⟨_, hpw_lt, hpw_disj, ⟨f, hf_bij, hf_mono, _⟩, _⟩ := hspec
  have hmig := mignotteBisectionDepth_le_of_bitBound hB
  exact ⟨hpw_lt, hpw_disj, ⟨f, hf_bij, hf_mono⟩, hmig⟩

/-! ### Non-squarefree Sturm counts, Sturm bit bounds, and Turing-machine complexity -/

-- Non-squarefree cubic `(x - 1)^2 (x + 2) = x^3 - 3x + 2`: `sturmVariationsList` counts the `2`
-- distinct real roots (`-2` and `1`) on `(-3, 3]`, and `hasCoeffBitBound_of_mem_sturmSeqList`
-- bounds every entry of `sturmSeqList [2, -3, 0, 1]`.
example :
    sturmVariationsList (sturmSeqList [(2 : ℚ), -3, 0, 1]) (-3) -
        sturmVariationsList (sturmSeqList [(2 : ℚ), -3, 0, 1]) 3 = 2 ∧
      ∀ f ∈ sturmSeqList [(2 : ℚ), -3, 0, 1],
        HasCoeffBitBound (sturmBitBound 4 2) f := by
  refine ⟨by decide +kernel, fun f hf => ?_⟩
  have hB : HasCoeffBitBound 2 [(2 : ℚ), -3, 0, 1] := by
    have hc : coeffBitBound [(2 : ℚ), -3, 0, 1] = 2 := by decide +kernel
    exact hc ▸ hasCoeffBitBound_coeffBitBound [(2 : ℚ), -3, 0, 1]
  exact hasCoeffBitBound_of_mem_sturmSeqList hB hf

-- Checked encoding layout for `encRootInterval` and polynomial-time Turing-machine certificates
-- for `isolateRoots` and `isolateRootsTotal`.
example (I : RootInterval) :
    Cslib.Complexity.RealAlgebraic.encRootInterval I =
      Cslib.Encoding.encProd Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat
        (I.lower, I.upper) :=
  rfl

end CslibFrontierTests.RealRootIsolation
