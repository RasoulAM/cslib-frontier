/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.Algebra.CantorZassenhaus
import CslibFrontier.Computability.PolyTime.FieldOps.CantorZassenhaus
import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
import CslibFrontier.Computability.PolyTime.FieldOps.PolyDiv
import CslibFrontier.Languages.Probabilistic.Sampling.F4
import Mathlib.Algebra.Field.ZMod

/-!
# Cantor–Zassenhaus finite-field root-finding tests

Ordinary-module client checks for `Cslib.Algorithms.Algebra.CantorZassenhaus`, covering:

- Odd-characteristic splitting (`ZMod 5`, `q = 5`): distinguishes a sample (`a = 0`) that splits
  `(X - 1)(X - 2)` into two linear factors and recovers both roots from a sample (`a = 4`) that
  retains the quadratic factor unsplit and yields `[]` from `extractLinearRoots`. Also verifies
  that `linearPartCL` strips the irreducible quadratic factor `X^2 + 2`, and checks both splitting
  and retention outcomes in the support of 1-round `findRootsCZ`.
- Characteristic-two splitting (`QuadraticAlgebra (ZMod 2) 1 1`, `q = 4`): distinguishes a sample
  (`a = 1`) whose Frobenius trace polynomial splits `(X - 1)(X - θ)` into two linear factors and
  recovers both roots from a nonzero sample (`a = θ`) that retains the quadratic factor unsplit and
  yields `[]`, both deterministically via `czRefineList` and in the support of 1-round
  `findRootsCZ`.
- Boundary cases: zero-round schedule, already-linear input, irreducible quadratic input, and
  nonzero constant input, together with `findRootsCZ_complete` on concrete inputs.
- Executable `FieldOps.PolyDiv` witnesses over `FieldOps.zmodBinOps`: `ptrim`, `psub`, `pshift`,
  `pmul`, `pdivMod`, `pdiv`, `pmod`, `ppowMod`, `pgcd`, and `tracePolyMod` for odd (`p = 5`) and
  characteristic-2 (`p = 2`) prime fields, including zero/constant-modulus (`m'.length ≤ 1`)
  guards and unnormalized inputs.
- Executable `FieldOps.CantorZassenhaus` witnesses over `FieldOps.zmodBinOps` for `p = 2, 5, 7`:
  deterministic splitting via `czRootsOfSamples`, non-split `none` witnesses, unnormalized and
  multiplicity/irreducible inputs, boundary cases, and `zmodBinOpsFindRootsCZ_none_le` for both
  `p = 2` and odd primes.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CantorZassenhaus

open Polynomial Polynomial.CoeffList Cslib Cslib.Algorithms.Algebra.CantorZassenhaus
open scoped ENNReal

private theorem mem_support_findRootsCZ_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p : List F} (a : F)
    (hlen : ¬ (linearPartCL (Fintype.card F) p).length ≤ 1) :
    extractLinearRoots (czRefineList (Fintype.card F) a [linearPartCL (Fintype.card F) p]) ∈
      (ProbComp.eval (findRootsCZ (F := F) 1 p)).support := by
  rw [findRootsCZ]
  simp only [hlen, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨czRefineList (Fintype.card F) a [linearPartCL (Fintype.card F) p], ?_, by simp⟩
  rw [czLoopFacs, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.mem_support_bind_iff]
  exact ⟨a, by simp, by simp [czLoopFacs]⟩

/-! ### Odd-characteristic case: `F = ZMod 5` -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `(X - 1)(X - 2) = X^2 + 2X + 2` over `ZMod 5`. -/
private def gOdd : List (ZMod 5) := [2, 2, 1]

/-- Irreducible quadratic `X^2 + 2` over `ZMod 5`. -/
private def irredOdd : List (ZMod 5) := [2, 0, 1]

/-- `(X - 1)(X - 2)(X^2 + 2)` over `ZMod 5`: two linear roots plus an irreducible quadratic. -/
private def pOdd : List (ZMod 5) := CoeffList.mul gOdd irredOdd

-- `linearPartCL` isolates the quadratic linear part and drops the irreducible quadratic `X^2 + 2`.
example : (linearPartCL 5 pOdd).length = 3 := by decide +kernel
example : (linearPartCL 5 irredOdd).length = 1 := by decide +kernel
example : (linearPartCL 5 gOdd).length = 3 := by decide +kernel

-- Sample `a = 0` splits `gOdd` into two linear factors and extracts both roots `1` and `2`.
example : (czRefineList 5 (0 : ZMod 5) [gOdd]).length = 2 := by decide +kernel
example : ∀ f ∈ czRefineList 5 (0 : ZMod 5) [gOdd], f.length = 2 := by decide +kernel
example : 1 ∈ extractLinearRoots (czRefineList 5 (0 : ZMod 5) [gOdd]) ∧
    2 ∈ extractLinearRoots (czRefineList 5 (0 : ZMod 5) [gOdd]) := by decide +kernel
example : (extractLinearRoots (czRefineList 5 (0 : ZMod 5) [gOdd])).length = 2 := by decide +kernel

-- Sample `a = 4` fails to split `gOdd`, retaining the quadratic factor unsplit and yielding `[]`.
example : czRefineList 5 (4 : ZMod 5) [gOdd] = [gOdd] := by decide +kernel
example : extractLinearRoots (czRefineList 5 (4 : ZMod 5) [gOdd]) = [] := by decide +kernel

-- One-round `findRootsCZ` on `gOdd` has BOTH the split root list and `[]` (retained quadratic)
-- in its support.
private theorem odd_split_mem_support :
    extractLinearRoots (czRefineList 5 (0 : ZMod 5) [linearPartCL 5 gOdd]) ∈
      (ProbComp.eval (findRootsCZ (F := ZMod 5) 1 gOdd)).support := by
  have h := mem_support_findRootsCZ_one (p := gOdd) (0 : ZMod 5) (by rw [ZMod.card]; decide +kernel)
  simpa only [ZMod.card] using h

private theorem odd_split_has_both_roots :
    1 ∈ extractLinearRoots (czRefineList 5 (0 : ZMod 5) [linearPartCL 5 gOdd]) ∧
    2 ∈ extractLinearRoots (czRefineList 5 (0 : ZMod 5) [linearPartCL 5 gOdd]) := by
  decide +kernel

private theorem odd_retain_mem_support :
    ([] : List (ZMod 5)) ∈ (ProbComp.eval (findRootsCZ (F := ZMod 5) 1 gOdd)).support := by
  have h := mem_support_findRootsCZ_one (p := gOdd) (4 : ZMod 5) (by rw [ZMod.card]; decide +kernel)
  have hret : extractLinearRoots (czRefineList 5 (4 : ZMod 5) [linearPartCL 5 gOdd]) = [] := by
    decide +kernel
  simpa only [ZMod.card, hret] using h

-- Purely irreducible input `X^2 + 2` has trivial linear part, so `findRootsCZ` returns `[]`
-- immediately without drawing any samples.
example : ProbComp.eval (findRootsCZ (F := ZMod 5) 3 irredOdd) = PMF.pure [] := by
  have hlen : (linearPartCL 5 irredOdd).length ≤ 1 := by decide +kernel
  simp [findRootsCZ, hlen]

-- Fixed-round schedule boundary cases: 0 rounds retains the quadratic (`[]`), while an already
-- linear polynomial `[4, 1] = X - 1` succeeds with 0 rounds.
example : ProbComp.eval (findRootsCZ (F := ZMod 5) 0 gOdd) = PMF.pure [] := by
  have hlen : ¬ (linearPartCL 5 gOdd).length ≤ 1 := by decide +kernel
  have hex : extractLinearRoots [linearPartCL 5 gOdd] = [] := by decide +kernel
  simp [findRootsCZ, hlen, czLoopFacs, hex]

example : ProbComp.eval (findRootsCZ (F := ZMod 5) 0 ([4, 1] : List (ZMod 5))) = PMF.pure [1] := by
  have hlen : ¬ (linearPartCL 5 ([4, 1] : List (ZMod 5))).length ≤ 1 := by decide +kernel
  have hex : extractLinearRoots [linearPartCL 5 ([4, 1] : List (ZMod 5))] = [1] := by
    decide +kernel
  simp [findRootsCZ, hlen, czLoopFacs, hex]

-- `X ^ 5 = X` modulo `(X - 1)(X - 2)` over `ZMod 5`.
example : powMod ([0, 1] : List (ZMod 5)) 5 gOdd = [0, 1] := by decide +kernel

-- The hypotheses of `findRootsCZ_complete` hold for `gOdd`.
example : (ProbComp.eval (findRootsCZ (F := ZMod 5) 5 gOdd)).toOuterMeasure
    {roots | ∃ r : ZMod 5, (ofCoeffList gOdd).eval r = 0 ∧ r ∉ roots} ≤
    (2 ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ 5 := by
  have hne : ofCoeffList gOdd ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : Polynomial (ZMod 5) => P.coeff 0) h0
    simp only [gOdd, ofCoeffList_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero,
      Polynomial.coeff_zero] at hc
    exact (by decide : (2 : ZMod 5) ≠ 0) hc
  have hdeg : (ofCoeffList gOdd).natDegree ≤ 2 := by
    have h := natDegree_ofCoeffList_le gOdd
    have hlen : gOdd.length = 3 := rfl
    omega
  exact findRootsCZ_complete 5 gOdd hne hdeg

-- Nonzero constant boundary case: `d = 0` gives zero missing-root probability.
example : (ProbComp.eval (findRootsCZ (F := ZMod 5) 2 ([3] : List (ZMod 5)))).toOuterMeasure
    {roots | ∃ r : ZMod 5, (ofCoeffList ([3] : List (ZMod 5))).eval r = 0 ∧ r ∉ roots} ≤ 0 := by
  have hne : ofCoeffList ([3] : List (ZMod 5)) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : Polynomial (ZMod 5) => P.coeff 0) h0
    simp only [ofCoeffList_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero,
      Polynomial.coeff_zero] at hc
    exact (by decide : (3 : ZMod 5) ≠ 0) hc
  have hdeg : (ofCoeffList ([3] : List (ZMod 5))).natDegree ≤ 0 := by
    have := natDegree_ofCoeffList_le ([3] : List (ZMod 5))
    simp at this
    omega
  simpa using findRootsCZ_complete (d := 0) 2 ([3] : List (ZMod 5)) hne hdeg

/-! ### Characteristic-two case: `F = GF(4) = QuadraticAlgebra (ZMod 2) 1 1` -/

private abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1
private def theta : F4 := ⟨0, 1⟩

/-- `(X - 1)(X - θ) = X^2 + (θ + 1)X + θ` over `GF(4)`. -/
private def gEven : List F4 := [theta, theta + 1, 1]

/-- `(X - 1)^2 (X - θ)` over `GF(4)`: multiplicity-2 root at `1` and simple root at `θ`. -/
private def pEven : List F4 := CoeffList.mul [1, 1] gEven

-- `linearPartCL` extracts the squarefree quadratic linear part (removing the multiplicity of `1`).
example : (linearPartCL 4 pEven).length = 3 := by decide +kernel
example : (linearPartCL 4 gEven).length = 3 := by decide +kernel

-- Sample `a = 1` produces a Frobenius trace polynomial that splits `gEven` into two linear
-- factors and recovers both roots `1` and `θ`.
example : (czRefineList 4 (1 : F4) [gEven]).length = 2 := by decide +kernel
example : ∀ f ∈ czRefineList 4 (1 : F4) [gEven], f.length = 2 := by decide +kernel
example : (1 : F4) ∈ extractLinearRoots (czRefineList 4 (1 : F4) [gEven]) ∧
    theta ∈ extractLinearRoots (czRefineList 4 (1 : F4) [gEven]) := by decide +kernel
example : (extractLinearRoots (czRefineList 4 (1 : F4) [gEven])).length = 2 := by decide +kernel

-- Nonzero sample `a = θ` has `Tr(θ * 1) = Tr(θ) = 1` and `Tr(θ * θ) = Tr(θ + 1) = 1`, so it fails
-- to split `gEven`, retains the quadratic factor unsplit, and yields `[]`.
example : czRefineList 4 theta [gEven] = [gEven] := by decide +kernel
example : extractLinearRoots (czRefineList 4 theta [gEven]) = [] := by decide +kernel

-- One-round `findRootsCZ` on `gEven` over `GF(4)` has BOTH the split root list and `[]` (retained
-- quadratic) in its support.
private theorem even_split_mem_support :
    extractLinearRoots (czRefineList 4 (1 : F4) [linearPartCL 4 gEven]) ∈
      (ProbComp.eval (findRootsCZ (F := F4) 1 gEven)).support := by
  have h := mem_support_findRootsCZ_one (p := gEven) (1 : F4)
    (by rw [Cslib.F4.card]; decide +kernel)
  simpa only [Cslib.F4.card] using h

private theorem even_split_has_both_roots :
    (1 : F4) ∈ extractLinearRoots (czRefineList 4 (1 : F4) [linearPartCL 4 gEven]) ∧
    theta ∈ extractLinearRoots (czRefineList 4 (1 : F4) [linearPartCL 4 gEven]) := by
  decide +kernel

private theorem even_retain_mem_support :
    ([] : List F4) ∈ (ProbComp.eval (findRootsCZ (F := F4) 1 gEven)).support := by
  have h := mem_support_findRootsCZ_one (p := gEven) theta (by rw [Cslib.F4.card]; decide +kernel)
  have hret : extractLinearRoots (czRefineList 4 theta [linearPartCL 4 gEven]) = [] := by
    decide +kernel
  simpa only [Cslib.F4.card, hret] using h

-- The hypotheses of `findRootsCZ_complete` hold for `gEven`.
example : (ProbComp.eval (findRootsCZ (F := F4) 5 gEven)).toOuterMeasure
    {roots | ∃ r : F4, (ofCoeffList gEven).eval r = 0 ∧ r ∉ roots} ≤
    (2 ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ 5 := by
  have hne : ofCoeffList gEven ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : Polynomial F4 => P.coeff 0) h0
    simp only [gEven, ofCoeffList_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero,
      Polynomial.coeff_zero] at hc
    exact (by decide : theta ≠ 0) hc
  have hdeg : (ofCoeffList gEven).natDegree ≤ 2 := by
    have h := natDegree_ofCoeffList_le gEven
    have hlen : gEven.length = 3 := rfl
    omega
  exact findRootsCZ_complete 5 gEven hne hdeg

/-! ### Executable `FieldOps.PolyDiv` witnesses over `zmodBinOps` -/

section FieldOpsPolyDiv

open Cslib.FieldOps

-- `zmodBinOps 5`: trimming, subtraction, shift, and multiplication with unnormalized inputs.
example : (zmodBinOps 5).ptrim [7, 10, 5, 0] = [2] := by decide +kernel
example : (zmodBinOps 5).ptrim [5, 0, 10] = [] := by decide +kernel
example : (zmodBinOps 5).psub [2, 2, 1] [2, 0, 1] = [0, 2] := by decide +kernel
example : (zmodBinOps 5).pshift 2 [1, 3] = [0, 0, 1, 3] := by decide +kernel
example : (zmodBinOps 5).pshift 3 [5, 0] = [] := by decide +kernel
example : (zmodBinOps 5).pmul [4, 1] [3, 1] = [2, 2, 1] := by decide +kernel

-- `zmodBinOps 5`: Euclidean division, remainder, and zero/constant divisor boundary cases.
example : (zmodBinOps 5).pdivMod [2, 2, 1] [4, 1] = ([3, 1], []) := by decide +kernel
example : (zmodBinOps 5).pdiv [0, 0, 0, 1] [2, 0, 1] = [0, 1] := by decide +kernel
example : (zmodBinOps 5).pmod [0, 0, 0, 1] [2, 0, 1] = [0, 3] := by decide +kernel
example : (zmodBinOps 5).pdivMod [7, 1, 5] [] = ([], [2, 1]) := by decide +kernel
example : (zmodBinOps 5).pdivMod [7, 1, 5] [5, 0] = ([], [2, 1]) := by decide +kernel
example : (zmodBinOps 5).pdivMod [2, 4, 1] [3] = ([4, 3, 2], []) := by decide +kernel

-- `zmodBinOps 5`: binary `ppowMod`, `e = 0`, `e = 1`, and `m'.length ≤ 1` blowup guards.
example : (zmodBinOps 5).ppowMod [0, 1] 5 [2, 2, 1] = [0, 1] := by decide +kernel
example : (zmodBinOps 5).ppowMod [0, 1] 2 [2, 2, 1] = [3, 3] := by decide +kernel
example : (zmodBinOps 5).ppowMod [0, 1] 1 [2, 2, 1] = [0, 1] := by decide +kernel
example : (zmodBinOps 5).ppowMod [2, 1, 1] 1 [2, 2, 1] = [0, 4] := by decide +kernel
example : (zmodBinOps 5).ppowMod [0, 1] 0 [2, 2, 1] = [1] := by decide +kernel
example : (zmodBinOps 5).ppowMod [0, 1] (2 ^ 30) [] = [] := by decide +kernel
example : (zmodBinOps 5).ppowMod [0, 1] (2 ^ 30) [5, 0] = [] := by decide +kernel
example : (zmodBinOps 5).ppowMod [0, 1] (2 ^ 30) [3, 5] = [] := by decide +kernel

-- `zmodBinOps 5`: `pgcd` on common factors, coprime inputs, and linear-part extraction.
example : (zmodBinOps 5).pgcd [2, 2, 1] [4, 1] = [4, 1] := by decide +kernel
example : ((zmodBinOps 5).pgcd [2, 2, 1] [2, 0, 1]).length = 1 := by decide +kernel
example :
    let f := (zmodBinOps 5).pmul [2, 2, 1] [2, 0, 1]
    let x5 := (zmodBinOps 5).ppowMod [0, 1] 5 f
    ((zmodBinOps 5).pgcd f ((zmodBinOps 5).psub x5 [0, 1])).length = 3 := by
  decide +kernel

-- Characteristic-2 (`zmodBinOps 2`): arithmetic, division, GCD, `ppowMod`, and `tracePolyMod`.
example : (zmodBinOps 2).pmul [1, 1] [1, 1] = [1, 0, 1] := by decide +kernel
example : (zmodBinOps 2).pdivMod [1, 0, 0, 1] [1, 1] = ([1, 1, 1], []) := by decide +kernel
example : (zmodBinOps 2).pgcd [1, 0, 1] [1, 0, 0, 1] = [1, 1] := by decide +kernel
example : (zmodBinOps 2).ppowMod [0, 1] 2 [0, 1, 1] = [0, 1] := by decide +kernel
example : (zmodBinOps 2).ppowMod [0, 1] (2 ^ 20) [1, 2] = [] := by decide +kernel
example : (zmodBinOps 2).ppowMod [0, 1] (2 ^ 20) [2, 0] = [] := by decide +kernel
example : (zmodBinOps 2).tracePolyMod 1 1 [0, 1, 1] = [0, 1] := by decide +kernel
example : (zmodBinOps 2).tracePolyMod 2 1 [1, 1, 0, 1] = [0, 1, 1] := by decide +kernel
example : (zmodBinOps 2).tracePolyMod 3 1 [1, 1, 0, 1] = [] := by decide +kernel
example : (zmodBinOps 2).tracePolyMod 3 1 [1, 0, 1, 1] = [1] := by decide +kernel
example : (zmodBinOps 2).tracePolyMod 5 1 [] = [] := by decide +kernel
example : (zmodBinOps 2).tracePolyMod 5 1 [1, 2] = [] := by decide +kernel
example : (zmodBinOps 2).tracePolyMod 0 1 [1, 1, 0, 1] = [] := by decide +kernel

end FieldOpsPolyDiv

/-! ### Executable `FieldOps.CantorZassenhaus` witnesses over `zmodBinOps` -/

section FieldOpsCantorZassenhaus

open Cslib.FieldOps

-- Characteristic-2 (`p = 2`): `X^2 + X = X(X + 1)` splits with sample `1`, fails (`none`) with `0`
-- or `[]`, strips multiplicity on `X(X + 1)^2 = X^3 + X`, and handles irreducible/constant/zero.
example :
    ((zmodBinOps 2).czRootsOfSamples 2 [1] [0, 1, 1]).map
      (fun rs => decide (0 ∈ rs ∧ 1 ∈ rs ∧ rs.length = 2)) = some true := by decide +kernel
example : (zmodBinOps 2).czRootsOfSamples 2 [0] [0, 1, 1] = none := by decide +kernel
example : (zmodBinOps 2).czRootsOfSamples 2 [] [0, 1, 1] = none := by decide +kernel
example : (zmodBinOps 2).czRootsOfSamples 2 [1] [1, 1, 1] = some [] := by decide +kernel
example : (zmodBinOps 2).czRootsOfSamples 2 [0] [] = some [] := by decide +kernel
example : (zmodBinOps 2).czRootsOfSamples 2 [0] [1] = some [] := by decide +kernel
example :
    ((zmodBinOps 2).czRootsOfSamples 2 [1] [0, 1, 0, 1]).map
      (fun rs => decide (0 ∈ rs ∧ 1 ∈ rs ∧ rs.length = 2)) = some true := by decide +kernel

-- Odd prime `p = 5`: `(X - 1)(X - 2) = [2, 2, 1]` splits with `a = 0`, returns `none` on bad sample
-- `a = 4`, recovers on `[4, 0]`, strips irreducible `X^2 + 2`, and handles unnormalized inputs.
example :
    ((zmodBinOps 5).czRootsOfSamples 5 [0] [2, 2, 1]).map
      (fun rs => decide (1 ∈ rs ∧ 2 ∈ rs ∧ rs.length = 2)) = some true := by decide +kernel
example : (zmodBinOps 5).czRootsOfSamples 5 [4] [2, 2, 1] = none := by decide +kernel
example :
    ((zmodBinOps 5).czRootsOfSamples 5 [4, 0] [2, 2, 1]).map
      (fun rs => decide (1 ∈ rs ∧ 2 ∈ rs ∧ rs.length = 2)) = some true := by decide +kernel
example :
    ((zmodBinOps 5).czRootsOfSamples 5 [0] ((zmodBinOps 5).pmul [2, 2, 1] [2, 0, 1])).map
      (fun rs => decide (1 ∈ rs ∧ 2 ∈ rs ∧ rs.length = 2)) = some true := by decide +kernel
example :
    ((zmodBinOps 5).czRootsOfSamples 5 [0] [7, 7, 6, 5, 0]).map
      (fun rs => decide (1 ∈ rs ∧ 2 ∈ rs ∧ rs.length = 2)) = some true := by decide +kernel
example : (zmodBinOps 5).czRootsOfSamples 5 [] [2, 0, 1] = some [] := by decide +kernel

-- Odd prime `p = 7`: cubic `(X - 1)(X - 3)(X - 5) = X^3 + 5X^2 + 2X + 6 = [6, 2, 5, 1]`.
-- Any single sample leaves an unsplit factor of degree >= 2 (`none`), while `[0, 1, 2]` extracts
-- all three roots `1`, `3`, `5`.
example : (zmodBinOps 7).czRootsOfSamples 7 [0] [6, 2, 5, 1] = none := by decide +kernel
example : (zmodBinOps 7).czRootsOfSamples 7 [] [6, 2, 5, 1] = none := by decide +kernel
example :
    ((zmodBinOps 7).czRootsOfSamples 7 [0, 1, 2] [6, 2, 5, 1]).map
      (fun rs => decide (1 ∈ rs ∧ 3 ∈ rs ∧ 5 ∈ rs ∧ rs.length = 3)) = some true := by decide +kernel

-- Failure-probability bound `zmodBinOpsFindRootsCZ_none_le` instantiated at `p = 2` and `p = 7`.
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example : (ProbComp.eval (zmodBinOpsFindRootsCZ 2 6 [0, 1, 1])).toOuterMeasure {none} ≤
    (2 ^ 2 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ 6 := by
  have hdeg : (ofCoeffList ([0, 1, 1].map (Nat.cast : ℕ → ZMod 2))).natDegree ≤ 2 := by
    have h := natDegree_ofCoeffList_le ([0, 1, 1].map (Nat.cast : ℕ → ZMod 2))
    simp only [List.length_map, List.length_cons, List.length_nil] at h
    omega
  exact zmodBinOpsFindRootsCZ_none_le 6 [0, 1, 1] hdeg

example : (ProbComp.eval (zmodBinOpsFindRootsCZ 7 10 [6, 2, 5, 1])).toOuterMeasure {none} ≤
    (3 ^ 2 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ 10 := by
  have hdeg : (ofCoeffList ([6, 2, 5, 1].map (Nat.cast : ℕ → ZMod 7))).natDegree ≤ 3 := by
    have h := natDegree_ofCoeffList_le ([6, 2, 5, 1].map (Nat.cast : ℕ → ZMod 7))
    simp only [List.length_map, List.length_cons, List.length_nil] at h
    omega
  exact zmodBinOpsFindRootsCZ_none_le 10 [6, 2, 5, 1] hdeg

end FieldOpsCantorZassenhaus

end CslibFrontierTests.CantorZassenhaus
