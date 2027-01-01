/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Computability.PropertyTesting.Linearity
import Mathlib.Tactic.NormNum

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Property Testing" =>
%%%
tag := "property-testing"
%%%

A property tester asks a global question while reading only a few entries of a large input.
Linearity testing is the smallest revealing example. Given the truth table of a Boolean function
on the cube, can three queries tell whether it is a parity?

The answer has two parts. One BLR trial queries the table at independent uniform points `x` and
`y`, and at their sum `x + y`. Every parity passes. A function whose relative Hamming distance
from every parity is at least `ε` passes with probability at most `1 - ε`. Repeating the trial
`k` times reduces that upper bound to `(1 - ε) ^ k` and makes at most `3 * k` queries.

This is a query bound, not a machine-running-time claim. The input is already a truth table:
evaluating an entry is one query. Sampling points, storing them, and representing an exponentially
large table belong to a separate cost model.

```
import CslibFrontier.Computability.PropertyTesting.Linearity
import Mathlib.Tactic.NormNum

open Cslib Cslib.BitString Finset
open PCP HadamardTester
```

```lean -show
open Cslib Cslib.BitString Finset
open PCP HadamardTester
```

# Can three queries test whether a truth table is linear?
%%%
tag := "linearity-testing"
%%%

A single trial checks the equation
`f x ^^ f y = f (x + y)`, where `^^` is exclusive-or and addition on bit strings is
coordinatewise exclusive-or. Passing one trial is evidence, not a certificate: a nonlinear
function may pass for many choices of `x` and `y`.

Conjunction on two bits is a compact counterexample. It is not a parity, yet it passes on ten of
the sixteen ordered pairs of points, so its exact one-trial acceptance probability is `5 / 8`.

```lean
/-- Conjunction on the two-bit cube. -/
def twoBitAnd (x : Fin 2 → Bool) : Bool :=
  x 0 && x 1

theorem blrAcceptance_twoBitAnd : blrAcceptance twoBitAnd = 5 / 8 := by
  simp only [blrAcceptance, Fin.expect_univ_cons, Fintype.expect_bool,
    Fintype.expect_unique]
  simp only [twoBitAnd, Nat.reduceAdd, Fin.isValue, Fin.cons_zero,
    Fin.cons_one, Bool.and_self, bne_self_eq_false, Pi.add_apply,
    Bool.add_eq_xor, ↓reduceIte, Bool.and_true, Bool.bne_true,
    Bool.not_false, add_self_div_two, Bool.and_false,
    Bool.bne_false, Bool.false_eq_true, Bool.true_eq_false,
    add_zero, zero_div, one_div, zero_add]
  norm_num

example : (blrTest (Fin 2)).acceptProb twoBitAnd = 5 / 8 := by
  rw [acceptProb_blrTest, blrAcceptance_twoBitAnd]
```

The first theorem computes the average directly; the second uses Frontier's bridge from the BLR
average to the local tester's acceptance probability. Two independent repetitions square the
probability. They still do not reject every nonlinear table.

```lean
example :
    ((blrTest (Fin 2)).repeatAll 2).acceptProb twoBitAnd = 25 / 64 := by
  rw [LocalTest.acceptProb_repeatAll, acceptProb_blrTest,
    blrAcceptance_twoBitAnd]
  norm_num
```

A fixed random seed makes the three queried points visible. The seed below chooses the two
singleton bit strings. Conjunction returns `false`, `false`, and `true`, so the equation fails.
The parity of both coordinates passes on the same queries.

```lean
example :
    ((blrTest (Fin 2)).decisionTree
      (![true, false], ![false, true])).eval twoBitAnd = false := by
  decide

example :
    ((blrTest (Fin 2)).decisionTree
      (![true, false], ![false, true])).eval (parityOn {0, 1}) = true := by
  decide
```

Change `twoBitAnd` to another truth table, or change either point in the seed, to trace exactly
which three entries are read and whether the equation holds.

## What does repetition guarantee?

Completeness is one-sided: for every finite cube, every parity, and every number of independent
trials, acceptance has probability one.

```lean
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (S : Finset ι) :
    ((blrTest ι).repeatAll k).acceptProb (parityOn S) = 1 :=
  acceptProb_repeatAll_blrTest_parityOn k S
```

Soundness needs an explicit promise. The quantifier is over every parity `parityOn S`; distance is
the number of differing table entries divided by the cube size `2 ^ Fintype.card ι`. Under that
promise, `k` independent trials accept with probability at most `(1 - ε) ^ k`.

```lean
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {ε : ℝ}
    (hfar : ∀ S : Finset ι,
      ε ≤ (hammingDist f (parityOn S) : ℝ) / 2 ^ Fintype.card ι)
    (k : ℕ) :
    ((blrTest ι).repeatAll k).acceptProb f ≤ (1 - ε) ^ k :=
  acceptProb_repeatAll_blrTest_le hfar k
```

Finally, the decision tree counts table reads along a run. Repeated coordinates still count as
queries, so this is a worst-case upper bound rather than a claim that every run touches exactly
`3 * k` distinct entries.

```lean
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (r : Fin k → (ι → Bool) × (ι → Bool)) :
    (((blrTest ι).repeatAll k).decisionTree r).depth ≤ 3 * k :=
  depth_decisionTree_repeatAll_blrTest_le k r
```

The completeness, soundness, and query-bound statements above are checked Lean declarations.
The exact `5 / 8` and `25 / 64` calculations are checked examples derived from the definitions.
The soundness theorem uses the formalized BLR result attributed to O'Donnell, Theorem 1.30 and
Example 7.3; its [local-testing result record][local-testing] and the
[amplification result record][amplification] link the theorem names to the cited source. The
[Analysis of Boolean Functions chapter][boolean-analysis] develops the Fourier viewpoint behind
the test.

[local-testing]: https://www.cslib.io/cslib-frontier/viz/results.html#r=odonnell-dictator-local-testing
[amplification]: https://www.cslib.io/cslib-frontier/viz/results.html#r=odonnell-local-tester-amplification
[boolean-analysis]: https://www.cslib.io/cslib-frontier/guide/Analysis-of-Boolean-Functions/#boolean-analysis
