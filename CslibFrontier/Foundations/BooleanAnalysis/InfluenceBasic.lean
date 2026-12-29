/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
import Mathlib.Tactic.Ring

/-!
# Basic coordinate and total influence identities for constants and negation

This lightweight module provides general constant-function and negation invariance identities for
coordinate influence `BitString.influence` and total influence `BitString.totalInfluence`,
separated from graph-boundary and worked-example developments so circuit and analysis clients can
import them directly.

Using the real-valued discrete derivative and influence definitions
([O'Donnell, Definitions 2.16–2.17][ODonnell2014]), the real identities generalize the specified
Boolean examples in [O'Donnell, Examples 2.15 and 2.30][ODonnell2014] (sign constants, negated
dictators, and negated parities) to arbitrary real constants `c : ℝ` and arbitrary real functions
`f : (ι → Bool) → ℝ`, with Boolean negation corollaries for arbitrary `f : (ι → Bool) → Bool`.

## Main results

* `Cslib.BitString.influence_const`, `Cslib.BitString.totalInfluence_const`: constant real
  functions have zero coordinate and total influence.
* `Cslib.BitString.influence_neg`, `Cslib.BitString.totalInfluence_neg`: negating a real function
  preserves coordinate and total influence.
* `Cslib.BitString.influence_signVal_not`, `Cslib.BitString.totalInfluence_signVal_not`:
  Boolean negation preserves coordinate and total influence of `signVal ∘ f`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §§2.2–2.3, Definitions 2.16–2.17
  and Examples 2.15 and 2.30 (applications to constants and negated Boolean functions),
  pp. 46–47 and 50.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any constant real function has zero coordinate influence (applying in particular to the
constant Boolean examples of [O'Donnell, Example 2.15][ODonnell2014]). -/
@[simp] theorem influence_const (i : ι) (c : ℝ) : influence i (fun _ => c) = 0 := by
  simp [influence, derivative]

/-- Any constant real function has zero total influence (applying in particular to the constant
Boolean examples of [O'Donnell, Example 2.30][ODonnell2014]). -/
@[simp] theorem totalInfluence_const (c : ℝ) :
    totalInfluence (fun _ : ι → Bool => c) = 0 := by
  simp [totalInfluence]

/-- Negating an arbitrary real function preserves every coordinate influence (applying in
particular to the negated Boolean examples of [O'Donnell, Example 2.15][ODonnell2014]). -/
@[simp] theorem influence_neg (i : ι) (f : (ι → Bool) → ℝ) :
    influence i (-f) = influence i f := by
  simp only [influence, derivative, Pi.neg_apply]
  refine expect_congr rfl fun x _ => ?_
  ring

/-- Negating an arbitrary real function preserves total influence (applying in particular to the
negated Boolean examples of [O'Donnell, Example 2.30][ODonnell2014]). -/
@[simp] theorem totalInfluence_neg (f : (ι → Bool) → ℝ) :
    totalInfluence (-f) = totalInfluence f := by
  simp [totalInfluence]

/-- Boolean negation preserves every coordinate influence of an arbitrary Boolean function
(applying in particular to the negated examples of [O'Donnell, Example 2.15][ODonnell2014]). -/
theorem influence_signVal_not (i : ι) (f : (ι → Bool) → Bool) :
    influence i (fun x => signVal (!f x)) = influence i (fun x => signVal (f x)) := by
  have h : (fun x => signVal (!f x)) = -(fun x => signVal (f x)) :=
    funext fun x => signVal_not (f x)
  rw [h, influence_neg]

/-- Boolean negation preserves total influence of an arbitrary Boolean function (applying in
particular to the negated examples of [O'Donnell, Example 2.30][ODonnell2014]). -/
theorem totalInfluence_signVal_not (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (!f x)) = totalInfluence (fun x => signVal (f x)) := by
  have h : (fun x => signVal (!f x)) = -(fun x => signVal (f x)) :=
    funext fun x => signVal_not (f x)
  rw [h, totalInfluence_neg]

end Cslib.BitString
