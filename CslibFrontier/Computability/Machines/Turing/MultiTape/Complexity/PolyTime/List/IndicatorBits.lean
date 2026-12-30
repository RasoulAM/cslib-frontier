/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time indicator bit vectors

Constructs the `n`-bit characteristic indicator list `indicatorBits n s` of a list of natural-number
indices `s`, where bit `i < n` is `true` iff `i ∈ s`, together with its length/indexing simp API and
uniform polynomial-time computability certificate.

## Main definitions

* `Turing.MultiTapeTM.indicatorBits`: `n`-bit indicator list of an index list `s`.

## Main results

* `Turing.MultiTapeTM.length_indicatorBits`: `(indicatorBits n s).length = n`.
* `Turing.MultiTapeTM.getElem_indicatorBits`: entry `i` of `indicatorBits n s` is `decide (i ∈ s)`.
* `Turing.MultiTapeTM.computableInPolyTime_indicatorBits`: constructing `indicatorBits` from unary
  `n` and unary-encoded index list `s` is computable in polynomial time.

## References

* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `6a0124e409434758a4f803f7e3d6fc991d9b8b25`), including
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/List.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Pair.lean`, and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Unary.lean`
  (Christian Reitwiessner).
-/

public section

namespace Turing.MultiTapeTM

/-- Indicator bit list of length `n` for an index list `s`. -/
@[expose] def indicatorBits (n : ℕ) (s : List ℕ) : List Bool :=
  (List.range n).map fun i => s.contains i

/-- `indicatorBits n s` has length `n`. -/
@[simp, scoped grind =]
theorem length_indicatorBits (n : ℕ) (s : List ℕ) : (indicatorBits n s).length = n := by
  simp [indicatorBits]

/-- Entry `i` of `indicatorBits n s` is `decide (i ∈ s)`. -/
@[simp, scoped grind =]
theorem getElem_indicatorBits (n : ℕ) (s : List ℕ) {i : ℕ}
    (hi : i < (indicatorBits n s).length) :
    (indicatorBits n s)[i] = decide (i ∈ s) := by
  simp [indicatorBits]

/-- Constructing the `n`-bit indicator vector of an index list is computable in polynomial time. -/
theorem computableInPolyTime_indicatorBits :
    ComputableInPolyTime (fun p : ℕ × List ℕ => indicatorBits p.1 p.2)
      (encProd encUnary (encList encUnary)) encBits := by
  polytime [indicatorBits]

end Turing.MultiTapeTM
