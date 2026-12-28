/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice

/-!
# Covering radius of a code

The covering radius in Hamming distance measures how far an arbitrary word can be
from its nearest codeword. A finite bound is equivalent to covering all words by
balls of that radius centered at the codewords.

## Main definitions

* `Cslib.Code.hammingCoveringRadius`: the covering radius of a set of words.

## Main results

* `Cslib.Code.hammingCoveringRadius_le_iff`: a finite bound gives a codeword within
  that distance of each ambient word.
* `Cslib.Code.le_hammingCoveringRadius_of_forall_le`: one word far from every codeword
  gives a lower bound.
-/

public section

namespace Cslib.Code

/-- The Hamming covering radius of `C`, the largest distance of an ambient word
from a nearest codeword. It is infinite for an empty code in an inhabited ambient
space. -/
noncomputable def hammingCoveringRadius {ι A : Type*} [Fintype ι] [DecidableEq A]
    (C : Set (ι → A)) : ℕ∞ :=
  ⨆ y, ⨅ c : C, (hammingDist y c.val : ℕ∞)

/-- The covering radius is at most `d` exactly when each ambient word is within
distance `d` of a codeword. -/
theorem hammingCoveringRadius_le_iff {ι A : Type*} [Fintype ι] [DecidableEq A]
    {C : Set (ι → A)} {d : ℕ} :
    hammingCoveringRadius C ≤ d ↔ ∀ y, ∃ c ∈ C, hammingDist y c ≤ d := by
  rw [hammingCoveringRadius, iSup_le_iff]
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · by_contra! hNo
    have hLower : (d : ℕ∞) + 1 ≤ ⨅ c : C, (hammingDist y c.val : ℕ∞) :=
      le_iInf fun c => ENat.natCast_add_one_le_iff.mpr (Nat.cast_lt.mpr (hNo c.val c.property))
    exact (lt_irrefl (d : ℕ∞)) (ENat.natCast_add_one_le_iff.mp (hLower.trans (h y)))
  · obtain ⟨c, hc, hd⟩ := h y
    exact iInf_le_of_le ⟨c, hc⟩ (Nat.cast_le.mpr hd)

/-- A word at distance at least `d` from every codeword gives a lower bound of
`d` on the covering radius. -/
theorem le_hammingCoveringRadius_of_forall_le {ι A : Type*} [Fintype ι] [DecidableEq A]
    {C : Set (ι → A)} {d : ℕ} {y : ι → A}
    (hy : ∀ c ∈ C, d ≤ hammingDist y c) : (d : ℕ∞) ≤ hammingCoveringRadius C := by
  unfold hammingCoveringRadius
  have h : (d : ℕ∞) ≤ ⨅ c : C, (hammingDist y c.val : ℕ∞) :=
    le_iInf fun c => Nat.cast_le.mpr (hy c.val c.property)
  exact h.trans (le_iSup (fun w : ι → A => ⨅ c : C, (hammingDist w c.val : ℕ∞)) y)

end Cslib.Code
