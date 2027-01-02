/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ENat.Lattice
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Hamming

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

/-- The covering radius is the largest weight of a minimum-weight representative
of an attainable syndrome, [Roth2006], Chapter 4, Problem 4.13(5), p. 123. -/
theorem hammingCoveringRadius_eq_iSup_iInf_hammingNorm {ι : Type*} [Fintype ι] {B : Type*}
    [AddCommGroup B] [DecidableEq B] {C : Set (ι → B)} {S : Type*} {σ : (ι → B) → S}
    (hσ : ∀ x y, σ x = σ y ↔ x - y ∈ C) :
    hammingCoveringRadius C =
      ⨆ s : Set.range σ, ⨅ e : {e // σ e = s.val}, (hammingNorm e.val : ℕ∞) := by
  have hfiber (w : ι → B) :
      (⨅ c : C, (hammingDist w c.val : ℕ∞)) =
        ⨅ e : {e // σ e = σ w}, (hammingNorm e.val : ℕ∞) := by
    apply le_antisymm
    · refine le_iInf fun e => iInf_le_of_le ⟨w - e.val, (hσ w e.val).mp e.property.symm⟩ ?_
      rw [← ForMathlib.hammingNorm_sub, sub_sub_cancel]
    · refine le_iInf fun c => iInf_le_of_le ⟨w - c.val, ((hσ w (w - c.val)).mpr ?_).symm⟩ ?_
      · simpa only [sub_sub_cancel] using c.property
      · rw [ForMathlib.hammingNorm_sub]
  unfold hammingCoveringRadius
  simp only [hfiber]
  exact (iSup_range' (fun s => ⨅ e : {e // σ e = s}, (hammingNorm e.val : ℕ∞)) σ).symm

end Cslib.Code
