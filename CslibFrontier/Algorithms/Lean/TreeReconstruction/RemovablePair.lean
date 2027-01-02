/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith

/-!
# Finding a removable pair in a four-point distance table

The induction step of [MaclaganSturmfels2014], Lemma 4.3.6, p. 173, starts with
“Choose a triple i, j, k that maximizes” the score below. We enumerate ordered
distinct labels with exact rational arithmetic. Symmetry, the triangle inequality
and the ordered four-point inequalities suffice, even when limbs vanish.

The final bound is a table-only strengthening for reconstruction. It permits
shortening the retained limb by the computed amount without breaking a triangle
between two other labels. We make no assumption about the first edge of a tree
realizing the smaller table. See `Reconstruct` for the construction.
-/

public section

namespace Cslib.Algorithms.Lean.TreeReconstruction

variable {α : Type*}

/-- The leaf to remove, the leaf to retain, and a reference for their attachment. -/
structure Triple (α : Type*) where
  /-- Removed label. -/
  i : α
  /-- Retained label. -/
  j : α
  /-- Reference label. -/
  k : α
  deriving DecidableEq

/-- Only distinct labels in the current subproblem are candidates. -/
@[expose] def Triple.Valid (t : Triple α) (s : List α) : Prop :=
  t.i ∈ s ∧ t.j ∈ s ∧ t.k ∈ s ∧ t.i ≠ t.j ∧ t.i ≠ t.k ∧ t.j ≠ t.k

/-- Twice the length contributed by the third label in a three-leaf realization. -/
def score (d : α → α → ℚ) (t : Triple α) : ℚ :=
  d t.i t.k + d t.j t.k - d t.i t.j

/-- Length from the first label to the branch point of three labels. -/
def limb (d : α → α → ℚ) (i j k : α) : ℚ := (d i j + d i k - d j k) / 2

variable {s : List α} {d : α → α → ℚ} {t : Triple α}

section Search
variable [DecidableEq α]

private def candidates (s : List α) : List (Triple α) :=
  (s.flatMap fun i => s.flatMap fun j => s.map fun k => Triple.mk i j k).filter
    fun u => decide (u.i ≠ u.j ∧ u.i ≠ u.k ∧ u.j ≠ u.k)

private theorem mem_candidates : t ∈ candidates s ↔ t.Valid s := by
  cases t
  simp [candidates, Triple.Valid, and_assoc]

/-- Return the first maximizing triple in list order, or none for fewer than
three distinct labels. -/
def findTriple (d : α → α → ℚ) (s : List α) : Option (Triple α) :=
  (candidates s).argmax (score d)

theorem findTriple_eq_none : findTriple d s = none ↔ ¬ ∃ u : Triple α, u.Valid s := by
  rw [findTriple, List.argmax_eq_none]
  simp [← mem_candidates, List.eq_nil_iff_forall_not_mem]

theorem findTriple_spec (h : findTriple d s = some t) :
    t.Valid s ∧ ∀ u : Triple α, u.Valid s → score d u ≤ score d t := by
  have ht : t ∈ (candidates s).argmax (score d) := h
  exact ⟨mem_candidates.mp (List.argmax_mem ht),
    fun _ hu => List.le_of_mem_argmax (mem_candidates.mpr hu) ht⟩

end Search

/-- Local hypotheses for peeling a pair. No separation axiom is needed. -/
structure FourPoint (d : α → α → ℚ) (s : List α) : Prop where
  /-- Symmetry on active labels. -/
  symm : ∀ a ∈ s, ∀ b ∈ s, d a b = d b a
  /-- Triangle inequality on active labels. -/
  triangle : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, d a c ≤ d a b + d b c
  /-- Permuting the labels excludes a unique maximum among the three sums. -/
  quartet : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ e ∈ s,
    d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

private theorem cross (hd : FourPoint d s) (ht : t.Valid s)
    (hm : ∀ u : Triple α, u.Valid s → score d u ≤ score d t)
    (l : α) (hl : l ∈ s) (hi : l ≠ t.i) (hj : l ≠ t.j) :
    d t.i t.j + d t.k l ≤ d t.i t.k + d t.j l ∧
    d t.i t.k + d t.j l = d t.i l + d t.j t.k := by
  obtain ⟨a, b, c, _, ac, bc⟩ := ht
  by_cases h : l = t.k
  · subst l
    exact ⟨hd.quartet _ a _ b _ c _ c |>.trans (max_le le_rfl le_rfl), rfl⟩
  have h₁ := hm ⟨t.j, l, t.k⟩ ⟨b, hl, c, hj.symm, bc, h⟩
  have h₂ := hm ⟨t.i, l, t.k⟩ ⟨a, hl, c, hi.symm, ac, h⟩
  simp only [score, hd.symm l hl _ c] at h₁ h₂
  have h₃ := hd.quartet _ a _ c _ b _ hl
  have h₄ := hd.quartet _ a _ hl _ b _ c
  rw [hd.symm t.k c _ b] at h₃
  rw [hd.symm l hl _ c, hd.symm l hl _ b] at h₄
  exact ⟨by linarith only [h₁], le_antisymm
    (h₃.trans (max_le (by linarith only [h₂]) le_rfl))
    (h₄.trans (max_le (by linarith only [h₁]) le_rfl))⟩

/-- A maximizing pair has nonnegative limb lengths summing to its distance.
The removed row is recovered from the retained row by a constant shift away
from the pair, and shortening the retained limb preserves the lower triangle
bound for every two outside labels. This is the numerical step of Lemma 4.3.6,
used by the recursive reconstruction. -/
theorem removablePair (hd : FourPoint d s) (ht : t.Valid s)
    (hm : ∀ u : Triple α, u.Valid s → score d u ≤ score d t) :
    let x := limb d t.i t.j t.k
    let y := limb d t.j t.i t.k
    0 ≤ x ∧ 0 ≤ y ∧ x + y = d t.i t.j ∧
      (∀ l ∈ s, l ≠ t.i → l ≠ t.j → d t.i l = d t.j l - y + x) ∧
      ∀ l ∈ s, l ≠ t.i → l ≠ t.j → ∀ m ∈ s, m ≠ t.i → m ≠ t.j →
        d l m ≤ (d t.j l - y) + (d t.j m - y) := by
  have hc := cross hd ht hm
  obtain ⟨a, b, c, _⟩ := ht
  have hji := hd.symm _ b _ a
  dsimp only [limb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hji, hd.triangle _ b _ a _ c]
  · linarith only [hji, hd.triangle _ a _ b _ c]
  · linarith only [hji]
  · intro l hl hi hj
    linarith only [hji, (hc l hl hi hj).2]
  · intro l hl hi hj m hmem mi mj
    have h := hd.quartet _ b _ c _ hl _ hmem
    rcases le_max_iff.mp h with h | h
    · linarith only [hji, h, (hc m hmem mi mj).1]
    · linarith only [hji, h, (hc l hl hi hj).1]

/-! ### Boundary checks -/

private def discrete (i j : ℕ) : ℚ := if i = j then 0 else 1

private example : FourPoint discrete [0, 1, 2, 3] := by
  constructor <;> intros <;> simp only [discrete] <;> grind

-- All scores tie. Repeating a label does not create a third distinct label.
private example : findTriple discrete [0, 1, 2] = some ⟨0, 1, 2⟩ := by decide +kernel
private example : findTriple discrete [0, 1, 0] = none := by decide

-- Three consecutive points on a line give the middle point a zero limb.
private example : limb (fun i j : ℕ => (i - j + (j - i) : ℕ)) 1 0 2 = 0 := by decide +kernel

-- Opposite vertices of the unit square in the cycle metric have distance two.
private example : ¬ FourPoint (fun i j : ℕ =>
    if i = j then 0 else if i % 2 = j % 2 then 2 else 1) [0, 1, 2, 3] := by
  intro h
  have hbad := h.quartet 0 (by decide) 2 (by decide) 1 (by decide) 3 (by decide)
  exact absurd hbad (by decide +kernel)

end Cslib.Algorithms.Lean.TreeReconstruction
