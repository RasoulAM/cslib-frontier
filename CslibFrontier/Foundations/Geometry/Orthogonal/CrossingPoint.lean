/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal
import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell

/-!
# Computing proper transverse crossings

Two lattice segments that cross transversely in perpendicular coordinate directions meet at
a lattice point. The crossing point can be computed by strict integer interval tests.
-/

public section

namespace Cslib.Orthogonal

/-- The intersection of a horizontal and a vertical segment when it lies strictly inside both.
The result is symmetric in the choice of which segment is horizontal. -/
def crossingPoint (a b c d : Point) : Option Point :=
  if a.2 = b.2 ∧ c.1 = d.1 ∧
      min a.1 b.1 < c.1 ∧ c.1 < max a.1 b.1 ∧ min c.2 d.2 < a.2 ∧ a.2 < max c.2 d.2 then
    some (c.1, a.2)
  else if a.1 = b.1 ∧ c.2 = d.2 ∧
      min c.1 d.1 < a.1 ∧ a.1 < max c.1 d.1 ∧ min a.2 b.2 < c.2 ∧ c.2 < max a.2 b.2 then
    some (a.1, c.2)
  else none

/-- The integer check gives exactly the continuous transverse intersections. -/
theorem crossingPoint_eq_some_iff {a b c d p : Point} :
    crossingPoint a b c d = some p ↔ Transverse a b c d (realPoint p) := by
  unfold crossingPoint
  simp only [Transverse, realPoint, Prod.mk.injEq, Int.cast_inj]
  split_ifs with h₁ h₂
  · obtain ⟨hay, hcx, hxl, hxu, hyl, hyu⟩ := h₁
    have hax : a.1 ≠ b.1 := by omega
    constructor
    · intro hp
      cases Option.some.inj hp
      exact Or.inl ⟨hay, hcx, ⟨rfl, rfl⟩, hxl, hxu, hyl, hyu⟩
    · rintro (⟨_, _, hp, _⟩ | ⟨heq, _⟩)
      · exact congrArg some (Prod.ext hp.1.symm hp.2.symm)
      · exact (hax heq).elim
  · obtain ⟨hax, hcy, hxl, hxu, hyl, hyu⟩ := h₂
    have hcx : c.1 ≠ d.1 := by omega
    constructor
    · intro hp
      cases Option.some.inj hp
      exact Or.inr ⟨hax, hcy, ⟨rfl, rfl⟩, hxl, hxu, hyl, hyu⟩
    · rintro (⟨_, heq, _⟩ | ⟨_, _, hp, _⟩)
      · exact (hcx heq).elim
      · exact congrArg some (Prod.ext hp.1.symm hp.2.symm)
  · simp only [false_iff]
    rintro (⟨hax, hcy, _, hxl, hxu, hyl, hyu⟩ | ⟨hax, hcy, _, hxl, hxu, hyl, hyu⟩)
    · exact h₁ ⟨hax, hcy, hxl, hxu, hyl, hyu⟩
    · exact h₂ ⟨hax, hcy, hxl, hxu, hyl, hyu⟩

/-- Every real transverse intersection is the embedding of the computed lattice point. -/
theorem transverse_iff_crossingPoint {a b c d : Point} {q : ℝ × ℝ} :
    Transverse a b c d q ↔ ∃ p, crossingPoint a b c d = some p ∧ q = realPoint p := by
  refine ⟨?_, fun ⟨_, h, hq⟩ => hq.symm ▸ crossingPoint_eq_some_iff.mp h⟩
  intro h
  rcases h with ⟨ha, hc, hq, hl, hu, hv, hw⟩ | ⟨ha, hc, hq, hl, hu, hv, hw⟩
  · exact ⟨(c.1, a.2), crossingPoint_eq_some_iff.mpr (Or.inl ⟨ha, hc, rfl, hl, hu, hv, hw⟩), hq⟩
  · exact ⟨(a.1, c.2), crossingPoint_eq_some_iff.mpr (Or.inr ⟨ha, hc, rfl, hl, hu, hv, hw⟩), hq⟩

/-- A transverse crossing belongs to both closed real segments. -/
theorem Transverse.mem_segments {a b c d : Point} {p : ℝ × ℝ}
    (h : Transverse a b c d p) : p ∈ segment a b ∧ p ∈ segment c d := by
  rcases h with ⟨ha, hc, rfl, hxl, hxu, hyl, hyu⟩ | ⟨ha, hc, rfl, hxl, hxu, hyl, hyu⟩
  · exact ⟨(realPoint_mem_segment_iff (p := (c.1, a.2)) (Or.inr ha)).mpr (by omega),
      (realPoint_mem_segment_iff (p := (c.1, a.2)) (Or.inl hc)).mpr (by omega)⟩
  · exact ⟨(realPoint_mem_segment_iff (p := (a.1, c.2)) (Or.inl ha)).mpr (by omega),
      (realPoint_mem_segment_iff (p := (a.1, c.2)) (Or.inr hc)).mpr (by omega)⟩

/-- Common translation of both segments translates their computed crossing point. -/
theorem crossingPoint_add (v a b c d : Point) :
    crossingPoint (a + v) (b + v) (c + v) (d + v) =
      (crossingPoint a b c d).map (· + v) := by
  have hx : StrictMono (fun x : ℤ => x + v.1) := fun _ _ h => add_lt_add_left h _
  have hy : StrictMono (fun y : ℤ => y + v.2) := fun _ _ h => add_lt_add_left h _
  simp only [crossingPoint, Prod.fst_add, Prod.snd_add, add_right_cancel_iff,
    ← hx.monotone.map_min, ← hx.monotone.map_max, ← hy.monotone.map_min, ← hy.monotone.map_max,
    add_lt_add_iff_right]
  split_ifs <;> rfl

/-- A transverse crossing persists under common translation of both segments. -/
theorem Transverse.translate {a b c d : Point} {p : ℝ × ℝ} (h : Transverse a b c d p) (v : Point) :
    Transverse (a + v) (b + v) (c + v) (d + v) (p + realPoint v) := by
  obtain ⟨q, hq, rfl⟩ := transverse_iff_crossingPoint.mp h
  rw [← realPoint_add]
  apply crossingPoint_eq_some_iff.mp
  rw [crossingPoint_add, hq, Option.map_some]

private example : crossingPoint (-1, 0) (1, 0) (0, -1) (0, 1) = some (0, 0) := by
  decide

private example : crossingPoint (0, 0) (1, 0) (0, -1) (0, 1) = none := by
  decide

end Cslib.Orthogonal
