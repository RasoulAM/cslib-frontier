/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Topology.Algebra.Affine

/-!
# Finite polygonal routes in the plane

A route has a positive finite number of actual straight real segments in the complex plane.
Segment parameters include all real numbers in `[0,1]`. Simplicity identifies only adjacent
segment endpoints and, for a closed route, its first and last parameter. In particular it
excludes degenerate segments, retracing, tangencies and nonadjacent contacts.

This is original finite geometric infrastructure, with no numerical genus certificate or
topological drawing theorem among its data or hypotheses.

## Main definitions

* `Cslib.Polygonal.Route`: a finite nonempty chain of real planar segments.
* `Cslib.Polygonal.Route.IsSimple`: injectivity except for the intended endpoint closure.
* `Cslib.Polygonal.Route.germ`: the actual outgoing first or last segment vector.
-/

public section

namespace Cslib.Polygonal

/-- A nonempty finite segment chain. `bends + 1` is its number of segments; extra collinear
vertices are permitted. `IsSimple` allows closure only between the first and last parameters. -/
structure Route where
  /-- Number of internal listed points. -/
  bends : ℕ
  /-- Listed points, including both ends. -/
  point : Fin (bends + 2) → ℂ

namespace Route

variable (p : Route)

/-- The number of actual segments. -/
abbrev segments : ℕ := p.bends + 1

/-- First listed point. -/
@[expose] def start : ℂ := p.point 0

/-- Last listed point. -/
@[expose] def finish : ℂ := p.point (Fin.last p.segments)

/-- The endpoint selected by a dart's Boolean end tag. -/
@[expose] def endpoint (b : Bool) : ℂ := if b then p.finish else p.start

/-- The actual `i`-th segment, with its full real affine parameter. -/
@[expose] noncomputable def eval (i : Fin p.segments) (t : ℝ) : ℂ :=
  AffineMap.lineMap (p.point i.castSucc) (p.point i.succ) t

/-- The parameter on the entire chain, identifying successive segment endpoints. -/
@[expose] def position (i : Fin p.segments) (t : ℝ) : ℝ := (i.val : ℝ) + t

/-- A parameter is at one of the two ends of the entire chain. -/
@[expose] def AtEnd (i : Fin p.segments) (t : ℝ) (b : Bool) : Prop :=
  p.position i t = if b then (p.segments : ℝ) else 0

/-- All real points on all listed segments. -/
@[expose] noncomputable def support : Set ℂ :=
  ⋃ i : Fin p.segments, segment ℝ (p.point i.castSucc) (p.point i.succ)

/-- Evaluating a segment at parameter `0` gives its starting listed point. -/
theorem eval_zero (i : Fin p.segments) : p.eval i 0 = p.point i.castSucc :=
  AffineMap.lineMap_apply_zero _ _

/-- Evaluating a segment at parameter `1` gives its ending listed point. -/
theorem eval_one (i : Fin p.segments) : p.eval i 1 = p.point i.succ :=
  AffineMap.lineMap_apply_one _ _

/-- The support of a finite polygonal route is compact. -/
theorem isCompact_support : IsCompact p.support :=
  isCompact_iUnion fun i => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- The support of a finite polygonal route is closed. -/
theorem isClosed_support : IsClosed p.support := p.isCompact_support.isClosed

/-- Every segment parameter belongs to the continuous support. -/
theorem at_mem_support (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    p.eval i t ∈ p.support :=
  Set.mem_iUnion.mpr ⟨i, lineMap_mem_segment ℝ _ _ ht⟩

/-- Every listed point has a closed segment parameter at its integer chain position. -/
theorem point_eval_position (p : Route) (j : Fin (p.segments + 1)) :
    ∃ (i : Fin p.segments) (t : ℝ), t ∈ Set.Icc 0 1 ∧
      p.eval i t = p.point j ∧ p.position i t = (j.val : ℝ) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · refine ⟨Fin.last p.bends, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rw [p.eval_one, Fin.succ_last]
    · simp only [position, segments, Fin.val_last, Nat.cast_add, Nat.cast_one]
  · exact ⟨i, 0, ⟨le_rfl, zero_le_one⟩, p.eval_zero i, add_zero _⟩

/-- Every listed point belongs to the route's continuous support. -/
theorem point_mem_support (k : Fin (p.segments + 1)) : p.point k ∈ p.support := by
  obtain ⟨i, t, ht, he, _⟩ := p.point_eval_position k
  exact he ▸ p.at_mem_support i ht

/-- Membership in the support means membership at an actual real segment parameter. -/
theorem mem_support_iff (z : ℂ) : z ∈ p.support ↔
    ∃ (i : Fin p.segments) (t : ℝ), t ∈ Set.Icc 0 1 ∧ p.eval i t = z := by
  simp only [support, Set.mem_iUnion, segment_eq_image_lineMap, Set.mem_image, eval]

/-- The chain parameter stays in its closed global interval. -/
theorem position_mem (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    p.position i t ∈ Set.Icc 0 (p.segments : ℝ) :=
  ⟨add_nonneg (Nat.cast_nonneg _) ht.1,
    (add_le_add_right ht.2 _).trans (by exact_mod_cast i.isLt)⟩

/-- Equal parameters of two ordered segments describe their common bend. -/
theorem adjacent_of_position_eq {i j : Fin p.segments} (hij : i < j) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : p.position i s = p.position j t) : i.succ = j.castSucc ∧ s = 1 ∧ t = 0 := by
  dsimp only [position] at h
  have hs1 : s = 1 := by cast_linarith [Fin.lt_def.1 hij, hs.2, ht.1]
  have ht0 : t = 0 := by cast_linarith [Fin.lt_def.1 hij, hs.2, ht.1]
  exact ⟨Fin.ext (show i.val + 1 = j.val by cast_linarith [hs1, ht0]), hs1, ht0⟩

/-- Closed segment parameters at the same chain position evaluate to the same point. -/
theorem eval_eq_of_position_eq (i j : Fin p.segments) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : p.position i s = p.position j t) : p.eval i s = p.eval j t := by
  wlog hij : i ≤ j generalizing i j s t with H
  · exact (H j i ht hs h.symm (le_of_not_ge hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [add_left_cancel h]
  · obtain ⟨hk, rfl, rfl⟩ := p.adjacent_of_position_eq hlt hs ht h
    rw [eval_zero, eval_one, hk]

/-- A closed-interval parameter is at the start of the route iff it is time `0` of segment `0`. -/
theorem atEnd_false_iff (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    p.AtEnd i t false ↔ i = 0 ∧ t = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [AtEnd, position, Bool.false_eq_true, ↓reduceIte] at h
    have ht0 : t = 0 := by cast_linarith [ht.1]
    exact ⟨Fin.ext (show i.val = 0 by cast_linarith [ht0]), ht0⟩
  · rintro ⟨rfl, rfl⟩
    simp [AtEnd, position]

/-- A closed-interval parameter is at the finish of the route iff it is time `1` of the last
segment. -/
theorem atEnd_true_iff (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    p.AtEnd i t true ↔ i = Fin.last p.bends ∧ t = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [AtEnd, position, segments, ↓reduceIte] at h
    have ht1 : t = 1 := by cast_linarith [i.isLt, ht.2]
    exact ⟨Fin.ext (show i.val = p.bends by cast_linarith [ht1]), ht1⟩
  · rintro ⟨rfl, rfl⟩
    simp [AtEnd, position, segments]

/-- At the first chain parameter the segment point is the first listed point. -/
theorem at_eq_start (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : p.position i t = 0) : p.eval i t = p.start := by
  obtain ⟨rfl, rfl⟩ := (p.atEnd_false_iff i ht).mp h
  exact p.eval_zero 0

/-- At the last chain parameter the segment point is the last listed point. -/
theorem at_eq_finish (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : p.position i t = p.segments) : p.eval i t = p.finish := by
  obtain ⟨rfl, rfl⟩ := (p.atEnd_true_iff i ht).mp h
  exact p.eval_one (Fin.last p.bends)

/-- The point of a parameter at a selected end is that endpoint. -/
theorem at_eq_endpoint (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (b : Bool) (h : p.AtEnd i t b) : p.eval i t = p.endpoint b := by
  cases b
  exacts [p.at_eq_start i ht h, p.at_eq_finish i ht h]

/-- Equal points have equal global parameters, except for the two ends of a closed route.
This tests the actual continuum of each segment, not only the listed points. -/
@[expose] def IsSimple : Prop :=
  ∀ (i j : Fin p.segments) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    p.eval i s = p.eval j t → p.position i s = p.position j t ∨
      (p.AtEnd i s false ∧ p.AtEnd j t true) ∨
      (p.AtEnd i s true ∧ p.AtEnd j t false)

/-- Two ordered segments of a simple route meet only at their joint bend or, for a closed
route, at the joint between the first and last segments. -/
theorem IsSimple.segment_contact_of_lt {p : Route} (hp : p.IsSimple)
    {i j : Fin p.segments} (hij : i < j) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (h : p.eval i s = p.eval j t) :
    (i.succ = j.castSucc ∧ s = 1 ∧ t = 0) ∨
      (i = 0 ∧ j = Fin.last p.bends ∧ s = 0 ∧ t = 1) := by
  rcases hp i j s t hs ht h with he | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact .inl (p.adjacent_of_position_eq hij hs ht he)
  · obtain ⟨hi, hs⟩ := (p.atEnd_false_iff i hs).mp hi
    obtain ⟨hj, ht⟩ := (p.atEnd_true_iff j ht).mp hj
    exact .inr ⟨hi, hj, hs, ht⟩
  · have hzero := ((p.atEnd_false_iff j ht).mp hj).1
    exact False.elim (Fin.not_lt_zero _ (hzero ▸ hij))

/-- An internal listed point of a simple route identifies its index, including for a loop. -/
theorem IsSimple.point_index_eq_of_interior {p : Route} (hp : p.IsSimple)
    {i j : Fin (p.segments + 1)} (hi₀ : 0 < i.val) (hi₁ : i.val < p.segments)
    (he : p.point i = p.point j) : i = j := by
  obtain ⟨k, s, hs, hki, hpos₁⟩ := p.point_eval_position i
  obtain ⟨l, t, ht, hlj, hpos₂⟩ := p.point_eval_position j
  have heval := hki.trans (he.trans hlj.symm)
  rcases hp k l s t hs ht heval with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact Fin.ext (by exact_mod_cast hpos₁.symm.trans (h.trans hpos₂))
  · have hi' : (i.val : ℝ) = 0 := hpos₁.symm.trans h
    exact False.elim ((show (0 : ℝ) < i.val by exact_mod_cast hi₀).ne' hi')
  · have hi' : (i.val : ℝ) = p.segments := hpos₁.symm.trans h
    exact False.elim ((show (i.val : ℝ) < p.segments by exact_mod_cast hi₁).ne hi')

/-- Every actual segment of a simple route is nondegenerate. -/
theorem IsSimple.segment_ne {p : Route} (hp : p.IsSimple) (i : Fin p.segments) :
    p.point i.castSucc ≠ p.point i.succ := fun heq => by
  rcases hp i i (1 / 3) (2 / 3) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by simp [eval, heq]) with h | ⟨h, -⟩ | ⟨-, h⟩ <;>
    dsimp [position, AtEnd] at h <;> cast_linarith

/-- Outgoing vector of the first segment at the first end, or the reversed last segment
at the last end. Thus loops still have two separately defined geometric germs. -/
@[expose] def germ (b : Bool) : ℂ :=
  if b then p.point (Fin.last p.bends).castSucc - p.finish
  else p.point (0 : Fin p.segments).succ - p.start

/-- A simple route has nonzero outgoing germs at both ends. -/
theorem IsSimple.germ_ne_zero {p : Route} (hp : p.IsSimple) (b : Bool) : p.germ b ≠ 0 := by
  cases b
  · simpa [germ, start, sub_ne_zero] using (hp.segment_ne 0).symm
  · simpa [germ, finish, sub_ne_zero, segments] using hp.segment_ne (Fin.last p.bends)

end Route
end Cslib.Polygonal
