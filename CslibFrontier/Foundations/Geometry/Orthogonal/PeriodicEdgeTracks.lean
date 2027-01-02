/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicPortColumns
public import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import Mathlib.Tactic.Linarith

/-! # Private rows and columns for periodic edge routes

Two private rows accommodate a change of row at a horizontal seam. A private column
above the reserved vertex blocks in column order carries the vertical portion of an
edge crossing a vertical seam. Different translated copies can share a track coordinate
only when they use the same protoedge and are in the same period along that axis.

This is the edge-indexing step of the construction for [Tromino2025, Theorem 2.1]. -/

public section

namespace Cslib.Orthogonal.PeriodicEdgeTracks

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- The integer side length of a cell, including space for all tracks and the empty graph. -/
@[expose] def period (G : PeriodicGraph V d) : ℕ :=
  16 * (G.vertices.length + G.edges.length + 1)

/-- One of the two private rows of a protoedge. -/
@[expose] def trackRow (i : Fin G.edges.length) (upper : Bool) : ℕ :=
  6 + 4 * i.val + upper.toNat

/-- The private column of a protoedge that crosses a vertical seam. -/
@[expose] def gateColumn (G : PeriodicGraph V d) (i : Fin G.edges.length) : ℕ :=
  3 * G.vertices.length + 2 * G.edges.length + 4 + 2 * i.val

/-- Track rows lie above the port row and strictly inside the period square. -/
theorem trackRow_bounds (i : Fin G.edges.length) (b : Bool) :
    3 < trackRow i b ∧ trackRow i b < period G := by
  have hi := i.isLt
  cases b <;> simp only [trackRow, period, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Gate columns lie past all port columns and strictly inside the period square. -/
theorem gateColumn_bounds (G : PeriodicGraph V d) (i : Fin G.edges.length) :
    2 + 3 * G.vertices.length + 2 * G.edges.length < gateColumn G i ∧
      gateColumn G i < period G := by
  have hi := i.isLt
  unfold gateColumn period
  omega

private theorem base_coordinate_eq {n a b : ℕ} (ha : a < n) (hb : b < n)
    {z w : ℤ} (he : (a : ℤ) + z * n = b + w * n) : a = b := by
  have h := congrArg (· % (n : ℤ)) he
  rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

private theorem shift_eq {n : ℕ} (hn : 0 < n) {a z w : ℤ}
    (he : a + z * n = a + w * n) : z = w :=
  mul_right_cancel₀ (by exact_mod_cast hn.ne') (add_left_cancel he)

/-- Equal translated row coordinates determine the edge, the lower or upper row, and
the period address along the vertical axis. -/
theorem trackRow_translate_injective {i j : Fin G.edges.length} {b c : Bool} {z w : ℤ}
    (h : (trackRow i b : ℤ) + z * period G = (trackRow j c : ℤ) + w * period G) :
    i = j ∧ b = c ∧ z = w := by
  have hrow := base_coordinate_eq (trackRow_bounds i b).2 (trackRow_bounds j c).2 h
  have haddr := shift_eq (by simp [period]) (hrow ▸ h)
  have hij : i = j := Fin.ext (by
    cases b <;> cases c <;>
      simp only [trackRow, Bool.toNat_false, Bool.toNat_true] at hrow <;> omega)
  refine ⟨hij, ?_, haddr⟩
  rw [hij] at hrow
  cases b <;> cases c <;> simp_all [trackRow]

/-- Equal translated gate columns determine the edge and its horizontal period address. -/
theorem gateColumn_translate_injective {i j : Fin G.edges.length} {z w : ℤ}
    (h : (gateColumn G i : ℤ) + z * period G = (gateColumn G j : ℤ) + w * period G) :
    i = j ∧ z = w := by
  have hcol := base_coordinate_eq (gateColumn_bounds G i).2 (gateColumn_bounds G j).2 h
  refine ⟨Fin.ext (by unfold gateColumn at hcol; omega), ?_⟩
  exact shift_eq (by simp [period]) (hcol ▸ h)

/-- A translated gate column never coincides with a translated incidence port column. -/
theorem gateColumn_ne_portColumn [DecidableEq V] (hG : G.IsWellFormed)
    (e : Fin G.edges.length) (i : PeriodicGraph.Incidence (Fin G.edges.length)) (z w : ℤ) :
    (gateColumn G e : ℤ) + z * period G ≠
      PeriodicPortColumns.portColumn G i + w * period G := by
  intro h
  have hport := (PeriodicPortColumns.portColumn_bounds hG i).2
  have hgate := gateColumn_bounds G e
  have hp : PeriodicPortColumns.portColumn G i < period G := lt_trans hport (hgate.1.trans hgate.2)
  have he := base_coordinate_eq hgate.2 hp h
  omega

private noncomputable def sourceColumn [DecidableEq V] (i : Fin G.edges.length) : ℤ :=
  PeriodicPortColumns.portColumn G ⟨i, false⟩

private noncomputable def targetColumn [DecidableEq V] (i : Fin G.edges.length) : ℤ :=
  PeriodicPortColumns.portColumn G ⟨i, true⟩

private theorem portColumn_source_ne_target [DecidableEq V] (hG : G.IsWellFormed)
    (i : Fin G.edges.length) : PeriodicPortColumns.portColumn G ⟨i, false⟩ ≠
      PeriodicPortColumns.portColumn G ⟨i, true⟩ := fun h =>
  Bool.false_ne_true (congrArg PeriodicGraph.Incidence.atTarget
    (PeriodicPortColumns.portColumn_injective hG h))

/-- The route between two incidence ports, using the edge's private rows and gate column.
A horizontal seam may insert one vertical step on the seam so the two horizontal pieces
use different rows. A vertical seam uses the private gate column. -/
noncomputable def core [DecidableEq V] (i : Fin G.edges.length) (step : Point) : Route :=
  let M : ℤ := period G
  let sx := sourceColumn i
  let tx := targetColumn i
  let start : Point := (sx, 3)
  let finish : Point := (tx + M * step.1, 3 + M * step.2)
  let low : ℤ := trackRow i false
  let high : ℤ := trackRow i true
  let gate : ℤ := gateColumn G i
  match step with
  | (0, 0) => [start, (sx, low), (tx, low), finish]
  | (1, 0) =>
    if tx < sx then [start, (sx, low), (M + tx, low), finish]
    else [start, (sx, low), (M, low), (M, high), (M + tx, high), finish]
  | (-1, 0) =>
    if sx < tx then [start, (sx, low), (tx - M, low), finish]
    else [start, (sx, low), (0, low), (0, high), (tx - M, high), finish]
  | (0, 1) => [start, (sx, high), (gate, high), (gate, M + low), (tx, M + low), finish]
  | (0, -1) => [start, (sx, low), (gate, low), (gate, high - M), (tx, high - M), finish]
  | _ => [start, (sx, low), (finish.1, low), finish]

/-- Each core joins its two original incidence ports across the prescribed cell offset. -/
theorem core_endpoints [DecidableEq V] (i : Fin G.edges.length) (step : Point) :
    (core i step).head? = some ((PeriodicPortColumns.portColumn G ⟨i, false⟩ : ℤ), 3) ∧
    (core i step).getLast? =
      some ((PeriodicPortColumns.portColumn G ⟨i, true⟩ : ℤ) + period G * step.1,
        3 + period G * step.2) := by
  unfold core sourceColumn targetColumn
  dsimp only
  split
  all_goals first | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩)

/-- For a local cell offset, every segment of the core is properly axis aligned. -/
theorem core_orthogonal [DecidableEq V] (hG : G.IsWellFormed) (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) : IsOrthogonal (core i step) := by
  have hs := PeriodicPortColumns.portColumn_bounds hG ⟨i, false⟩
  have ht := PeriodicPortColumns.portColumn_bounds hG ⟨i, true⟩
  have hgate := gateColumn_bounds G i
  have hl := trackRow_bounds i false
  have hh := trackRow_bounds i true
  have hne := portColumn_source_ne_target hG i
  have hrow : trackRow i true = trackRow i false + 1 := rfl
  rcases hstep with rfl | hstep
  · simp only [core, Prod.zero_eq_mk, sourceColumn, targetColumn, mul_zero, add_zero,
      IsOrthogonal, List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false]
    intro e he
    rcases he with rfl | rfl | rfl <;>
      simp [AxisAligned] <;> omega
  · rcases hstep with rfl | rfl | rfl | rfl
    all_goals simp only [core, sourceColumn, targetColumn, mul_zero, add_zero, mul_one, mul_neg_one]
    all_goals try split
    all_goals
      simp only [IsOrthogonal, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
      intro e he
      repeat' rcases he with rfl | he
      all_goals simp [AxisAligned]
      all_goals omega

private theorem core_points_in_cell_span [DecidableEq V] (hG : G.IsWellFormed)
    (i : Fin G.edges.length) (step : Point) (hstep : step = 0 ∨ UnitVector step) :
    ∀ p ∈ core i step,
      min 0 ((period G : ℤ) * step.1) ≤ p.1 ∧
      p.1 ≤ period G + max 0 ((period G : ℤ) * step.1) ∧
      min 0 ((period G : ℤ) * step.2) ≤ p.2 ∧
      p.2 ≤ period G + max 0 ((period G : ℤ) * step.2) := by
  have hs := PeriodicPortColumns.portColumn_bounds hG ⟨i, false⟩
  have ht := PeriodicPortColumns.portColumn_bounds hG ⟨i, true⟩
  have hg := gateColumn_bounds G i
  have hl := trackRow_bounds i false
  have hh := trackRow_bounds i true
  have hM : 0 ≤ (period G : ℤ) := by omega
  rcases hstep with rfl | hp
  · simp only [Prod.zero_eq_mk, core, sourceColumn, targetColumn, mul_zero, add_zero,
      min_self, max_self, List.mem_cons, List.not_mem_nil, or_false]
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  · rcases hp with rfl | rfl | rfl | rfl
    all_goals simp only [core, sourceColumn, targetColumn, mul_zero, add_zero, mul_one, mul_neg_one]
    all_goals try split
    all_goals
      simp only [min_self, max_self, add_zero, List.mem_cons, List.not_mem_nil, or_false]
      intro p hp
      repeat' rcases hp with rfl | hp
      all_goals omega

/-- The displacement of each core segment is strictly less than one period along either axis.
In a horizontal seam route, the test on the two port columns splits the horizontal run
precisely when it would span at least one period. -/
theorem core_segment_span [DecidableEq V] (hG : G.IsWellFormed) (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) {a b : Point}
    (he : (a, b) ∈ (core i step).consecutivePairs) :
    |b.1 - a.1| < (period G : ℤ) ∧ |b.2 - a.2| < (period G : ℤ) := by
  have hs := PeriodicPortColumns.portColumn_bounds hG ⟨i, false⟩
  have ht := PeriodicPortColumns.portColumn_bounds hG ⟨i, true⟩
  have hg := gateColumn_bounds G i
  have hl := trackRow_bounds i false
  have hh := trackRow_bounds i true
  have hrow : trackRow i true = trackRow i false + 1 := rfl
  have hM : 1 < period G := by unfold period; omega
  rcases hstep with rfl | hstep
  · simp only [Prod.zero_eq_mk, core, sourceColumn, targetColumn, mul_zero, add_zero,
      List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he <;> cases he <;> simp only [abs_lt] <;> omega
  · rcases hstep with rfl | rfl | rfl | rfl
    all_goals
      simp only [core, sourceColumn, targetColumn, mul_zero, add_zero, mul_one, mul_neg_one] at he
    all_goals try split at he
    all_goals
      simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at he
      repeat' (first
        | cases he <;> simp only [abs_lt] <;> omega
        | rcases he with he | he)

/-- A local core stays in the union of the two closed endpoint cells. -/
theorem core_support_in_endpoint_cells [DecidableEq V] (hG : G.IsWellFormed)
    (i : Fin G.edges.length) (step : Point) (hstep : step = 0 ∨ UnitVector step)
    {p : ℝ × ℝ} (hp : p ∈ support (core i step)) :
    (0 ≤ p.1 ∧ p.1 ≤ period G ∧ 0 ≤ p.2 ∧ p.2 ≤ period G) ∨
      ((period G : ℝ) * step.1 ≤ p.1 ∧ p.1 ≤ (period G : ℝ) * step.1 + period G ∧
        (period G : ℝ) * step.2 ≤ p.2 ∧ p.2 ≤ (period G : ℝ) * step.2 + period G) := by
  have h := support_bounds_of_points (core_points_in_cell_span hG i step hstep) hp
  simp only [Int.cast_min, Int.cast_max, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_zero] at h
  rcases hstep with rfl | hstep
  · left
    simpa using h
  · have hM : (0 : ℝ) ≤ period G := Nat.cast_nonneg _
    rcases hstep with rfl | rfl | rfl | rfl
    all_goals
      simp only [Int.cast_zero, Int.cast_one, Int.cast_neg,
        mul_zero, mul_one, mul_neg, add_zero, zero_add, min_self, max_self, neg_add_cancel,
        min_eq_left hM, max_eq_right hM, min_eq_right (neg_nonpos.mpr hM),
        max_eq_left (neg_nonpos.mpr hM)] at h ⊢
    · by_cases hx : p.1 ≤ period G
      · left
        exact ⟨h.1, hx, h.2.2.1, h.2.2.2⟩
      · right
        exact ⟨le_of_not_ge hx, h.2.1, h.2.2.1, h.2.2.2⟩
    · by_cases hx : 0 ≤ p.1
      · left
        exact ⟨hx, h.2.1, h.2.2.1, h.2.2.2⟩
      · right
        exact ⟨h.1, le_of_not_ge hx, h.2.2.1, h.2.2.2⟩
    · by_cases hy : p.2 ≤ period G
      · left
        exact ⟨h.1, h.2.1, h.2.2.1, hy⟩
      · right
        exact ⟨h.1, h.2.1, le_of_not_ge hy, h.2.2.2⟩
    · by_cases hy : 0 ≤ p.2
      · left
        exact ⟨h.1, h.2.1, hy, h.2.2.2⟩
      · right
        exact ⟨h.1, h.2.1, h.2.2.1, le_of_not_ge hy⟩

/-- The track core is simple for each local displacement, including a loop whose two
ends belong to the same vertex block. -/
theorem core_simple [DecidableEq V] (hG : G.IsWellFormed) (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) : IsSimple (core i step) := by
  have hs := PeriodicPortColumns.portColumn_bounds hG ⟨i, false⟩
  have ht := PeriodicPortColumns.portColumn_bounds hG ⟨i, true⟩
  have hg := gateColumn_bounds G i
  have hl := trackRow_bounds i false
  have hh := trackRow_bounds i true
  have hne := portColumn_source_ne_target hG i
  have hrow : trackRow i true = trackRow i false + 1 := rfl
  rcases hstep with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [core, Prod.zero_eq_mk, sourceColumn, targetColumn, mul_zero, add_zero,
      mul_one, mul_neg_one, sub_eq_add_neg,
      add_comm (period G : ℤ) (PeriodicPortColumns.portColumn G ⟨i, true⟩ : ℤ)]
    try split
  all_goals
    apply isSimple_of_segmentContactCheck
    · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
        and_true, true_and, not_false_eq_true, Prod.mk.injEq]
      omega
    · simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      repeat' apply And.intro
      all_goals
        intro h
        first
        | exact (h rfl).elim
        | rcases lt_or_gt_of_ne hne with horder | horder <;>
            simp (disch := omega) only [segmentContactCheck, decide_eq_true_eq,
              consecutiveContact, Prod.mk.injEq, min_self, max_self, min_eq_left, min_eq_right,
              max_eq_left, max_eq_right, true_and, and_true, ite_eq_left, ite_eq_right, ite_true,
              List.mem_singleton, List.not_mem_nil, and_false, or_false, or_true, lt_irrefl,
              false_or]
          all_goals omega

private theorem row_eq_of_port_strip {M y : ℝ} (hM : 0 ≤ M) (z t : ℤ)
    (hlo : M * t + 3 ≤ y) (hhi : y ≤ M * t + M)
    (hslo : M * z + 1 ≤ y) (hshi : y ≤ M * z + 3) : y = M * t + 3 := by
  rcases lt_trichotomy z t with h | rfl | h
  · have hzt : (z : ℝ) ≤ t := by exact_mod_cast h.le
    have hshift : M * z + 3 ≤ M * t + 3 := by
      linarith only [mul_le_mul_of_nonneg_left hzt hM]
    exact le_antisymm (hshi.trans hshift) hlo
  · exact le_antisymm hshi hlo
  · have htz : (t : ℝ) + 1 ≤ z := by exact_mod_cast (show t + 1 ≤ z by omega)
    have hshift := mul_le_mul_of_nonneg_left htz hM
    exfalso
    linarith only [hshift, hhi, hslo]

private theorem segment_port_strip_contact {a b : Point} {p : ℝ × ℝ} {M : ℝ}
    (hM : 0 ≤ M) (z t : ℤ) (haxis : a.1 = b.1 ∨ a.2 = b.2) (hp : p ∈ segment a b)
    (hstrip : M * z + 1 ≤ p.2 ∧ p.2 ≤ M * z + 3)
    (ha : M * t + 3 ≤ (a.2 : ℝ)) (ha' : (a.2 : ℝ) ≤ M * t + M)
    (hb : M * t + 3 ≤ (b.2 : ℝ)) (hb' : (b.2 : ℝ) ≤ M * t + M)
    (hstrict : M * t + 3 < (a.2 : ℝ) ∨ M * t + 3 < (b.2 : ℝ)) :
    (p = realPoint a ∨ p = realPoint b) ∧ p.2 = M * t + 3 := by
  obtain ⟨hx, hy⟩ := mem_segment_bounds hp
  rw [Set.mem_uIcc] at hy
  have hlo : M * t + 3 ≤ p.2 := hy.elim (ha.trans ·.1) (hb.trans ·.1)
  have hhi : p.2 ≤ M * t + M := hy.elim (·.2.trans hb') (·.2.trans ha')
  have hrow := row_eq_of_port_strip hM z t hlo hhi hstrip.1 hstrip.2
  refine ⟨?_, hrow⟩
  rcases haxis with hv | hh
  · have hxp : p.1 = (a.1 : ℝ) := by simpa only [hv, Set.uIcc_self, Set.mem_singleton_iff] using hx
    rcases hy with hy | hy
    · left
      exact Prod.ext hxp (le_antisymm (hrow.le.trans ha) hy.1)
    · right
      exact Prod.ext (by simpa only [realPoint, hv] using hxp) (le_antisymm (hrow.le.trans hb) hy.1)
  · have hy' : (a.2 : ℝ) ≤ p.2 := hy.elim (·.1) fun hy => by simpa only [hh] using hy.1
    have hstrict' : M * t + 3 < (a.2 : ℝ) := hstrict.elim id fun ht => by simpa only [hh] using ht
    exact False.elim (not_lt_of_ge (hy'.trans hrow.le) hstrict')

/-- A track core has at least one segment for every cell displacement. -/
theorem core_length [DecidableEq V] (i : Fin G.edges.length) (step : Point) :
    2 ≤ (core i step).length := by
  unfold core
  split <;> dsimp only
  all_goals
    first
    | simp only [List.length_cons, List.length_nil]; decide
    | split <;> simp

/-- A core can enter a translated vertex strip only at an incidence port or on the
private gate column that passes the vertex blocks during a vertical seam crossing. -/
theorem core_port_strip_contact [DecidableEq V]
    (i : Fin G.edges.length) (step : Point) (hstep : step = 0 ∨ UnitVector step)
    {p : ℝ × ℝ} (hp : p ∈ support (core i step)) (z : ℤ)
    (hstrip : (period G : ℝ) * z + 1 ≤ p.2 ∧ p.2 ≤ (period G : ℝ) * z + 3) :
    p = realPoint ((PeriodicPortColumns.portColumn G ⟨i, false⟩ : ℤ), 3) ∨
      p = realPoint ((PeriodicPortColumns.portColumn G ⟨i, true⟩ : ℤ) + period G * step.1,
        3 + period G * step.2) ∨ p.1 = gateColumn G i := by
  have hM : (0 : ℝ) ≤ period G := Nat.cast_nonneg _
  have hlow : (3 : ℝ) < trackRow i false ∧ (trackRow i false : ℝ) < period G := by
    exact_mod_cast trackRow_bounds i false
  have hhigh : (3 : ℝ) < trackRow i true ∧ (trackRow i true : ℝ) < period G := by
    exact_mod_cast trackRow_bounds i true
  have hlowInt : (3 : ℤ) < trackRow i false ∧ (trackRow i false : ℤ) < period G := by
    exact_mod_cast trackRow_bounds i false
  have hhighInt : (3 : ℤ) < trackRow i true ∧ (trackRow i true : ℤ) < period G := by
    exact_mod_cast trackRow_bounds i true
  obtain ⟨e, he, hpe⟩ := mem_support_segment (core_length i step) hp
  let source : Point := (PeriodicPortColumns.portColumn G ⟨i, false⟩, 3)
  let target : Point := (PeriodicPortColumns.portColumn G ⟨i, true⟩ + period G * step.1,
    3 + period G * step.2)
  let row (y : ℤ) : ℤ := if y < 0 then -1 else if (period G : ℤ) ≤ y then 1 else 0
  let segmentRow := row e.1.2
  change p = realPoint source ∨ p = realPoint target ∨ p.1 = gateColumn G i
  have hgeometry :
      p.1 = gateColumn G i ∨ ∃ t : ℤ,
        (e.1.1 = e.2.1 ∨ e.1.2 = e.2.2) ∧
        (period G : ℝ) * t + 3 ≤ (e.1.2 : ℝ) ∧ (e.1.2 : ℝ) ≤ (period G : ℝ) * t + period G ∧
        (period G : ℝ) * t + 3 ≤ (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (period G : ℝ) * t + period G ∧
        ((period G : ℝ) * t + 3 < (e.1.2 : ℝ) ∨ (period G : ℝ) * t + 3 < (e.2.2 : ℝ)) ∧
        ((e.1.2 : ℝ) = (period G : ℝ) * t + 3 → e.1 = source ∨ e.1 = target) ∧
        ((e.2.2 : ℝ) = (period G : ℝ) * t + 3 → e.2 = source ∨ e.2 = target) := by
    rcases hstep with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [core, Prod.zero_eq_mk, sourceColumn, targetColumn, mul_zero, add_zero, mul_one,
        mul_neg_one, sub_eq_add_neg,
        add_comm (period G : ℤ) (PeriodicPortColumns.portColumn G ⟨i, true⟩ : ℤ)] at he
      try split at he
    all_goals
      simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
      repeat' rcases he with rfl | he
    all_goals
      first
      | exact Or.inl (mem_vertical.mp (by
          simpa only [segment, realPoint, Int.cast_natCast, Int.cast_add, Int.cast_neg]
            using hpe)).1
      | refine Or.inr ⟨segmentRow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · first | exact Or.inl rfl | exact Or.inr rfl
        -- Other core segments stay entirely above the ports in one row of cells.
        all_goals
          simp (disch := omega) only [segmentRow, row, ite_eq_left, ite_eq_right, Int.cast_zero,
            Int.cast_one, Int.cast_ofNat, Int.cast_natCast, Int.cast_neg, Int.cast_add, mul_zero,
            mul_one, mul_neg, zero_add]
          solve
          | linarith only [hlow.1, hlow.2, hhigh.1, hhigh.2]
          | left
            linarith only [hlow.1, hhigh.1]
          | right
            linarith only [hlow.1, hhigh.1]
          | intro _
            left
            simp only [source]
          | intro _
            right
            simp only [target, Prod.zero_eq_mk, mul_zero, mul_one, mul_neg_one, add_zero]
          | intro h
            exfalso
            linarith only [h, hlow.1, hhigh.1]
  rcases hgeometry with hgate | ⟨t, ha, ha₀, ha₁, hb₀, hb₁, hs, hsource, htarget⟩
  · exact Or.inr (Or.inr hgate)
  obtain ⟨hp, hy⟩ := segment_port_strip_contact hM z t ha hpe hstrip ha₀ ha₁ hb₀ hb₁ hs
  rcases hp with rfl | rfl
  · exact (hsource hy).imp (congrArg realPoint) (Or.inl ∘ congrArg realPoint)
  · exact (htarget hy).imp (congrArg realPoint) (Or.inl ∘ congrArg realPoint)

private def horizontalCell (step : Point) (upper : Bool) : ℤ :=
  if step.2 = 1 ∧ upper = false then 1
  else if step.2 = -1 ∧ upper = true then -1
  else 0

private theorem core_horizontal_track [DecidableEq V] (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) {e : Point × Point}
    (he : e ∈ (core i step).consecutivePairs) (hh : e.1.2 = e.2.2) :
    ∃ u : Bool, e.1.2 = trackRow i u + horizontalCell step u * period G := by
  have hlo := trackRow_bounds i false
  have hhi := trackRow_bounds i true
  have hrow : trackRow i true = trackRow i false + 1 := rfl
  rcases hstep with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [core, Prod.zero_eq_mk, sourceColumn, targetColumn, mul_zero, add_zero, mul_one,
      mul_neg_one] at he
    try split at he
  all_goals
    simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at he
    repeat' rcases he with rfl | he
  all_goals
    dsimp only at hh
    solve
    | omega
    | refine ⟨false, ?_⟩
      simp [horizontalCell, sub_eq_add_neg, add_comm]
    | refine ⟨true, ?_⟩
      simp [horizontalCell, sub_eq_add_neg, add_comm]

private theorem core_horizontal_eq_of_row [DecidableEq V] (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) {e f : Point × Point}
    (he : e ∈ (core i step).consecutivePairs) (hf : f ∈ (core i step).consecutivePairs)
    (hh : e.1.2 = e.2.2) (hh' : f.1.2 = f.2.2) (hrow : e.1.2 = f.1.2) : e = f := by
  have hlo := trackRow_bounds i false
  have hhi := trackRow_bounds i true
  have hsucc : trackRow i true = trackRow i false + 1 := rfl
  rcases hstep with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [core, Prod.zero_eq_mk, sourceColumn, targetColumn, mul_zero, add_zero, mul_one,
      mul_neg_one] at he hf
    try
      split at he <;> rename_i hsplit <;> simp only [hsplit, ↓reduceIte] at hf
  all_goals
    simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at he hf
    repeat' rcases he with rfl | he
    repeat' rcases hf with rfl | hf
  all_goals
    first
    | rfl
    | dsimp only at hh hh' hrow
      omega

/-- A horizontal track in the lift determines the protoedge, its vertical address, and
the horizontal segment of that protoedge. Horizontal shifts along that track are unrestricted. -/
theorem translated_core_horizontal_track_unique [DecidableEq V]
    (step : Fin G.edges.length → Point) {i j : Fin G.edges.length}
    (hi : step i = 0 ∨ UnitVector (step i)) (hj : step j = 0 ∨ UnitVector (step j))
    {a b c d' : Point} (he : (a, b) ∈ (core i (step i)).consecutivePairs)
    (hf : (c, d') ∈ (core j (step j)).consecutivePairs) (hh : a.2 = b.2) (hh' : c.2 = d'.2)
    {z w : ℤ} (h : a.2 + z * period G = c.2 + w * period G) :
    i = j ∧ z = w ∧ (a, b) = (c, d') := by
  obtain ⟨u, hu⟩ := core_horizontal_track i (step i) hi he hh
  obtain ⟨v, hv⟩ := core_horizontal_track j (step j) hj hf hh'
  rw [hu, hv, add_assoc, ← add_mul, add_assoc, ← add_mul] at h
  obtain ⟨rfl, rfl, hw⟩ := trackRow_translate_injective h
  have hzw : z = w := add_left_cancel hw
  exact ⟨rfl, hzw, core_horizontal_eq_of_row i (step i) hi he hf hh hh' (hu.trans hv.symm)⟩

/-- A translated port column identifies its incidence and its horizontal cell address. -/
theorem portColumn_translate_injective [DecidableEq V] (hG : G.IsWellFormed)
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)} {z w : ℤ}
    (h : (PeriodicPortColumns.portColumn G i : ℤ) + z * period G =
      PeriodicPortColumns.portColumn G j + w * period G) :
    i = j ∧ z = w := by
  have hub (a : PeriodicGraph.Incidence (Fin G.edges.length)) :
      PeriodicPortColumns.portColumn G a < period G :=
    (PeriodicPortColumns.portColumn_bounds hG a).2.trans
      ((gateColumn_bounds G i.edge).1.trans (gateColumn_bounds G i.edge).2)
  have hbase := base_coordinate_eq (hub i) (hub j) h
  exact ⟨PeriodicPortColumns.portColumn_injective hG hbase,
    shift_eq (by simp [period]) (hbase ▸ h)⟩

private theorem translated_column_ne_seam {M a : ℕ} (ha : 0 < a) (ha' : a < M)
    (z w : ℤ) : (a : ℤ) + z * M ≠ w * M := by
  intro h
  have hbase := base_coordinate_eq ha' (ha.trans ha') (show (a : ℤ) + z * M = 0 + w * M by
    simpa only [zero_add] using h)
  omega

/-- Even after translation, a port column cannot coincide with a cell seam. -/
theorem portColumn_translate_ne_seam [DecidableEq V] (hG : G.IsWellFormed)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) (z w : ℤ) :
    (PeriodicPortColumns.portColumn G i : ℤ) + z * period G ≠ w * period G := by
  obtain ⟨hpos, hbound⟩ := PeriodicPortColumns.portColumn_bounds hG i
  have hg := gateColumn_bounds G i.edge
  exact translated_column_ne_seam hpos (hbound.trans (hg.1.trans hg.2)) z w

/-- Even after translation, a gate column cannot coincide with a cell seam. -/
theorem gateColumn_translate_ne_seam (G : PeriodicGraph V d) (i : Fin G.edges.length) (z w : ℤ) :
    (gateColumn G i : ℤ) + z * period G ≠ w * period G := by
  have hg := gateColumn_bounds G i
  exact translated_column_ne_seam (by omega) hg.2 z w

/-- Inside one local core, a vertical column can carry at most one segment. -/
theorem core_vertical_eq_of_column [DecidableEq V] (hG : G.IsWellFormed) (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) {a b c d' : Point}
    (he : (a, b) ∈ (core i step).consecutivePairs) (hf : (c, d') ∈ (core i step).consecutivePairs)
    (hv : a.1 = b.1) (hv' : c.1 = d'.1) (hcol : a.1 = c.1) : (a, b) = (c, d') := by
  suffices unique : ∀ (e f : Point × Point), e ∈ (core i step).consecutivePairs →
      f ∈ (core i step).consecutivePairs → e.1.1 = e.2.1 → f.1.1 = f.2.1 →
      e.1.1 = f.1.1 → e = f from unique (a, b) (c, d') he hf hv hv' hcol
  clear he hf hv hv' hcol a b c d'
  intro e f he hf hv hv' hcol
  have hs := PeriodicPortColumns.portColumn_bounds hG ⟨i, false⟩
  have ht := PeriodicPortColumns.portColumn_bounds hG ⟨i, true⟩
  have hg := gateColumn_bounds G i
  have hne := portColumn_source_ne_target hG i
  rcases hstep with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [core, Prod.zero_eq_mk, sourceColumn, targetColumn, mul_zero, add_zero, mul_one,
      mul_neg_one] at he hf
    try
      split at he <;> rename_i hsplit <;> simp only [hsplit, ↓reduceIte] at hf
  all_goals
    simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at he hf
    repeat' rcases he with rfl | he
    repeat' rcases hf with rfl | hf
  all_goals
    first
    | rfl
    | dsimp only at hv hv' hcol
      omega

/-- A vertical core segment uses an incidence column, a private gate, or a horizontal
cell seam. On a seam, its vertical span is exactly the gap between its two track rows. -/
theorem core_vertical_column [DecidableEq V] (hG : G.IsWellFormed) (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) {a b : Point}
    (he : (a, b) ∈ (core i step).consecutivePairs) (hv : a.1 = b.1) :
    (∃ target : Bool, a.1 = PeriodicPortColumns.portColumn G ⟨i, target⟩ +
        (if target then step.1 else 0) * period G) ∨
      a.1 = gateColumn G i ∨
      (a.1 = (if step.1 = 1 then 1 else 0) * (period G : ℤ) ∧
        a.2 = trackRow i false ∧ b.2 = trackRow i true) := by
  have hs := PeriodicPortColumns.portColumn_bounds hG ⟨i, false⟩
  have ht := PeriodicPortColumns.portColumn_bounds hG ⟨i, true⟩
  have hg := gateColumn_bounds G i
  have hne := portColumn_source_ne_target hG i
  rcases hstep with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [core, Prod.zero_eq_mk, sourceColumn, targetColumn, mul_zero, add_zero, mul_one,
      mul_neg_one] at he
    try split at he
  all_goals
    simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    repeat' rcases he with ⟨rfl, rfl⟩ | he
  all_goals
    dsimp only at hv ⊢
    solve
    | omega
    | left; refine ⟨false, ?_⟩; simp
    | left; refine ⟨true, ?_⟩; simp [sub_eq_add_neg, add_comm]
    | right; right; simp

/-- Every listed point of a local core is a vertical segment endpoint. Except for the
two ports, every listed point is also a horizontal segment endpoint. -/
theorem core_segments_at_listed_point [DecidableEq V] (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) {p : Point} (hp : p ∈ core i step) :
    (∃ a b : Point, (a, b) ∈ (core i step).consecutivePairs ∧ a.1 = b.1 ∧ (p = a ∨ p = b)) ∧
    (p = ((PeriodicPortColumns.portColumn G ⟨i, false⟩ : ℤ), 3) ∨
      p = ((PeriodicPortColumns.portColumn G ⟨i, true⟩ : ℤ) + period G * step.1,
        3 + period G * step.2) ∨
      ∃ a b : Point, (a, b) ∈ (core i step).consecutivePairs ∧ a.2 = b.2 ∧ (p = a ∨ p = b)) := by
  rcases hstep with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [core, Prod.zero_eq_mk, sourceColumn, targetColumn, mul_zero, add_zero, mul_one,
      mul_neg_one, sub_eq_add_neg,
      add_comm (period G : ℤ) (PeriodicPortColumns.portColumn G ⟨i, true⟩ : ℤ)] at hp ⊢
    try
      split at hp <;> rename_i hsplit <;> simp only [hsplit, ↓reduceIte]
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' rcases hp with rfl | hp
  all_goals
    simp [List.consecutivePairs, or_and_right, exists_or, Prod.mk.injEq]

/-- Horizontal segments lie on track rows and cannot reach a translated port row. -/
theorem core_horizontal_ne_port_row [DecidableEq V] (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) {a b : Point}
    (he : (a, b) ∈ (core i step).consecutivePairs) (hh : a.2 = b.2) (z w : ℤ) :
    a.2 + z * period G ≠ 3 + w * period G := by
  obtain ⟨u, hu⟩ := core_horizontal_track i step hstep he hh
  intro h
  rw [hu, add_assoc, ← add_mul] at h
  have hb := trackRow_bounds i u
  have hbase := base_coordinate_eq hb.2 (hb.1.trans hb.2) h
  omega

end Cslib.Orthogonal.PeriodicEdgeTracks
