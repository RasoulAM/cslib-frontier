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

end Cslib.Orthogonal.PeriodicEdgeTracks
