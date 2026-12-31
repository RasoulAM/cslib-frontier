/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicPortColumns
import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Vertex fans for the periodic track drawing

For arbitrary degree, the straight spokes spread from the center to distinct ports on
the next row. For degree at most four, orthogonal spokes reach the same ports, with the
fourth spoke leaving the center downward to go around the other three.

The four-spoke table is adapted from the
[Lean companion](https://github.com/edemaine/lean-trominoes/blob/96661a4d0aec857da619478f5f6ac0e3b4011f9c/LeanTrominoes/Graphs/Drawings/Orthogonal/Degree/PeriodicOrthocrossingDegreeFourFans.lean)
to [Tromino2025, Theorem 2.1]. -/

public section

namespace Cslib.Orthogonal.PeriodicPortFans

/-- Orthogonal spokes from `(0,2)` to the four consecutive ports on row three. -/
private def orthogonalSpoke : Fin 4 → Route
  | 0 => [(0, 2), (-1, 2), (-1, 3)]
  | 1 => [(0, 2), (0, 3)]
  | 2 => [(0, 2), (1, 2), (1, 3)]
  | _ => [(0, 2), (0, 1), (2, 1), (2, 3)]

/-- Spoke endpoints in order of increasing port column. -/
private theorem orthogonalSpoke_endpoints (i : Fin 4) :
    (orthogonalSpoke i).head? = some (0, 2) ∧
      (orthogonalSpoke i).getLast? = some ((i.val : ℤ) - 1, 3) := by
  fin_cases i <;> decide +kernel

/-- Every spoke in the four-port table is proper and axis aligned. -/
private theorem orthogonalSpoke_orthogonal (i : Fin 4) : IsOrthogonal (orthogonalSpoke i) := by
  fin_cases i <;> decide +kernel

/-- Each of the four orthogonal spokes is continuously simple. -/
private theorem orthogonalSpoke_simple (i : Fin 4) : IsSimple (orthogonalSpoke i) :=
  isSimple_of_segmentContactCheck (by fin_cases i <;> decide +kernel)
    (by fin_cases i <;> decide +kernel)

private theorem orthogonalSpoke_point_bounds (i : Fin 4) :
    ∀ q ∈ orthogonalSpoke i, -1 ≤ q.1 ∧ q.1 ≤ (max (i.val : ℤ) 1) - 1 ∧
      1 ≤ q.2 ∧ q.2 ≤ 3 := by
  fin_cases i <;> decide +kernel

/-- Each spoke stays in the fan strip. Its right bound depends only on its own port
and the center, so the first spokes also fit in blocks of degree less than four. -/
private theorem orthogonalSpoke_support_bounds (i : Fin 4) {p : ℝ × ℝ}
    (hp : p ∈ support (orthogonalSpoke i)) :
    -1 ≤ p.1 ∧ p.1 ≤ max (i.val : ℝ) 1 - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3 := by
  simpa only [Int.cast_max, Int.cast_natCast, Int.cast_neg, Int.cast_sub, Int.cast_one,
    Int.cast_ofNat] using support_bounds_of_points (orthogonalSpoke_point_bounds i) hp

private theorem orthogonalSpoke_pair_check (i j : Fin 4) :
    i ≠ j → ∀ e ∈ segmentPieces (orthogonalSpoke i), ∀ f ∈ segmentPieces (orthogonalSpoke j),
      segmentContactCheck [(0, 2)] e.1 e.2 f.1 f.2 = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Different orthogonal spokes share only their center. -/
private theorem orthogonalSpoke_pair_contact {i j : Fin 4} (hij : i ≠ j) {p : ℝ × ℝ}
    (hi : p ∈ support (orthogonalSpoke i)) (hj : p ∈ support (orthogonalSpoke j)) :
    p = realPoint (0, 2) := by
  obtain ⟨e, he, hpe⟩ := mem_support_iff_segmentPieces.mp hi
  obtain ⟨f, hf, hpf⟩ := mem_support_iff_segmentPieces.mp hj
  obtain ⟨q, hq, hp⟩ :=
    segmentContactCheck_sound (orthogonalSpoke_pair_check i j hij e he f hf) hpe hpf
  rwa [List.mem_singleton.mp hq] at hp

private theorem orthogonalSpoke_top_check (i : Fin 4) :
    ∀ e ∈ segmentPieces (orthogonalSpoke i),
      segmentContactCheck [((i.val : ℤ) - 1, 3)] e.1 e.2 (-1, 3) (2, 3) = true := by
  fin_cases i <;> decide +kernel

/-- An orthogonal spoke reaches the port row only at its own port. -/
private theorem orthogonalSpoke_top_contact {i : Fin 4} {p : ℝ × ℝ}
    (hp : p ∈ support (orthogonalSpoke i)) (hrow : p.2 = 3) :
    p = realPoint ((i.val : ℤ) - 1, 3) := by
  have hb := orthogonalSpoke_support_bounds i hp
  have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
  have hx : p.1 ≤ 2 := calc
    p.1 ≤ max (i.val : ℝ) 1 - 1 := hb.2.1
    _ ≤ 3 - 1 := sub_le_sub_right (max_le hi (by norm_num)) _
    _ = 2 := by norm_num
  have hseg : p ∈ segment (-1, 3) (2, 3) := by
    simpa only [segment, realPoint, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      mem_horizontal, Set.mem_uIcc] using ⟨hrow, Or.inl ⟨hb.1, hx⟩⟩
  obtain ⟨e, he, hpe⟩ := mem_support_iff_segmentPieces.mp hp
  obtain ⟨q, hq, hpq⟩ := segmentContactCheck_sound (orthogonalSpoke_top_check i e he) hpe hseg
  rwa [List.mem_singleton.mp hq] at hpq

open PeriodicPortColumns

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} [DecidableEq V]

/-- The placement used for a protovertex in the track drawing. -/
@[expose] def position (G : PeriodicGraph V d) (v : V) : Point :=
  (vertexColumn G v, 2)

/-- The straight spoke from the vertex center to an incidence port. -/
noncomputable def straightFan (i : PeriodicGraph.Incidence (Fin G.edges.length)) : Route :=
  [position G (G.protoVertex i), (portColumn G i, 3)]

/-- The straight variant runs from the vertex center to the prescribed incidence port. -/
theorem straightFan_endpoints (i : PeriodicGraph.Incidence (Fin G.edges.length)) :
    (straightFan i).head? = some (position G (G.protoVertex i)) ∧
      (straightFan i).getLast? = some ((portColumn G i : ℤ), 3) := by
  simp [straightFan]

/-- A straight spoke is continuously simple since its endpoints are on different rows. -/
theorem straightFan_simple (i : PeriodicGraph.Incidence (Fin G.edges.length)) :
    IsSimple (straightFan i) := by
  apply isSimple_of_segmentContactCheck
  · simp [straightFan, position, Prod.mk.injEq]
  · simp [straightFan, List.consecutivePairs]

private theorem straightFan_fst {i : PeriodicGraph.Incidence (Fin G.edges.length)}
    {p : ℝ × ℝ} (hp : p ∈ support (straightFan i)) :
    p.1 = vertexColumn G (G.protoVertex i) +
      (p.2 - 2) * ((portColumn G i : ℝ) - vertexColumn G (G.protoVertex i)) := by
  rw [straightFan, support_pair, segment] at hp
  obtain ⟨s, t, _, _, hst, rfl⟩ := hp
  have hs : s = 1 - t := eq_sub_of_add_eq hst
  subst s
  simp only [position, realPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Int.cast_natCast, Int.cast_ofNat]
  ring

/-- Distinct straight spokes at a common vertex meet only at their center. -/
theorem straightFan_pair_contact {i j : PeriodicGraph.Incidence (Fin G.edges.length)}
    (hv : G.protoVertex i = G.protoVertex j) (hij : i ≠ j) {p : ℝ × ℝ}
    (hi : p ∈ support (straightFan i)) (hj : p ∈ support (straightFan j)) :
    p = realPoint (position G (G.protoVertex j)) := by
  have hfi := straightFan_fst hi
  have hfj := straightFan_fst hj
  rw [hv] at hfi
  have hne : (portColumn G i : ℝ) ≠ portColumn G j := by
    exact_mod_cast (show portColumn G i ≠ portColumn G j from
      fun h => hij (portColumn_injective_of_protoVertex_eq G hv h))
  have hmul : (p.2 - 2) * ((portColumn G i : ℝ) - portColumn G j) = 0 := calc
    _ = (vertexColumn G (G.protoVertex j) +
        (p.2 - 2) * ((portColumn G i : ℝ) - vertexColumn G (G.protoVertex j))) -
      (vertexColumn G (G.protoVertex j) +
        (p.2 - 2) * ((portColumn G j : ℝ) - vertexColumn G (G.protoVertex j))) := by ring
    _ = 0 := by rw [← hfi, ← hfj, sub_self]
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne))
  apply Prod.ext
  · simpa only [hy, sub_self, zero_mul, add_zero, position, realPoint, Int.cast_natCast] using hfj
  · simpa only [position, realPoint, Int.cast_ofNat] using hy

/-- The straight spoke reaches the port row only at the incidence port. -/
theorem straightFan_top_contact {i : PeriodicGraph.Incidence (Fin G.edges.length)}
    {p : ℝ × ℝ} (hp : p ∈ support (straightFan i)) (hrow : p.2 = 3) :
    p = realPoint (portColumn G i, 3) := by
  have hx := straightFan_fst hp
  rw [hrow] at hx
  apply Prod.ext
  · simp only [realPoint, Int.cast_natCast]
    linarith only [hx]
  · simpa only [realPoint, Int.cast_ofNat] using hrow

/-- A straight spoke stays in the part of its vertex block below the port row. -/
theorem straightFan_support_bounds {i : PeriodicGraph.Incidence (Fin G.edges.length)}
    {p : ℝ × ℝ} (hp : p ∈ support (straightFan i)) :
    (vertexColumn G (G.protoVertex i) : ℝ) - 1 ≤ p.1 ∧
      p.1 ≤ max (vertexColumn G (G.protoVertex i) : ℝ) (portColumn G i) ∧
      1 ≤ p.2 ∧ p.2 ≤ 3 := by
  have hcol := portColumn_add_one G i
  have hb : ∀ q ∈ straightFan i,
      (vertexColumn G (G.protoVertex i) : ℤ) - 1 ≤ q.1 ∧
        q.1 ≤ max (vertexColumn G (G.protoVertex i) : ℤ) (portColumn G i) ∧
        1 ≤ q.2 ∧ q.2 ≤ 3 := by
    simp only [straightFan, position, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨⟨by omega, le_max_left .., by decide, by decide⟩,
      ⟨by omega, le_max_right .., by decide, by decide⟩⟩
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat, Int.cast_max]
    using support_bounds_of_points hb hp

/-- Place the orthogonal spoke for this incidence rank at its vertex center. -/
noncomputable def orthogonalFan (i : PeriodicGraph.Incidence (Fin G.edges.length))
    (hi : incidenceRank G i < 4) : Route :=
  translate (vertexColumn G (G.protoVertex i), 0) (orthogonalSpoke ⟨incidenceRank G i, hi⟩)

/-- The orthogonal variant uses the same center and port as the straight spoke. -/
theorem orthogonalFan_endpoints (i : PeriodicGraph.Incidence (Fin G.edges.length))
    (hi : incidenceRank G i < 4) :
    (orthogonalFan i hi).head? = some (position G (G.protoVertex i)) ∧
      (orthogonalFan i hi).getLast? = some ((portColumn G i : ℤ), 3) := by
  obtain ⟨hs, ht⟩ := orthogonalSpoke_endpoints ⟨incidenceRank G i, hi⟩
  have hcol := portColumn_add_one G i
  simp only [orthogonalFan, translate, List.head?_map, List.getLast?_map, hs, ht, position,
    Option.map_some,
    Prod.mk_add_mk, add_zero, zero_add, Option.some.injEq, Prod.mk.injEq, and_true, true_and]
  omega

/-- Placing the template at a vertex preserves its orthogonality. -/
theorem orthogonalFan_orthogonal (i : PeriodicGraph.Incidence (Fin G.edges.length))
    (hi : incidenceRank G i < 4) : IsOrthogonal (orthogonalFan i hi) :=
  (isOrthogonal_translate_iff ..).mpr (orthogonalSpoke_orthogonal _)

/-- Placing the template at a vertex preserves its continuous simplicity. -/
theorem orthogonalFan_simple (i : PeriodicGraph.Incidence (Fin G.edges.length))
    (hi : incidenceRank G i < 4) : IsSimple (orthogonalFan i hi) :=
  (isSimple_translate_iff ..).mpr (orthogonalSpoke_simple _)

/-- Different orthogonal incidences at a common vertex meet only at its center. -/
theorem orthogonalFan_pair_contact {i j : PeriodicGraph.Incidence (Fin G.edges.length)}
    (hv : G.protoVertex i = G.protoVertex j) (hij : i ≠ j)
    {hi : incidenceRank G i < 4} {hj : incidenceRank G j < 4} {p : ℝ × ℝ}
    (hpi : p ∈ support (orthogonalFan i hi)) (hpj : p ∈ support (orthogonalFan j hj)) :
    p = realPoint (position G (G.protoVertex j)) := by
  have hne : (⟨incidenceRank G i, hi⟩ : Fin 4) ≠ ⟨incidenceRank G j, hj⟩ :=
    fun he => hij (incidenceRank_injective_of_protoVertex_eq G hv (congrArg Fin.val he))
  simp only [orthogonalFan, support_translate, hv, Set.mem_image] at hpi hpj
  obtain ⟨q, hqi, rfl⟩ := hpi
  obtain ⟨r, hqj, hqr⟩ := hpj
  have hqr' := add_right_cancel hqr
  subst r
  rw [orthogonalSpoke_pair_contact hne hqi hqj, ← realPoint_add]
  simp [position]

/-- An orthogonal fan route reaches the port row only at its own port. -/
theorem orthogonalFan_top_contact {i : PeriodicGraph.Incidence (Fin G.edges.length)}
    {hi : incidenceRank G i < 4} {p : ℝ × ℝ}
    (hp : p ∈ support (orthogonalFan i hi)) (hrow : p.2 = 3) :
    p = realPoint (portColumn G i, 3) := by
  simp only [orthogonalFan, support_translate, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hy : q.2 = 3 := by simpa only [Prod.snd_add, realPoint, Int.cast_zero, add_zero] using hrow
  rw [orthogonalSpoke_top_contact hq hy, ← realPoint_add]
  have hcol := portColumn_add_one G i
  congr 1
  simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
  omega

/-- The orthogonal template stays in the same part of the vertex block as the straight fan. -/
theorem orthogonalFan_support_bounds {i : PeriodicGraph.Incidence (Fin G.edges.length)}
    {hi : incidenceRank G i < 4} {p : ℝ × ℝ} (hp : p ∈ support (orthogonalFan i hi)) :
    (vertexColumn G (G.protoVertex i) : ℝ) - 1 ≤ p.1 ∧
      p.1 ≤ max (vertexColumn G (G.protoVertex i) : ℝ) (portColumn G i) ∧
      1 ≤ p.2 ∧ p.2 ≤ 3 := by
  simp only [orthogonalFan, support_translate, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨hleft, hright, hbottom, htop⟩ :=
    orthogonalSpoke_support_bounds ⟨incidenceRank G i, hi⟩ hq
  have hcol : (portColumn G i : ℝ) + 1 =
      (vertexColumn G (G.protoVertex i) : ℝ) + incidenceRank G i := by
    exact_mod_cast portColumn_add_one G i
  simp only [realPoint, Prod.fst_add, Prod.snd_add, Int.cast_natCast, Int.cast_zero, add_zero]
  refine ⟨by linarith only [hleft], ?_, hbottom, htop⟩
  rcases le_total (incidenceRank G i : ℝ) 1 with hrank | hrank
  · rw [max_eq_right hrank] at hright
    exact (show q.1 + vertexColumn G (G.protoVertex i) ≤ vertexColumn G (G.protoVertex i) by
      linarith only [hright]).trans (le_max_left ..)
  · rw [max_eq_left hrank] at hright
    exact (show q.1 + vertexColumn G (G.protoVertex i) ≤ portColumn G i by
      linarith only [hright, hcol]).trans (le_max_right ..)

end Cslib.Orthogonal.PeriodicPortFans
