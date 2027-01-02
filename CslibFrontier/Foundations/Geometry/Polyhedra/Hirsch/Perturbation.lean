/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.RegularSystem
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Perturbations and rational regularization of inequality systems

Represents a finite system of linear inequalities as a pair `(normals, rhs)` of continuous linear
functionals and right-hand sides (`Cslib.Polyhedra.Hirsch.Data`), giving it the product operator
topology so Baire-category and compactness arguments apply:

* `Cslib.Polyhedra.Hirsch.Data.dense_regular_rhs`: for fixed normals, the regular right-hand sides
  with rational entries are dense.
* `Cslib.Polyhedra.Hirsch.Data.exists_rational_regular`: every neighborhood of a system contains a
  regular system whose normals (in a chosen basis) and right-hand sides are all rational.
* `Cslib.Polyhedra.Hirsch.Data.uniform_compact`: if a system has a compact body and a strictly
  feasible point, all nearby systems have bodies inside a common compact set.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Data`, `Cslib.Polyhedra.Hirsch.Data.sys`,
  `Cslib.Polyhedra.Hirsch.Data.ofSystem`: topological parameterization of linear inequality systems.
* `Cslib.Polyhedra.Hirsch.Data.consistent`: right-hand sides achievable on a subset of rows.
* `Cslib.Polyhedra.Hirsch.Data.Strict`: strict feasibility (`rhs row < normal row point`).

## Main results

* `Cslib.Polyhedra.Hirsch.Data.dense_regular_rhs`: regular rational right-hand sides are dense.
* `Cslib.Polyhedra.Hirsch.Data.exists_rational_regular`: rational regular approximation in any
  neighborhood.
* `Cslib.Polyhedra.Hirsch.Data.closed_body`: closedness of the membership locus under continuous
  perturbations.
* `Cslib.Polyhedra.Hirsch.Data.uniform_compact`: uniform compactness near a strictly feasible
  compact system.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Perturbation` of [OpenAI2026Hirsch] (source revision `3344da5`).
Internal rational-density helpers (`dense_rational_vector`, `dense_rational_normal`) are `private`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module Filter
open scoped Topology

namespace Cslib.Polyhedra.Hirsch

variable {Space Row Coord : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [Finite Row]

/-- Topological data for a linear inequality system: continuous linear normals and a right-hand
side vector. -/
abbrev Data (Space Row : Type*) [NormedAddCommGroup Space] [NormedSpace ℝ Space] :=
  (Row → Space →L[ℝ] ℝ) × (Row → ℝ)

namespace Data

/-- The `InequalitySystem` determined by continuous normals and a right-hand side. -/
def sys (data : Data Space Row) : InequalitySystem Space Row :=
  ⟨fun row => (data.1 row).toLinearMap, data.2⟩

/-- View an `InequalitySystem` on a finite-dimensional normed space as `Data`. -/
def ofSystem (sys : InequalitySystem Space Row) : Data Space Row :=
  (fun row => LinearMap.toContinuousLinearMap (sys.normal row), sys.rhs)

/-- The submodule of right-hand side vectors achievable by evaluating `normals` at some point on
all rows in `rows`. -/
def consistent (normals : Row → Space →L[ℝ] ℝ) (rows : Set Row) :
    Submodule ℝ (Row → ℝ) where
  carrier := {rhs | ∃ point, ∀ row ∈ rows, normals row point = rhs row}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨first, hf⟩ ⟨last, hl⟩
    exact ⟨first + last, fun row hr => by simp [hf row hr, hl row hr]⟩
  smul_mem' := by
    rintro scale _ ⟨point, hp⟩
    exact ⟨scale • point, fun row hr => by simp [hp row hr]⟩

private theorem dense_rational_vector (Index : Type*) :
    Dense {vec : Index → ℝ | ∀ idx, ∃ rat : ℚ, vec idx = rat} := by
  have hd := DenseRange.piMap (fun _ : Index => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)))
  apply hd.mono
  rintro _ ⟨vec, rfl⟩ idx
  exact ⟨vec idx, rfl⟩

omit [FiniteDimensional ℝ Space] in
/-- For fixed continuous normals, right-hand sides that are rational and yield a regular inequality
system are dense. -/
theorem dense_regular_rhs (normals : Row → Space →L[ℝ] ℝ) :
    Dense {rhs | (sys (normals, rhs)).IsRegular ∧ ∀ row, ∃ rat : ℚ, rhs row = rat} := by
  let bad := {rows | consistent normals rows ≠ ⊤}
  let avoid := fun rows : bad => (consistent normals rows.val : Set (Row → ℝ))ᶜ
  have ho : ∀ rows, IsOpen (avoid rows) :=
    fun rows => (consistent normals rows.val).isClosed_of_finiteDimensional.isOpen_compl
  have hd : ∀ rows, Dense (avoid rows) := by
    intro rows
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra hn
    exact rows.property ((consistent normals rows.val).eq_top_of_nonempty_interior
      (ne_empty_iff_nonempty.mp hn))
  apply ((dense_iInter_of_isOpen ho hd).inter_of_isOpen_left (dense_rational_vector Row)
    (isOpen_iInter_of_finite ho)).mono
  rintro rhs ⟨hr, hrat⟩
  refine ⟨?_, hrat⟩
  intro point _ values
  let rows := (sys (normals, rhs)).active point
  have he : consistent normals rows = ⊤ := by
    by_contra hn
    exact mem_iInter.mp hr ⟨rows, hn⟩ ⟨point, fun row hh => hh⟩
  change values ∈ consistent normals rows
  rw [he]
  trivial

private theorem dense_rational_normal (basis : Basis Coord ℝ Space) :
    Dense {lin : Space →L[ℝ] ℝ | ∀ idx, ∃ rat : ℚ, lin (basis idx) = rat} := by
  let : Fintype Coord := FiniteDimensional.fintypeBasisIndex basis
  let eqv := (basis.constr ℝ (M' := ℝ)).trans LinearMap.toContinuousLinearMap
  have hc := eqv.toLinearMap.continuous_of_finiteDimensional
  have hd := eqv.surjective.denseRange.dense_image hc (dense_rational_vector Coord)
  apply hd.mono
  rintro _ ⟨vec, hv, rfl⟩ idx
  change ∃ rat : ℚ, (basis.constr ℝ vec) (basis idx) = rat
  rw [Basis.constr_basis]
  exact hv idx

/-- Every neighborhood of a linear inequality system contains a regular system whose normals
(evaluated on `basis`) and right-hand sides are all rational. -/
theorem exists_rational_regular (basis : Basis Coord ℝ Space)
    {data : Data Space Row} {prop : Data Space Row → Prop} (he : ∀ᶠ other in 𝓝 data, prop other) :
    ∃ other, prop other ∧ other.sys.IsRegular ∧
      (∀ row coord, ∃ rat : ℚ, other.sys.normal row (basis coord) = rat) ∧
      (∀ row, ∃ rat : ℚ, other.sys.rhs row = rat) := by
  obtain ⟨left, hl, right, hr, hsub⟩ := mem_nhds_prod_iff.mp he
  have hd := dense_pi (Set.univ : Set Row) (fun _ _ => dense_rational_normal basis)
  obtain ⟨normals, hm, hn⟩ := mem_closure_iff_nhds.mp (hd data.1) left hl
  obtain ⟨rhs, hv, hreg, hrat⟩ :=
    mem_closure_iff_nhds.mp (dense_regular_rhs normals data.2) right hr
  exact ⟨(normals, rhs), hsub ⟨hm, hv⟩, hreg, fun row => hn row (mem_univ _), hrat⟩

/-- A point is strictly feasible for `data` when every inequality holds strictly. -/
def Strict (data : Data Space Row) (point : Space) : Prop :=
  ∀ row, data.2 row < data.1 row point

omit [FiniteDimensional ℝ Space] [Finite Row] in
/-- Every strictly feasible point lies in the body of the system. -/
theorem Strict.mem {data : Data Space Row} {point : Space} (hp : data.Strict point) :
    point ∈ data.sys.body := fun row => (hp row).le

omit [FiniteDimensional ℝ Space] in
/-- Strict feasibility at a fixed point is an open condition on the system data. -/
theorem Strict.eventually {data : Data Space Row} {point : Space} (hp : data.Strict point) :
    ∀ᶠ other in 𝓝 data, other.Strict point := by
  apply eventually_all.mpr
  intro row
  exact (isOpen_lt (by fun_prop) (by fun_prop) :
    IsOpen {other : Data Space Row | other.2 row < other.1 row point}).mem_nhds (hp row)

omit [FiniteDimensional ℝ Space] [Finite Row] in
/-- Membership in the body of a continuously varying inequality system is a closed condition. -/
theorem closed_body {Param : Type*} [TopologicalSpace Param]
    {get : Param → Data Space Row} {point : Param → Space}
    (hg : Continuous get) (hp : Continuous point) :
    IsClosed {param | point param ∈ (get param).sys.body} := by
  change IsClosed {param | ∀ row, (get param).2 row ≤ (get param).1 row (point param)}
  rw [ofPred_forall]
  exact isClosed_iInter fun row => isClosed_le (by fun_prop) (by fun_prop)

/-- If a system has a compact body and a strictly feasible point, then all sufficiently nearby
systems have bodies contained in a single compact set. -/
theorem uniform_compact {data : Data Space Row} (hc : IsCompact data.sys.body)
    {point : Space} (hp : data.Strict point) :
    ∃ box : Set Space, IsCompact box ∧ ∀ᶠ other in 𝓝 data, other.sys.body ⊆ box := by
  obtain ⟨radius, hb⟩ := hc.isBounded.subset_ball point
  have hr : 0 < radius := by simpa using hb hp.mem
  have hev : ∀ᶠ other in 𝓝 data, ∀ pt ∈ Metric.sphere point radius, pt ∉ other.sys.body := by
    apply (isCompact_sphere point radius).eventually_forall_of_forall_eventually
    intro pt ht
    apply (closed_body continuous_fst continuous_snd).isOpen_compl.mem_nhds
    intro hh
    exact (Metric.mem_ball.mp (hb hh)).ne (Metric.mem_sphere.mp ht)
  refine ⟨Metric.closedBall point radius, isCompact_closedBall _ _, ?_⟩
  filter_upwards [hev, hp.eventually] with other ho hw pt ht
  by_contra hn
  have hh : radius ≤ dist pt point := (not_le.mp hn).le
  have hcont : ContinuousOn (fun mid => dist mid point) other.sys.body :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨mid, hm, he⟩ := other.sys.convex_body.isPreconnected.intermediate_value hw.mem ht
    hcont ⟨by simpa using hr.le, hh⟩
  exact ho mid he hm

end Data
end Cslib.Polyhedra.Hirsch
