/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
public import CslibFrontier.Algorithms.ShortestPaths.TropicalHull
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Bounded feasible potentials as tropical cells

Proposition 5.2.14 of [MaclaganSturmfels2014] allows missing inequalities. We recover
finite generators from the shortest distances. Averaging feasible points gives a realized
type even if some inequalities are forced equalities throughout the polytope.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

open Tropical

variable {ι G : Type*} [Finite ι] [Nonempty ι] [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G] {D : ι → ι → WithTop G} {d : ι → ι → G}

omit [Finite ι] [Nonempty ι] in
private theorem row_covers (hd : IsDistanceMatrix (fun i j => (d i j : WithTop G))) (i j : ι) :
    Covers (d j) (d i) j := by
  intro k
  have h : d j j = 0 := WithTop.coe_injective (by rw [hd.self, WithTop.coe_zero])
  rw [h, sub_zero, sub_le_iff_le_add']
  exact WithTop.coe_le_coe.mp (by rw [WithTop.coe_add]; exact hd.tri i k j)

/-- If all shortest distances are finite, their rows generate exactly the feasible
potentials. Thus a hull certificate also certifies the original sparse constraints. -/
theorem IsShortestDistanceMatrix.isFeasiblePotential_iff_mem_hull
    (hd : IsShortestDistanceMatrix D (fun i j => (d i j : WithTop G))) {x : ι → G} :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) x ↔ x ∈ hull (Set.range d) := by
  rw [hd.isFeasiblePotential_iff, isFeasiblePotential_distanceGraph_iff, mem_hull_iff]
  simp only [← WithTop.coe_add, WithTop.coe_le_coe]
  constructor
  · intro h j
    refine ⟨d j, Set.mem_range_self j, fun k => ?_⟩
    have hz : d j j = 0 := WithTop.coe_injective (by rw [hd.self, WithTop.coe_zero])
    rw [hz, sub_zero, sub_le_iff_le_add']
    exact h j k
  · intro h j k
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h j
    have hc := (row_covers hd.toIsDistanceMatrix i j).trans hi k
    have hz : d j j = 0 := WithTop.coe_injective (by rw [hd.self, WithTop.coe_zero])
    rwa [hz, sub_zero, sub_le_iff_le_add'] at hc

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Average rows to find a potential at which every tight bound is tight on every row. -/
private theorem exists_common_tight {v : ι → ι → K}
    (hv : IsDistanceMatrix (fun i j => (v i j : WithTop K))) :
    ∃ z : ι → K, (∀ j, Covers (v j) z j) ∧
      ∀ i j, z j - z i = v i j → ∀ r, v r j - v r i = v i j := by
  classical
  have := Fintype.ofFinite ι
  have hz (i : ι) : v i i = 0 := WithTop.coe_injective (by rw [hv.self, WithTop.coe_zero])
  have aux (s : Finset ι) :
      ∃ z : ι → K, (∀ j, Covers (v j) z j) ∧
        ∀ i j, z j - z i = v i j → ∀ r ∈ s, v r j - v r i = v i j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v (Classical.arbitrary ι), row_covers hv _, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨z, hc, ht⟩ := ih
      refine ⟨fun j => (z j + v a j) / 2, fun i j => ?_, fun i j he r hr => ?_⟩
      · dsimp
        linarith only [hc i j, row_covers hv a i j]
      · dsimp at he
        have h₁ := hc i j
        have h₂ := row_covers hv a i j
        rw [hz, sub_zero] at h₁ h₂
        rcases Finset.mem_insert.mp hr with rfl | hr
        · linarith only [he, h₁, h₂]
        · exact ht i j (by linarith only [he, h₁, h₂]) r hr
  simpa using aux Finset.univ

/-- Proposition 5.2.14. A nonempty difference system bounded modulo translations is
the closed cell of an actual type (5.2.5). Its feasible potentials are also exactly
the min-plus hull of the rows of its shortest distance matrix. -/
theorem exists_tropical_cell {A : ι → ι → WithTop K}
    (hne : ∃ x, (distanceGraph A).IsFeasiblePotential (fun _ => True) x)
    (hb : ∀ i j, ∃ b : K, ∀ x, (distanceGraph A).IsFeasiblePotential (fun _ => True) x →
      x j - x i ≤ b) :
    ∃ (v : ι → ι → K) (z : ι → K),
      IsShortestDistanceMatrix A (fun i j => (v i j : WithTop K)) ∧
      (distanceGraph A).IsFeasiblePotential (fun _ => True) z ∧
      ∀ x, ((distanceGraph A).IsFeasiblePotential (fun _ => True) x ↔
        ∀ i j, Covers (v i) z j → Covers (v i) x j) ∧
        ((distanceGraph A).IsFeasiblePotential (fun _ => True) x ↔ x ∈ hull (Set.range v)) := by
  obtain ⟨B, hB⟩ := exists_isShortestDistanceMatrix_iff.mpr hne
  choose b hb' using hb
  have hle := hB.toIsDistanceMatrix.le_of_forall (M := fun i j => (b i j : WithTop K))
    fun x hx => isFeasiblePotential_distanceGraph_iff.mpr fun i j => by
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      exact sub_le_iff_le_add'.mp (hb' i j x (hB.isFeasiblePotential_iff.mpr hx))
  choose v hv using fun i j => WithTop.ne_top_iff_exists.mp
    ((hle i j).trans_lt (WithTop.coe_lt_top _)).ne
  have hd : IsShortestDistanceMatrix A (fun i j => (v i j : WithTop K)) := by
    rwa [show (fun i j => (v i j : WithTop K)) = B from funext fun i => funext (hv i)]
  obtain ⟨z, hz, ht⟩ := exists_common_tight hd.toIsDistanceMatrix
  have mem {x : ι → K} (h : ∀ i, Covers (v i) x i) :
      (distanceGraph A).IsFeasiblePotential (fun _ => True) x :=
    hd.isFeasiblePotential_iff_mem_hull.mpr (mem_hull_iff.mpr fun i =>
      ⟨v i, Set.mem_range_self _, h i⟩)
  refine ⟨v, z, hd, mem hz, fun x =>
    ⟨⟨fun hx i j hij => ?_, fun h => mem fun i => h i i (hz i)⟩,
      hd.isFeasiblePotential_iff_mem_hull⟩⟩
  have h0 : v i i = 0 := WithTop.coe_injective (by rw [hd.self, WithTop.coe_zero])
  have he : z j - z i = v i j := by linarith only [hz i j, hij i, h0]
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := exists_cover (hd.isFeasiblePotential_iff_mem_hull.mp hx) j
  refine Covers.trans (y := v r) (fun k => ?_) hr
  linarith only [ht i j he r, row_covers hd.toIsDistanceMatrix r i k, h0]

end Field

end Cslib.Algorithms.ShortestPaths
