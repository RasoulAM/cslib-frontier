/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix

/-!
# Mapping realized walk weights and feasible potentials

An additive map preserves walk realizations when applied to the finite weights of a graph.
Missing arcs stay missing. Monotonicity also preserves feasible potentials.

## Main results

* `IsRealizedByWalks.map` transports realizations of finite entries.
* `isFeasiblePotential_distanceGraph_map` transports feasible potentials.

## References

This is an independent formulation using the distance matrix and walk realization API in
`CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix`.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V A B : Type*} {D d : V → V → WithTop A}

private theorem weight_map (f : A → B)
    (e : {a : V × V // D a.1 a.2 ≠ ⊤}) (e' : {a : V × V // (D a.1 a.2).map f ≠ ⊤})
    (he : e'.val = e.val) :
    (distanceGraph (fun i j => (D i j).map f)).weight e' = f ((distanceGraph D).weight e) := by
  apply WithTop.coe_injective
  rw [coe_distanceGraph_weight, he, ← WithTop.map_coe, coe_distanceGraph_weight]

/-- An additive map sends the walks realizing finite entries to walks realizing their images. -/
theorem IsRealizedByWalks.map [AddCommMonoid A] [AddCommMonoid B]
    (hd : IsRealizedByWalks D d) (f : A →+ B) :
    IsRealizedByWalks (fun i j => (D i j).map f) fun i j => (d i j).map f := by
  intro i j w hw
  obtain ⟨a, ha, hfa⟩ := WithTop.map_eq_some_iff.mp hw
  obtain ⟨p, hp, hweight⟩ := hd i j a ha
  let g : {e : V × V // D e.1 e.2 ≠ ⊤} → {e : V × V // (D e.1 e.2).map f ≠ ⊤} :=
    fun e => ⟨e.val, fun he => e.property (WithTop.map_eq_top_iff.mp he)⟩
  let H := distanceGraph fun i j => (D i j).map f
  have hg (e) : H.weight (g e) = f ((distanceGraph D).weight e) := weight_map f e (g e) rfl
  refine ⟨p.map g, (ArcGraph.isWalk_map_iff (distanceGraph D) H g
    (fun _ => rfl) (fun _ => rfl)).mpr hp, ?_⟩
  change H.walkWeight (p.map g) = w
  rw [← hfa, ← hweight]
  exact ArcGraph.walkWeight_map (distanceGraph D) H g f hg p

variable [AddMonoid A] [AddMonoid B] [Preorder A] [Preorder B]

/-- A monotone additive map takes a feasible potential to a feasible potential for the graph
with mapped finite weights. -/
theorem isFeasiblePotential_distanceGraph_map {h : V → A}
    (hh : (distanceGraph D).IsFeasiblePotential (fun _ => True) h) (f : A →+ B)
    (hf : Monotone f) :
    (distanceGraph (fun i j => (D i j).map f)).IsFeasiblePotential (fun _ => True)
      (fun v => f (h v)) := by
  intro e _
  let a : {a : V × V // D a.1 a.2 ≠ ⊤} :=
    ⟨e.val, fun he => e.property (by rw [he, WithTop.map_top])⟩
  rw [weight_map (D := D) f a e rfl, ← map_add]
  exact hf (hh a trivial)

end Cslib.Algorithms.ShortestPaths
