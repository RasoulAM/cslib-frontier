/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Encoded.Basic
public import CslibFrontier.Computability.PCP.Encoded.Constraints
public import CslibFrontier.Computability.PCP.Encoded.DegreeReduction
import CslibFrontier.Computability.PCP.Encoded.Preprocess

/-!
# Regular degrees for encoded constraint graphs

Each vertex of a regular edge list has the same number of incoming and outgoing edge
occurrences. Counting occurrences retains the multiplicity of parallel edges and counts a
loop once at each endpoint. The degree reduction uses a product of half-edges and labels
for outgoing occurrences, and rotation gives the product for incoming occurrences.

## Main definitions

* `Cslib.PCP.Encoded.Graph.IsRegular` specifies the incoming and outgoing edge enumerations.

## Main results

* `Cslib.PCP.Encoded.Graph.isRegular_degreeReduce` gives the exact degree after splitting
  the vertices into clouds of half-edges.
-/

public section

namespace Cslib.PCP.Encoded.Graph

variable {C C' D : Type}

/-- The stored directed edges have exactly `d` outgoing and `d` incoming occurrences per
declared vertex. The two bijections assign each occurrence to its endpoint and a slot there. -/
@[expose] def IsRegular (g : Graph C) (d : ℕ) : Prop :=
  ∃ src dst : Fin g.edges.length ≃ Fin g.vertices × Fin d,
    ∀ i, (g.edges.get i).src = (src i).1.val ∧ (g.edges.get i).dst = (dst i).1.val

/-- Replacing the constraint descriptors preserves both endpoint enumerations. -/
theorem IsRegular.mapConstraints {g : Graph C} {d : ℕ} (h : g.IsRegular d) (f : C → C') :
    (g.mapConstraints f).IsRegular d := by
  obtain ⟨src, dst, h⟩ := h
  let castIndex := finCongr (length_edges_mapConstraints g f)
  have hmap := toGraph_mapConstraints g f (fun _ (_ _ : Unit) => true)
  refine ⟨castIndex.trans src, castIndex.trans dst, fun i => ?_⟩
  exact ⟨(congrArg (fun G => G.src i) hmap).trans (h (castIndex i)).1,
    (congrArg (fun G => G.dst i) hmap).trans (h (castIndex i)).2⟩

/-- Each reduced vertex has one original-edge dart and one dart for each cloud label.
The rotation bijection gives the same incoming degree, even when endpoints repeat. -/
theorem isRegular_degreeReduce [Fintype D] (g : Graph C) (fallback : C)
    (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (labels : List D) (hnodup : labels.Nodup) (hmem : ∀ d, d ∈ labels) :
    (g.degreeReduce fallback rotate labels).IsRegular (1 + Fintype.card D) := by
  classical
  let R := (g.toGraph (fun _ (_ _ : Unit) => true)).degreeReduce
    (g.cloudFamily (fun _ (_ _ : Unit) => true) fallback family)
  let e := (g.degreeReduceEnumeration fallback rotate labels hnodup hmem).equiv
  let numbering : ((Fin g.edges.length × Bool) × (Unit ⊕ D)) ≃
      Fin (2 * g.edges.length) × Fin (1 + Fintype.card D) :=
    Equiv.prodCongr (halfEdgeEquiv g.edges.length)
    ((Fintype.equivFin (Unit ⊕ D)).trans (finCongr (by simp)))
  let reverse := R.graph.rot_involutive.toPerm
  have hg : (g.degreeReduce fallback rotate labels).toGraph
        (degreeReduceEval (fun _ (_ _ : Unit) => true)) =
      (R.toConstraintGraph.map (fun p => halfEdgeNumber (p.1.val, p.2))).comap e :=
    g.toGraph_degreeReduce (fun _ (_ _ : Unit) => true) fallback family rotate hrotate
      labels hnodup hmem
  refine ⟨e.trans numbering, (e.trans reverse).trans numbering, fun i => ⟨?_, ?_⟩⟩
  · change _ = (halfEdgeEquiv g.edges.length (e i).1).val
    rw [halfEdgeEquiv_val]
    exact congrArg (fun G => G.src i) hg
  · change _ = (halfEdgeEquiv g.edges.length (R.graph.rot (e i)).1).val
    rw [halfEdgeEquiv_val]
    exact congrArg (fun G => G.dst i) hg

end Cslib.PCP.Encoded.Graph
