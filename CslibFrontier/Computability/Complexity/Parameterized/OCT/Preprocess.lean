/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Tabulate
public import Mathlib.Data.Fintype.Prod
import Batteries.Data.Vector.Lemmas
import Mathlib.Data.Finset.Preimage
import Mathlib.Order.Minimal
import Mathlib.Tactic.Ring

/-!
# Cut-cover preprocessing for OCT compression

Number the original port graph once and query a cut-cover procedure on both full
terminal sets. Only the interior part of the result is needed because all ports
remain in the torso. The procedure may delete terminals when separating a pair.
The correctness hypothesis is independent of the optional cubic size bound.

## Main results

* `Cslib.Complexity.OCT.Preprocess.covers` transports supported minimum separators
  back to the original vertex types for every active boundary and coloring.
* `Cslib.Complexity.OCT.Preprocess.card_le` converts a bound in the number of
  terminals to a bound in the size of the boundary.

## References

Adapted from SiliconRaven's [OCT/Preprocess.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Preprocess.lean
-/

public section

namespace Cslib.Complexity.OCT.Preprocess

open Network Finset Cslib.ForMathlib.Digraph

/-- Return retained vertices from a Boolean adjacency table and two terminal sets. -/
abbrev Procedure :=
  (n : ℕ) → Vector (Vector Bool n) n → Finset (Fin n) → Finset (Fin n) → Finset (Fin n)

/-- On a loopless table with disjoint terminal sets, the output must contain a
minimum separator for each pair of active subsets, including the empty subsets. -/
@[expose] def Spec (p : Procedure) : Prop :=
  ∀ n (E : Vector (Vector Bool n) n) (S T : Finset (Fin n)),
    (∀ i, (E.get i).get i = false) → Disjoint S T →
    let D := Digraph.mk' fun i j => (E.get i).get j
    ∀ A ⊆ (S : Set _), ∀ B ⊆ (T : Set _), ∃ X ⊆ p n E S T,
      D.IsSeparator A B X ∧ ∀ Y : Finset (Fin n), D.IsSeparator A B Y → X.card ≤ Y.card

-- Keeping every vertex suffices for correctness alone.
private example : Spec (fun _ _ _ _ => univ) := by
  intro n E S T _ _ D A hA B _
  obtain ⟨X, h⟩ := exists_minimalFor_of_wellFoundedLT
    (fun X : Finset (Fin n) => D.IsSeparator A B X) Finset.card
    ⟨S, Digraph.isSeparator_of_subset_left hA⟩
  exact ⟨X, subset_univ X, h.1, fun _ hy => h.le hy⟩

variable {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
  (G : Instance W H) (hg : Enumerates G)

/-- Both source labels of each boundary vertex in the full numbering. -/
@[expose] def sources : Finset (Fin (Weights.dim W H)) :=
  univ.map ((Function.Embedding.inl.trans Function.Embedding.inr).trans
    (Weights.vertices G hg).symm.toEmbedding)

/-- Both sink labels of each boundary vertex in the full numbering. -/
@[expose] def sinks : Finset (Fin (Weights.dim W H)) :=
  univ.map ((Function.Embedding.inr.trans Function.Embedding.inr).trans
    (Weights.vertices G hg).symm.toEmbedding)

private theorem disjoint : Disjoint (sources G hg) (sinks G hg) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨p, _, rfl⟩ := mem_map.mp hi
  obtain ⟨q, _, eq⟩ := mem_map.mp hj
  simp at eq

variable [DecidableRel G.outside] [DecidableRel G.cross]

/-- Materialize the original port graph using the same numbering as the torso. -/
@[expose] def adjacency : Vector (Vector Bool (Weights.dim W H)) (Weights.dim W H) :=
  let e := Weights.vertices G hg
  Vector.ofFn fun i => Vector.ofFn fun j =>
    decide ((portGraph G.outside G.cross G.base).Adj (e i) (e j))

private theorem loopless (i : Fin (Weights.dim W H)) :
    ((adjacency G hg).get i).get i = false := by
  simp only [adjacency, Vector.get_ofFn, decide_eq_false_iff_not]
  rcases Weights.vertices G hg i with v | (p | q)
  · rintro (e | e) <;> exact G.bipartite _ _ e rfl
  · exact id
  · exact id

/-- Apply the supplied procedure once and retain the original interior labels it returns. -/
@[expose] def wrap (p : Procedure) (G : Instance W H) [DecidableRel G.outside]
    [DecidableRel G.cross] (hg : Enumerates G) : Finset H :=
  ((p _ (adjacency G hg) (sources G hg) (sinks G hg)).map
    (Weights.vertices G hg).toEmbedding).toLeft

-- With all vertices retained, taking the torso only renumbers the loopless graph.
private theorem numbered :
    Digraph.mk' (fun i j => ((adjacency G hg).get i).get j) =
      torso (portGraph G.outside G.cross G.base) (Weights.vertices G hg).toEmbedding := by
  let e := Weights.vertices G hg
  apply Digraph.ext
  funext i j
  apply propext
  change ((adjacency G hg).get i).get j = true ↔ _
  have he : ((adjacency G hg).get i).get j = true ↔
      (portGraph G.outside G.cross G.base).Adj (e i) (e j) := by simp [adjacency, e]
  constructor
  · intro h
    exact ⟨fun eq => Bool.false_ne_true ((loopless G hg i).symm.trans (eq ▸ h)),
      .direct (he.mp h)⟩
  · rintro ⟨_, seg⟩
    apply he.mpr
    cases seg with
    | direct h => exact h
    | step _ h _ => exact (h (e.surjective _)).elim

omit [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H] in
private theorem lift_cut (X Z : Finset (PortVertex W H)) (h : X ⊆ Z) :
    ∃ Y : Finset (PortVertex W ↥Z.toLeft), Y.map (portEmbedding Z.toLeft) = X := by
  let f := portEmbedding (W := W) Z.toLeft
  refine ⟨X.preimage f f.injective.injOn, coe_injective ?_⟩
  rw [coe_map, coe_preimage]
  apply Set.image_preimage_eq_of_subset
  rintro (v | p) hx
  · exact ⟨.inl ⟨v, mem_toLeft.mpr (h hx)⟩, rfl⟩
  · exact ⟨.inr p, rfl⟩

/-- A cover of all terminal subsets supports every active port choice in the original graph. -/
theorem covers {p : Procedure} (hp : Spec p) (G : Instance W H) [DecidableRel G.outside]
    [DecidableRel G.cross] (hg : Enumerates G) :
    CutCover (portGraph G.outside G.cross G.base) (wrap p G hg) := by
  intro K c
  let e := (Weights.vertices G hg).toEmbedding
  let D := portGraph G.outside G.cross G.base
  let A := sourcePorts (H := H) K c
  let B := sinkPorts (H := H) K c
  have ha : e ⁻¹' A ⊆ (sources G hg : Set _) := by
    rintro i ⟨w, _, hw⟩
    exact mem_map.mpr ⟨(w, c w), mem_univ _, (congrArg (Weights.vertices G hg).symm hw).trans
      ((Weights.vertices G hg).symm_apply_apply i)⟩
  have hb : e ⁻¹' B ⊆ (sinks G hg : Set _) := by
    rintro i ⟨w, _, hw⟩
    exact mem_map.mpr ⟨(w, !c w), mem_univ _, (congrArg (Weights.vertices G hg).symm hw).trans
      ((Weights.vertices G hg).symm_apply_apply i)⟩
  have transfer (X : Finset _) :
      (torso D e).IsSeparator (e ⁻¹' A) (e ⁻¹' B) X ↔ D.IsSeparator A B (X.map e) := by
    rw [coe_map]
    exact isSeparator_torso_iff (fun _ _ => (Weights.vertices G hg).surjective _)
      (fun _ _ => (Weights.vertices G hg).surjective _)
  obtain ⟨X, sub, cut, least⟩ :=
    hp _ _ _ _ (loopless G hg) (disjoint G hg) _ ha _ hb
  rw [numbered] at cut least
  obtain ⟨Y, hy⟩ := lift_cut (X.map e) _ (map_subset_map.mpr sub)
  refine ⟨Y, hy.symm ▸ (transfer X).mp cut, fun Z hz => ?_⟩
  let Z' := Z.map (Weights.vertices G hg).symm.toEmbedding
  have eq : Z'.map e = Z := by ext; simp [Z', e]
  have h := least Z' ((transfer Z').mpr (eq.symm ▸ hz))
  have len : Y.card = X.card := by simpa using congrArg Finset.card hy
  exact len.le.trans (h.trans_eq (card_map _))

/-- Four ports per boundary vertex yield a factor of 64 for a cubic size bound.
This estimate needs no separator guarantee. -/
theorem card_le {p : Procedure} {c : ℕ}
    (hp : ∀ n (E : Vector (Vector Bool n) n) (S T : Finset (Fin n)),
      (∀ i, (E.get i).get i = false) → Disjoint S T →
        (p n E S T).card ≤ c * (S.card + T.card) ^ 3)
    (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G) :
    (wrap p G hg).card ≤ 64 * c * (Fintype.card W) ^ 3 := by
  have h := hp _ _ _ _ (loopless G hg) (disjoint G hg)
  have ht : (sources G hg).card + (sinks G hg).card = 4 * Fintype.card W := by
    simp [sources, sinks, Fintype.card_prod]
    omega
  rw [ht] at h
  exact card_toLeft_le.trans ((card_map _).le.trans (h.trans_eq (by ring)))

end Cslib.Complexity.OCT.Preprocess
