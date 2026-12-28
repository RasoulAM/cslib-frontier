/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Closure
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Compression
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PortBlocking
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.NodupEquivFin

/-!
# Tabulating the torso of a port graph

Keep the numbering of the input graph even after removing interior vertices.
Every boundary vertex has two source and two sink positions. The same table
serves all choices of active ports and both matrix patterns.

## Main definitions

* `Cslib.Complexity.OCT.Weights.vertices` numbers the full graph in input order.
* `Cslib.Complexity.OCT.Weights.torsoTable` builds a Boolean adjacency table.

## Main results

* `Cslib.Complexity.OCT.Weights.torsoTable_correct` characterizes the entries at
  retained endpoints in terms of directed torso adjacency.

## References

Adapted from SiliconRaven's [OCT/Tabulate.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Tabulate.lean
-/

public section

namespace Cslib.Complexity.OCT.Weights

open Network Cslib.ForMathlib.Digraph

variable {W H U P : Type*} {m n : ℕ}

/-- Index the vertices in the supplied order, using the type cardinality as the dimension. -/
def onList [Fintype U] [DecidableEq U] (l : List U) (nd : l.Nodup)
    (all : l.toFinset = Finset.univ) : Fin (Fintype.card U) ≃ U :=
  let e := nd.getEquivOfForallMemList l (by intro x; simp [← List.mem_toFinset, all])
  (finCongr (by simpa using Fintype.card_congr e.symm)).trans e

/-- Reading this enumeration in index order recovers the original list. -/
theorem ofFn_onList [Fintype U] [DecidableEq U] (l : List U) (nd : l.Nodup)
    (all : l.toFinset = Finset.univ) : List.ofFn (onList l nd all) = l := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, ← Finset.card_univ, ← all, List.toFinset_card_of_nodup nd]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

/-- Restricting the input order to the retained vertices simply filters the input list. -/
theorem ofFn_retained [Fintype U] [DecidableEq U] (l : List U) (nd : l.Nodup)
    (all : l.toFinset = Finset.univ) (Z : Finset U) :
    let e := onList l nd all
    let _ := LinearOrder.lift' e.symm e.symm.injective
    (List.ofFn (Fintype.orderIsoFinOfCardEq ↥Z rfl)).map Subtype.val =
      l.filter fun i => decide (i ∈ Z) := by
  intro e inst
  let a := Fintype.orderIsoFinOfCardEq ↥Z rfl
  have he : StrictMono e := by
    intro i j hij
    change e.symm (e i) < e.symm (e j)
    simpa using hij
  have hs : l.SortedLT := (ofFn_onList l nd all) ▸ he.sortedLT_ofFn
  rw [List.map_ofFn]
  apply ((Subtype.val_strictMono _).comp a.strictMono).sortedLT_ofFn.eq_of_mem_iff
    (hs.pairwise.filter _).sortedLT
  intro x
  have hx : x ∈ l := List.mem_toFinset.mp (all.symm ▸ Finset.mem_univ x)
  rw [List.mem_ofFn, List.mem_filter, and_iff_right hx, decide_eq_true_eq]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (a i).property, fun h =>
    ⟨a.symm ⟨x, h⟩, congrArg Subtype.val (a.apply_symm_apply _)⟩⟩

/-- Concatenate two enumerations, putting the left summand first. -/
@[expose] def sumEnum (a : Fin n ≃ U) (b : Fin m ≃ P) : Fin (n + m) ≃ U ⊕ P :=
  finSumFinEquiv.symm.trans (a.sumCongr b)

private theorem ofFn_sumEnum (a : Fin n ≃ U) (b : Fin m ≃ P) :
    List.ofFn (sumEnum a b) = (List.ofFn a).map Sum.inl ++ (List.ofFn b).map Sum.inr := by
  rw [List.ofFn_add, List.map_ofFn, List.map_ofFn]
  change (List.ofFn fun i => sumEnum a b (Fin.castAdd m i)) ++ _ = _
  simp only [sumEnum, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Function.comp_def]

/-- Enumerate both labels of each boundary vertex consecutively, false before true. -/
@[expose] def portEnum (w : Fin m ≃ W) : Fin (m * 2) ≃ W × Bool :=
  finProdFinEquiv.symm.trans (w.prodCongr finTwoEquiv)

/-- The port numbering is the row-major list product with the two Boolean labels. -/
theorem ofFn_portEnum (w : Fin m ≃ W) : List.ofFn (portEnum w) = List.ofFn w ×ˢ [false, true] := by
  refine (List.flatMap_ofFn_prod (fun i j => (w i, finTwoEquiv j))).symm.trans ?_
  change _ = (List.ofFn w).flatMap (fun x => [false, true].map (Prod.mk x))
  rw [List.ofFn_eq_map (f := ⇑w), List.flatMap_map]
  rfl

/-- Test an original or copy row without comparing boundary labels. -/
instance [DecidableEq H] (G : Digraph (PortVertex W H)) [DecidableRel G.Adj] :
    DecidableRel (forward G)
  | v, .inl (.inl a) =>
    decidable_of_iff (Sum.inl a = v ∨ G.Adj (.inl a) (.inl (Sum.elim id id v)))
      (by simp [forward])
  | v, .inl (.inr a) => decidable_of_iff (Sum.inr a = v) (by simp [forward])
  | v, .inr p => decidable_of_iff (G.Adj (.inr (.inl p)) (.inl (Sum.elim id id v)))
      (by simp [forward])

/-- A reverse row requires only interior equality and the original adjacency test. -/
instance [DecidableEq H] (G : Digraph (PortVertex W H)) [DecidableRel G.Adj] :
    DecidableRel (OCT.reverse G)
  | v, .inl a => decidable_of_iff (a = v ∨ G.Adj (.inl v) (.inl a)) (by simp [OCT.reverse])
  | v, .inr p => decidable_of_iff (G.Adj (.inl v) (.inr (.inr p))) (by simp [OCT.reverse])

/-- Decide an arc by inspecting the two endpoints and the color at an interior incidence. -/
instance (edge : H → H → Prop) (cross : W → H → Prop) (base : H → Bool)
    [DecidableRel edge] [DecidableRel cross] : DecidableRel (portGraph edge cross base).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (edge u v ∨ edge v u))
  | .inr (.inl (w, b)), .inl v | .inl v, .inr (.inr (w, b)) =>
    inferInstanceAs (Decidable (cross w v ∧ base v = b))
  | .inl _, .inr (.inl _) | .inr (.inr _), .inl _ => isFalse id
  | .inr (.inl _), .inr _ | .inr (.inr _), .inr _ => isFalse id

variable [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]

/-- The full graph has one position per interior vertex and two per boundary vertex in
each of the two port blocks. -/
abbrev dim (W H : Type*) [Fintype W] [Fintype H] :=
  Fintype.card H + (Fintype.card W * 2 + Fintype.card W * 2)

/-- Enumerate interior vertices, then source ports, then sink ports. -/
@[expose] def vertices (G : Instance W H) (hg : Enumerates G) : Fin (dim W H) ≃ PortVertex W H :=
  let ports := portEnum (onList G.w hg.wnodup hg.wtotal)
  sumEnum (onList G.h hg.hnodup hg.htotal) (sumEnum ports ports)

/-- The index order lists the interior, then both port blocks in boundary order. -/
theorem ofFn_vertices (G : Instance W H) (hg : Enumerates G) :
    List.ofFn (vertices G hg) = G.h.map Sum.inl ++
      ((G.w ×ˢ [false, true]).map (fun p => Sum.inr (Sum.inl p)) ++
       (G.w ×ˢ [false, true]).map (fun p => Sum.inr (Sum.inr p))) := by
  simp only [vertices, ofFn_sumEnum, ofFn_portEnum, ofFn_onList, List.map_append, List.map_map,
    Function.comp_def]

/-- Exactly the discarded interior vertices may be internal to a torso segment. -/
@[expose] def omitted (Z : Finset H) : PortVertex W H → Bool
  | .inl i => decide (i ∉ Z)
  | .inr _ => false

variable (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross]
  (hg : Enumerates G) (Z : Finset H)

/-- Compute the torso using the input vertex numbering. The table also contains
positions for the discarded interior vertices. -/
@[expose] def torsoTable : Vector (Vector Bool (dim W H)) (dim W H) :=
  let ρ := vertices G hg
  Closure.table (fun i j => decide ((portGraph G.outside G.cross G.base).Adj (ρ i) (ρ j)))
    (omitted Z ∘ ρ)

/-- At retained endpoints, the original indices select precisely the torso arcs. -/
theorem torsoTable_correct (u v : PortVertex W ↥Z) :
    let ρ := vertices G hg
    let t := torsoTable G hg Z
    (t.get (ρ.symm (portEmbedding Z u))).get (ρ.symm (portEmbedding Z v)) = true ↔
      (torso (portGraph G.outside G.cross G.base) (portEmbedding Z)).Adj u v := by
  simp only [torsoTable]
  apply Closure.table_correct (portEmbedding Z) (vertices G hg) _ _
    (fun _ _ => decide_eq_true_iff)
  intro i
  simp only [Function.comp_apply]
  cases vertices G hg i <;> simp [omitted, Set.mem_range, portEmbedding]

/-- Decide adjacency by reading the previously computed table. -/
@[instance_reducible] def torsoDec (t : Vector (Vector Bool (dim W H)) (dim W H))
    (ht : t = torsoTable G hg Z) :
    DecidableRel (torso (portGraph G.outside G.cross G.base) (portEmbedding Z)).Adj :=
  let ρ := vertices G hg
  fun u v => decidable_of_iff
    ((t.get (ρ.symm (portEmbedding Z u))).get (ρ.symm (portEmbedding Z v)) = true)
    (ht.symm ▸ torsoTable_correct G hg Z u v)

-- One discarded neighbor suffices for a direct source-to-sink shortcut.
private example {w : W} {v : H} (hc : G.cross w v) (hv : v ∉ Z) :
    let ρ := vertices G hg
    let t := torsoTable G hg Z
    let p := (w, G.base v)
    (t.get (ρ.symm (.inr (.inl p)))).get (ρ.symm (.inr (.inr p))) = true := by
  let p := (w, G.base v)
  apply (torsoTable_correct G hg Z (.inr (.inl p)) (.inr (.inr p))).mpr
  refine ⟨by simp, Segment.step (v := Sum.inl v) (.direct ?_) ?_ ?_⟩
  · exact ⟨hc, rfl⟩
  · simp [Set.mem_range, portEmbedding, hv]
  · exact ⟨hc, rfl⟩

end Cslib.Complexity.OCT.Weights
