/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/Digraph/Separator.lean`)

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity

/-!
# Reachability after deleting vertices in a digraph

A separator may contain sources and targets. A surviving source is reachable by a path of
length zero. If removing a non-source from a separator destroys separation, some incoming
arc to that vertex must start on the reachable side of the original separator.

## Main definitions

* `Cslib.ForMathlib.Digraph.ReachAvoiding` follows arcs from surviving sources without
  visiting any deleted vertex.

## Main results

* `Cslib.ForMathlib.Digraph.isSeparator_iff_not_reachAvoiding` characterizes directed
  separators by the absence of reachable targets.
* `Cslib.ForMathlib.Digraph.isSeparator_flip_iff` exchanges the two terminal sets
  when reversing the arcs.
* `Cslib.ForMathlib.Digraph.ReachAvoiding.of_isSeparator` transfers reachability when
  one deletion set blocks access to another.
* `Cslib.ForMathlib.Digraph.exists_reachable_predecessor` finds an incoming arc to an
  indispensable non-source vertex of a separator.

## References

Adapted from SiliconRaven's
[Closest.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/Closest.lean).
-/

public section

namespace Cslib.ForMathlib.Digraph

variable {V : Type*} {G : Digraph V} {A B X Y : Set V} {v : V}

/-- Reachability from a source in `A` along a directed walk avoiding `X`, including both
endpoints. The constructors allow induction on the surviving walk. -/
inductive ReachAvoiding (G : Digraph V) (A X : Set V) : V → Prop
  | start {v : V} : v ∈ A → v ∉ X → ReachAvoiding G A X v
  | step {u v : V} : ReachAvoiding G A X u → G.Adj u v → v ∉ X → ReachAvoiding G A X v

open Cslib.Multidigraph in
/-- Deleting `X` separates `A` from `B` exactly when no surviving walk from `A` reaches `B`. -/
theorem isSeparator_iff_not_reachAvoiding :
    G.IsSeparator A B X ↔ ∀ v, ReachAvoiding G A X v → v ∉ B := by
  refine ⟨fun sep v hv hb => ?_, fun h =>
    _root_.Digraph.isSeparator_of_forall_adj (ReachAvoiding G A X)
      (fun _ _ e hu hx => .step hu e hx) (fun _ ha hx => .start ha hx)
      (fun b hb _ hr => h b hr hb)⟩
  -- Remove cycles in the digraph whose arcs can only enter surviving vertices.
  let D : Digraph V := ⟨fun u w => G.Adj u w ∧ w ∉ X⟩
  have path : ∃ a ∈ A, a ∉ X ∧ Relation.ReflTransGen D.Adj a v := by
    clear hb
    induction hv with
    | start ha hx => exact ⟨_, ha, hx, .refl⟩
    | step _ e hx ih =>
      obtain ⟨a, ha, hax, p⟩ := ih
      exact ⟨a, ha, hax, p.tail ⟨e, hx⟩⟩
  obtain ⟨a, ha, hax, p⟩ := path
  rw [← toDigraph_arcSrc_arcTgt D] at p
  obtain ⟨q, hq⟩ := exists_isDipath_iff_reflTransGen.mpr p
  have hc := hq.isChain_toDigraph
  rw [toDigraph_arcSrc_arcTgt] at hc
  obtain ⟨w, hw, hwX⟩ := sep ha hb (a :: q.map (arcTgt D))
    ⟨hq.2.1, rfl, hq.getLast?_vertices, hc.imp fun _ _ e => e.1⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hax hwX
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
    exact e.property.2 hwX

/-- A reachable endpoint survives the deletion. -/
theorem ReachAvoiding.notMem (r : ReachAvoiding G A X v) : v ∉ X := by
  cases r with
  | start _ hv => exact hv
  | step _ _ hv => exact hv

/-- No vertex can be reached from both sides of a separator when the target side
follows arcs backwards. -/
theorem not_reachAvoiding_flip (h : G.IsSeparator A B X) (r : ReachAvoiding G A X v) :
    ¬ ReachAvoiding ⟨flip G.Adj⟩ B X v := by
  intro back
  induction back with
  | start hb _ => exact isSeparator_iff_not_reachAvoiding.mp h _ r hb
  | step prev e _ ih => exact ih (.step r e prev.notMem)

/-- Reversing every arc and swapping the source and target sets preserves separators. -/
theorem isSeparator_flip_iff :
    (⟨flip G.Adj⟩ : Digraph V).IsSeparator B A X ↔ G.IsSeparator A B X := by
  have go {H : Digraph V} {S T : Set V} (h : H.IsSeparator S T X) :
      (⟨flip H.Adj⟩ : Digraph V).IsSeparator T S X :=
    isSeparator_iff_not_reachAvoiding.mpr fun _ r hs =>
      not_reachAvoiding_flip h (.start hs r.notMem) r
  exact ⟨fun h => go h, go⟩

/-- If deleting `Y` blocks all of `X`, each vertex reached after deleting `Y` is also
reachable after deleting `X`. The two deletion sets need not be nested. -/
theorem ReachAvoiding.of_isSeparator (hv : ReachAvoiding G A Y v) (h : G.IsSeparator A X Y) :
    ReachAvoiding G A X v := by
  have avoids := isSeparator_iff_not_reachAvoiding.mp h
  induction hv with
  | start ha hy => exact .start ha (avoids _ (.start ha hy))
  | step p e hy ih => exact .step ih e (avoids _ (.step p e hy))

/-- An indispensable non-source vertex of a separator has a predecessor reachable
while the entire separator is deleted. -/
theorem exists_reachable_predecessor (sep : G.IsSeparator A B X) (hv : v ∉ A)
    (needed : ¬ G.IsSeparator A B (X \ {v})) :
    ∃ u, ReachAvoiding G A X u ∧ G.Adj u v := by
  by_contra none
  apply needed
  refine _root_.Digraph.isSeparator_of_forall_adj (ReachAvoiding G A X) ?_ ?_
    (fun b hb _ hr => isSeparator_iff_not_reachAvoiding.mp sep b hr hb)
  · intro u w e hu hw
    exact .step hu e fun hx => hw ⟨hx, fun (he : w = v) => none ⟨u, hu, he ▸ e⟩⟩
  · intro a ha h
    exact .start ha fun hx => h ⟨hx, fun (he : a = v) => hv (he ▸ ha)⟩

-- A surviving vertex shared by the source and target sets needs no outgoing arc.
private example (G : Digraph Unit) : ¬ G.IsSeparator Set.univ Set.univ ∅ :=
  fun h => isSeparator_iff_not_reachAvoiding.mp h () (.start trivial id) trivial

end Cslib.ForMathlib.Digraph
