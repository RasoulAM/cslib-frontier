/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import Mathlib.Tactic.Abel

/-!
# Odd terminal sets on sides of tree edges

Orient the tree edges crossing a cut out of the cut. Across any tree edge, the change in the
cut indicator equals the change in the sum of the oriented side indicators. Their difference
is therefore constant by connectivity. In `ZMod 2`, summing over an even terminal set cancels
this constant and counts the terminals in the cut and each of the sides modulo two.

## Main results

* `Cslib.ForMathlib.SimpleGraph.exists_crossing_odd_edgeSide`: in a tree with an even number
  of terminals, any cut containing an odd number of terminals has an outgoing tree edge whose
  fundamental side contains an odd number of terminals.
-/

public section

open Finset SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

/-- If a cut `X` contains an odd number of terminals from an even set `U`, some tree dart
leaving `X` has a fundamental side containing an odd number of terminals. -/
theorem exists_crossing_odd_edgeSide (hT : T.IsTree) {U X : Finset V}
    (hU : Even U.card) (hX : Odd (X ∩ U).card) :
    ∃ d : T.Dart, d.fst ∈ X ∧ d.snd ∉ X ∧ Odd (edgeSide T d.fst d.snd ∩ U).card := by
  classical
  let crossing : Finset T.Dart := univ.filter fun d => d.fst ∈ X ∧ d.snd ∉ X
  let indicator (S : Finset V) (x : V) : ZMod 2 := if x ∈ S then 1 else 0
  let side (d : T.Dart) := edgeSide T d.fst d.snd
  let offset (x : V) := (∑ d ∈ crossing, indicator (side d) x) - indicator X x
  have unchanged {x y : V} (hxy : T.Adj x y) (d : T.Dart)
      (hne : s(x, y) ≠ s(d.fst, d.snd)) : indicator (side d) x = indicator (side d) y := by
    have hreach := (deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hne⟩).reachable
    have hmem : x ∈ side d ↔ y ∈ side d := by
      simp only [side, mem_edgeSide]
      exact ⟨fun h => h.trans hreach, fun h => h.trans hreach.symm⟩
    simp only [indicator, hmem]
  -- Across an edge, only the matching crossing dart can change its side indicator.
  have along_edge {x y : V} (hxy : T.Adj x y) : offset x = offset y := by
    wlog h : x ∈ X ∨ y ∉ X generalizing x y
    · exact (this hxy.symm (Or.inl (not_not.mp (not_or.mp h).2))).symm
    have diff : offset x - offset y =
        (∑ d ∈ crossing, (indicator (side d) x - indicator (side d) y)) -
          (indicator X x - indicator X y) := by
      dsimp only [offset]
      rw [sum_sub_distrib]
      abel
    apply sub_eq_zero.mp
    rw [diff]
    by_cases hcross : x ∈ X ∧ y ∉ X
    · obtain ⟨hx, hy⟩ := hcross
      let xy : T.Dart := ⟨(x, y), hxy⟩
      have hxy' : xy ∈ crossing := mem_filter.mpr ⟨mem_univ _, hx, hy⟩
      rw [sum_eq_single_of_mem xy hxy']
      · simp [side, xy, indicator, hx, hy, mem_edgeSide_self,
          notMem_edgeSide_of_isAcyclic hT.isAcyclic hxy]
      · intro d hd hne
        apply sub_eq_zero.mpr (unchanged hxy d _)
        intro he
        rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨_, h₂⟩
        · exact hne (d.ext xy (Prod.ext h₁.symm h₂.symm))
        · exact hy (h₂.symm ▸ (mem_filter.mp hd).2.1)
    · have hmem : x ∈ X ↔ y ∈ X :=
        ⟨fun hx => not_not.mp (fun hy => hcross ⟨hx, hy⟩),
          fun hy => h.resolve_right (fun hn => hn hy)⟩
      have no_edge (d : T.Dart) (hd : d ∈ crossing) : s(x, y) ≠ s(d.fst, d.snd) := by
        obtain ⟨ha, hb⟩ := (mem_filter.mp hd).2
        intro he
        rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact hb (h₂ ▸ hmem.mp (h₁.symm ▸ ha))
        · exact hb (h₁ ▸ hmem.mpr (h₂.symm ▸ ha))
      rw [sum_eq_zero fun d hd => sub_eq_zero.mpr (unchanged hxy d (no_edge d hd))]
      simp [indicator, hmem]
  obtain ⟨root⟩ := hT.connected.nonempty
  have constant (x : V) : offset x = offset root :=
    (hT.connected x root).apply_eq_of_adj fun _ _ hxy => along_edge hxy
  have count (S : Finset V) : ∑ x ∈ U, indicator S x = ((S ∩ U).card : ZMod 2) := by
    rw [show S ∩ U = U.filter (· ∈ S) by ext x; simp [and_comm]]
    exact sum_boole _ _
  -- The constant offset contributes zero when summed over an even terminal set.
  have hsum : (∑ d ∈ crossing, ((side d ∩ U).card : ZMod 2)) = ((X ∩ U).card : ZMod 2) := by
    apply sub_eq_zero.mp
    simp only [← count, sum_comm (s := crossing) (t := U), ← sum_sub_distrib]
    change (∑ x ∈ U, offset x) = 0
    simp only [constant, sum_const, nsmul_eq_mul, ZMod.natCast_eq_zero_iff_even.mpr hU, zero_mul]
  by_contra! hnone
  apply ZMod.natCast_ne_zero_iff_odd.mpr hX
  rw [← hsum]
  apply sum_eq_zero
  intro d hd
  obtain ⟨ha, hb⟩ := (mem_filter.mp hd).2
  exact ZMod.natCast_eq_zero_iff_even.mpr (hnone d ha hb)

end Cslib.ForMathlib.SimpleGraph
