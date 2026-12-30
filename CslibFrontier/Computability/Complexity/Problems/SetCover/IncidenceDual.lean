/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.HittingSetGap
public import CslibFrontier.Computability.Complexity.Problems.SetCover.Gap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Data.List.GetD

/-!
# Incidence duality from Hitting Set to Set Cover

Each subset index becomes an element to cover. Each ground-list entry supplies one candidate
set of the indices it meets. The index representation also handles repeated subsets and repeated
ground entries.

## Main definitions

* `Cslib.Complexity.SetSystem.incidenceDual`: the dual set system.
* `Cslib.Complexity.HittingSet.toSetCover`: incidence duality with the original budget.

## Main results

* `Cslib.Complexity.HittingSet.toSetCover_mem_iff`: the dual preserves budget feasibility.
* `Cslib.Complexity.SetSystem.IsTwoUniform.isFrequencyTwo_incidenceDual`: for duplicate-free
  ground lists, two-uniformity becomes frequency two in the dual.
* `Cslib.Complexity.HittingSet.computableInPolyTime_toSetCover`: the dual reduction is
  polynomial-time.
* `Cslib.Complexity.VertexCover.mapsTo_toSetCover_gap`: cover gaps transfer through the edge
  incidence system.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Make subset indices the new ground list. The candidate for `v` contains each index whose
subset contains `v`. There is one candidate for each entry of the original ground list. -/
@[expose] def SetSystem.incidenceDual (S : SetSystem) : SetSystem :=
  ⟨List.range S.sets.length, S.ground.map fun v =>
    (List.range S.sets.length).filter fun j => decide (v ∈ S.sets.getD j [])⟩

/-- Without repeated ground entries, the dual of a two-uniform system has exactly two candidate
entries per ground element. -/
theorem SetSystem.IsTwoUniform.isFrequencyTwo_incidenceDual {S : SetSystem}
    (hS : S.IsTwoUniform) (hnd : S.ground.Nodup) : S.incidenceDual.IsFrequencyTwo := by
  intro j hj
  have hj' : j < S.sets.length := List.mem_range.mp hj
  let A := S.sets.getD j []
  have hA : A ∈ S.sets := by
    rw [show A = S.sets[j] from List.getD_eq_getElem _ _ hj']
    exact List.getElem_mem _
  obtain ⟨hlen, hnodup, hsub⟩ := hS A hA
  simp only [incidenceDual, List.countP_map]
  calc
    _ = S.ground.countP (fun v => decide (v ∈ A)) := by
      refine List.countP_congr fun v _ => ?_
      simp only [Function.comp_apply, List.mem_filter, List.mem_range, hj', true_and,
        decide_eq_true_eq, A]
    _ = A.length := by
      rw [List.countP_eq_length_filter]
      apply List.Perm.length_eq
      refine (List.perm_ext_iff_of_nodup (hnd.filter _) hnodup).2 fun v => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hv => ⟨hsub hv, hv⟩⟩
    _ = 2 := hlen

private theorem computableInPolyTime_incidenceColumn :
    ComputableInPolyTime (fun x : SetSystem × ℕ =>
      (List.range x.1.sets.length).filter fun j => decide (x.2 ∈ x.1.sets.getD j []))
      (encProd encSetSystem encNat) (encList encNat) := by
  have htest : ComputableInPolyTime
      (fun x : (SetSystem × ℕ) × ℕ => decide (x.1.2 ∈ x.1.1.sets.getD x.2 []))
      (encProd (encProd encSetSystem encNat) encUnary) encBool := by fun_prop
  have hrange : ComputableInPolyTime (fun x : SetSystem × ℕ => List.range x.1.sets.length)
      (encProd encSetSystem encNat) (encList encUnary) := by fun_prop
  simpa only [Function.comp_def, List.map_id] using
    (ComputableInPolyTime.map (f := id) ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.filterWithInput hrange htest)

/-- The incidence dual is polynomial-time, including encoding the subset indices in binary. -/
@[fun_prop]
theorem SetSystem.computableInPolyTime_incidenceDual :
    ComputableInPolyTime SetSystem.incidenceDual encSetSystem encSetSystem := by
  have hground : ComputableInPolyTime (fun S : SetSystem => List.range S.sets.length)
      encSetSystem (encList encNat) := by
    have h : ComputableInPolyTime (fun S : SetSystem => List.range S.sets.length)
        encSetSystem (encList encUnary) := by fun_prop
    simpa only [Function.comp_def, List.map_id] using
      (ComputableInPolyTime.map (f := id) ComputableInPolyTime.unary_to_binary).comp h
  have hsets := ComputableInPolyTime.mapWithInput
    (f := fun S v => (List.range S.sets.length).filter fun j => decide (v ∈ S.sets.getD j []))
    (encSetSystem_ground_polyTime ComputableInPolyTime.id') computableInPolyTime_incidenceColumn
  unfold SetSystem.incidenceDual
  fun_prop

namespace HittingSet

/-- The dual Set Cover instance retains the Hitting Set budget. -/
@[expose] def toSetCover (x : HittingSetInstance) : SetCoverInstance :=
  ⟨x.system.incidenceDual, x.k⟩

private theorem mem_incidenceDual_set_iff (S : SetSystem) (i : Fin S.incidenceDual.sets.length)
    (j : ℕ) :
    j ∈ S.incidenceDual.sets[i] ↔ j < S.sets.length ∧
      S.ground[i.val]'(by simpa [SetSystem.incidenceDual] using i.isLt) ∈ S.sets.getD j [] := by
  change j ∈ (S.ground.map fun v =>
    (List.range S.sets.length).filter fun j => decide (v ∈ S.sets.getD j []))[i.val]'(by
      simpa [SetSystem.incidenceDual] using i.isLt) ↔ _
  simp only [List.getElem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- Covering every subset index within budget is equivalent to hitting every original subset
within budget. Distinct selected indices with the same ground value can be identified. -/
theorem toSetCover_mem_iff (x : HittingSetInstance) : toSetCover x ∈ SetCover ↔ x ∈ HittingSet := by
  classical
  obtain ⟨S, k⟩ := x
  let label (i : Fin S.incidenceDual.sets.length) :=
    S.ground[i.val]'(by simpa [SetSystem.incidenceDual] using i.isLt)
  rw [mem_SetCover_iff, mem_HittingSet_iff]
  constructor
  · rintro ⟨C, hC, hk⟩
    refine ⟨C.image label, ?_, Finset.card_image_le.trans hk, ?_⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
      exact List.getElem_mem _
    · intro A hA
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hA
      obtain ⟨i, hi, hji⟩ := hC j (List.mem_range.2 hj)
      have h := (mem_incidenceDual_set_iff S i j).1 hji
      exact ⟨label i, Finset.mem_image_of_mem _ hi, by
        simpa only [List.getD_eq_getElem _ _ hj] using h.2⟩
  · rintro ⟨H, hground, hk, hH⟩
    let index (v : {v // v ∈ H}) : Fin S.incidenceDual.sets.length :=
      ⟨S.ground.idxOf v.val, by
        simpa [SetSystem.incidenceDual] using List.idxOf_lt_length_iff.2 (hground v.val v.property)⟩
    refine ⟨H.attach.image index, ?_, Finset.card_image_le.trans (Finset.card_attach.trans_le hk)⟩
    intro j hj
    have hlt : j < S.sets.length := List.mem_range.1 hj
    obtain ⟨v, hv, hmem⟩ := hH S.sets[j] (List.getElem_mem hlt)
    refine ⟨index ⟨v, hv⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    apply (mem_incidenceDual_set_iff S _ j).2
    refine ⟨hlt, ?_⟩
    change S.ground[S.ground.idxOf v]'(List.idxOf_lt_length_iff.2 (hground v hv)) ∈
      S.sets.getD j []
    rw [List.getElem_idxOf, List.getD_eq_getElem _ _ hlt]
    exact hmem

/-- The incidence dual reduction with its budget is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toSetCover :
    ComputableInPolyTime toSetCover encHittingSet encSetCover := by
  fun_prop [toSetCover]

/-- The incidence dual preserves no-instances of the gap when the original system admits a
hitting set. The feasibility hypothesis supplies the coverable side condition of `GapSetCover`. -/
theorem toSetCover_mem_no_gap {r : ℝ} {x : HittingSetInstance}
    (hx : x ∈ (GapHittingSet r).no)
    (hfeas : ∃ k, (⟨x.system, k⟩ : HittingSetInstance) ∈ HittingSet) :
    toSetCover x ∈ (GapSetCover r).no := by
  obtain ⟨k, hk⟩ := hfeas
  have hcover : x.system.incidenceDual.Coverable :=
    (mem_SetCover_iff_optCoverSize.1 ((toSetCover_mem_iff _).2 hk)).1
  have hopt : (⟨x.system, x.system.incidenceDual.optCoverSize⟩ : HittingSetInstance) ∈ HittingSet :=
    (toSetCover_mem_iff _).1 (mem_SetCover_iff_optCoverSize.2 ⟨hcover, le_rfl⟩)
  exact mem_no_GapSetCoverFn.2 ⟨hcover, hx.2 _ hopt, hx.1⟩

end HittingSet

/-- The edge incidence dual is always coverable and preserves both sides of the Vertex Cover
gap with the same ratio and budget. -/
theorem VertexCover.mapsTo_toSetCover_gap (r : ℝ) :
    Set.MapsTo (HittingSet.toSetCover ∘ VertexCover.toGapHittingSet)
      (GapVertexCover r).yes (GapSetCover r).yes ∧
    Set.MapsTo (HittingSet.toSetCover ∘ VertexCover.toGapHittingSet)
      (GapVertexCover r).no (GapSetCover r).no := by
  obtain ⟨hy, hn⟩ := VertexCover.mapsTo_toGapHittingSet r
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · apply mem_yes_GapSetCoverFn.2
    exact mem_SetCover_iff_optCoverSize.1 ((HittingSet.toSetCover_mem_iff _).2 (hy hx))
  · apply HittingSet.toSetCover_mem_no_gap (hn hx)
    have hcover := x.graph.vertexCoverNum_mem_VertexCover
    have hcard := (mem_VertexCover_iff_exists_card_le_mk.1 hcover).1
    exact ⟨x.graph.vertexCoverNum,
      (VertexCover.edgeSetSystem_mem_HittingSet_iff _ _).2 (by rwa [min_eq_left hcard])⟩

end Cslib.Complexity
