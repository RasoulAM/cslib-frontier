/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PortInput
import CslibFrontier.Computability.Complexity.Parameterized.OCT.ClosureTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Batteries.Data.Vector.Lemmas

/-!
# Numeric preprocessing of the OCT torso

The input gives the interior length and the numbered port graph. The output
lists retained interior positions in their original order and keeps the whole
table in the original numbering. Discarded interior vertices can be used as
pivots. Neither kind of port can be a pivot, even when the cut procedure omits it.

## Main results

* `Cslib.Complexity.OCT.Preprocess.PolyTime.torso` computes the ordered positions
  and the full row-major torso table from a polynomial-time cut procedure.
-/

namespace Cslib.Complexity.OCT.Preprocess

open Network Weights Turing.MultiTapeTM Finset

private def prepare (p : CutInput → List Bool) (a : ℕ × CutInput) :=
  let mask := p a.2
  let pivots := (List.range a.2.sources.length).map fun i =>
    decide (i < a.1) && !(mask.getD i false)
  ((List.range a.1).filter fun i => mask.getD i false, Closure.tableBits a.2.matrix pivots)

variable {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
  (G : Instance W H) (hg : Enumerates G) (L : Finset (Fin (dim W H)))

private theorem retained (i : Fin (Fintype.card H)) :
    (onList G.h hg.hnodup hg.htotal i ∈ (L.map (vertices G hg).toEmbedding).toLeft) ↔
      Fin.castAdd (Fintype.card W * 2 + Fintype.card W * 2) i ∈ L := by
  rw [mem_toLeft, ← show vertices G hg (Fin.castAdd _ i) =
    Sum.inl (onList G.h hg.hnodup hg.htotal i) by simp [vertices, sumEnum]]
  exact mem_map' _

private theorem pivots_eq :
    (List.range (dim W H)).map (fun i =>
      decide (i < Fintype.card H) && !((List.ofFn fun j => decide (j ∈ L)).getD i false)) =
      List.ofFn (omitted (L.map (vertices G hg).toEmbedding).toLeft ∘ vertices G hg) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map (f := omitted _ ∘ _)]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.getD_ofFn]
  induction i using Fin.addCases with
  | left j =>
    rw [show vertices G hg (Fin.castAdd _ j) = Sum.inl (onList G.h hg.hnodup hg.htotal j) by
      simp [vertices, sumEnum]]
    simp only [omitted, retained G hg L j, Fin.val_castAdd, j.isLt, decide_true, Bool.true_and,
      decide_not]
  | right j => simp [vertices, sumEnum, omitted]

private theorem positions_eq :
    let e := onList G.h hg.hnodup hg.htotal
    let _ := LinearOrder.lift' e.symm e.symm.injective
    let Z := (L.map (vertices G hg).toEmbedding).toLeft
    (List.range (Fintype.card H)).filter (fun i =>
      (List.ofFn fun j => decide (j ∈ L)).getD i false) =
      (List.ofFn (Fintype.orderIsoFinOfCardEq ↥Z rfl)).map (fun v => (e.symm v.val).val) := by
  intro e inst Z
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  have h := ofFn_retained G.h hg.hnodup hg.htotal Z
  change (List.ofFn (Fintype.orderIsoFinOfCardEq ↥Z rfl)).map Subtype.val = _ at h
  refine Eq.trans ?_ (congrArg (List.map (fun v => (e.symm v).val)) h.symm |>.trans List.map_map)
  have hlist : G.h = (List.finRange _).map e := by
    rw [← List.ofFn_eq_map]
    exact (ofFn_onList _ _ _).symm
  rw [hlist, List.filter_map, List.map_map]
  simp only [Function.comp_def, Equiv.symm_apply_apply]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro i _
  rw [List.getD_ofFn_of_lt _ (show i.val < dim W H from
    lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))]
  exact decide_eq_decide.mpr (retained G hg L i).symm

/-- One machine, independent of the name types and instance size, returns
the original positions of all retained vertices in the order used for the
transfer matrices, followed by the full torso table. The interior length is
unary and each returned position is unary. No cut guarantee is required. -/
public theorem PolyTime.torso {f : Procedure} (hf : PolyTime f) :
    ∃ run : ℕ × CutInput → List ℕ × List Bool,
      ComputableInPolyTime run (encProd encUnary encCutInput) (encProd (encList encUnary) encBits) ∧
      ∀ {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
        (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G),
        let e := onList G.h hg.hnodup hg.htotal
        let _ := LinearOrder.lift' e.symm e.symm.injective
        let Z := wrap f G hg
        let t := torsoTable G hg Z
        run (G.h.length, portInput G) =
          ((List.ofFn (Fintype.orderIsoFinOfCardEq ↥Z rfl)).map (fun v => (e.symm v.val).val),
            adjacencyMatrix fun i j => (t.get i).get j) := by
  obtain ⟨p, hp, spec⟩ := hf
  refine ⟨prepare p, ?_, ?_⟩
  · polytime [prepare]
  intro W H _ _ _ _ G _ _ hg
  have len : G.h.length = Fintype.card H := by
    rw [← List.toFinset_card_of_nodup hg.hnodup, hg.htotal, card_univ]
  let L := f _ (adjacency G hg) (sources G hg) (sinks G hg)
  rw [portInput_eq G hg, len]
  simp only [prepare, spec, List.length_ofFn]
  rw [pivots_eq G hg L, Closure.tableBits_eq]
  refine Prod.ext (positions_eq G hg L) ?_
  simp [torsoTable, adjacency, wrap, L]

end Cslib.Complexity.OCT.Preprocess
