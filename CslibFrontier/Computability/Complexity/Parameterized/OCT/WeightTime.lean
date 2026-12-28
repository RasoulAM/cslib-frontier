/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Weights
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.STCON
import CslibFrontier.Computability.Complexity.Parameterized.OCT.IsolationTime
import CslibFrontier.Computability.Complexity.Parameterized.OCT.LabelTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic labels from the numbered torso

The two matching patterns use compact row numbers. A torso lookup instead needs
the original position in the full table. Source and sink ports occupy distinct
blocks following all original interiors, including the discarded ones.

## Main results

* `Cslib.Complexity.OCT.Weights.labelAt_eq` identifies the two weighted patterns
  from the same row-major table and retained positions.
* `Cslib.Complexity.OCT.Weights.computableInPolyTime_labelAt` computes their entries
  using a unary budget for the isolation bound.
-/

namespace Cslib.Complexity.OCT.Weights

open Network Cslib.ForMathlib.Digraph Turing.MultiTapeTM

private def support (h w : ℕ) (keep : List ℕ) (bits : List Bool) (rev : Bool) (i j : ℕ) :=
  let n := keep.length
  let pos := fun k => keep.getD k 0
  let edge := fun a b => bits.getD (a * (h + (w * 2 + w * 2)) + b) false
  decide (j = i) || if rev then
      edge (pos i) (if j < n then pos j else h + (w * 2 + (j - n)))
    else
      let r := pos (if i < n then i else i - n)
      if j < n then edge (pos j) r
      else if j < n + n then false
      else edge (h + (j - (n + n))) r

private theorem support_time {α : Type} {enc : α ↪ List Bool} {h w i j : α → ℕ}
    {keep : α → List ℕ} {bits : α → List Bool} {rev : α → Bool}
    (hh : ComputableInPolyTime h enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime keep enc (encList encUnary))
    (ht : ComputableInPolyTime bits enc encBits) (hr : ComputableInPolyTime rev enc encBool)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => support (h x) (w x) (keep x) (bits x) (rev x) (i x) (j x))
      enc encBool := by
  polytime [support]

variable {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
  (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G)
  (Z : Finset H) (e : Fin (Fintype.card ↥Z) ≃ ↥Z)

private def kept :=
  List.ofFn fun i => ((onList G.h hg.hnodup hg.htotal).symm (e i).val).val

private def table :=
  adjacencyMatrix fun i j => ((torsoTable G hg Z).get i).get j

private def position (u : PortVertex W ↥Z) :=
  ((vertices G hg).symm (portEmbedding Z u)).val

private theorem read_edge (u v : PortVertex W ↥Z) :
    (table G hg Z).getD (position G hg Z u * dim W H + position G hg Z v) false = true ↔
      (torso (portGraph G.outside G.cross G.base) (portEmbedding Z)).Adj u v := by
  rw [table, position, position, getD_adjacencyMatrix]
  exact torsoTable_correct G hg Z u v

omit [DecidableRel G.outside] [DecidableRel G.cross] in
private theorem read_interior (i : Fin (Fintype.card ↥Z)) :
    (kept G hg Z e).getD i 0 = position G hg Z (.inl (e i)) := by
  rw [kept, List.getD_ofFn]
  simp [position, vertices, sumEnum, portEmbedding]

omit [DecidableRel G.outside] [DecidableRel G.cross] in
private theorem read_source (p : W × Bool) :
    Fintype.card H + ((portEnum (onList G.w hg.wnodup hg.wtotal)).symm p).val =
      position G hg Z (.inr (.inl p)) := by
  simp [position, vertices, sumEnum, portEmbedding]

omit [DecidableRel G.outside] [DecidableRel G.cross] in
private theorem read_sink (p : W × Bool) :
    Fintype.card H + (Fintype.card W * 2 +
      ((portEnum (onList G.w hg.wnodup hg.wtotal)).symm p).val) =
      position G hg Z (.inr (.inr p)) := by
  simp [position, vertices, sumEnum, portEmbedding]
  omega

private theorem forward_support (u : ↥Z ⊕ ↥Z) (v : (↥Z ⊕ ↥Z) ⊕ (W × Bool)) :
    let r := sumEnum e e
    let c := sumEnum r (portEnum (onList G.w hg.wnodup hg.wtotal))
    support (Fintype.card H) (Fintype.card W) (kept G hg Z e) (table G hg Z) false
      (r.symm u) (c.symm v) = true ↔
        forward (torso (portGraph G.outside G.cross G.base) (portEmbedding Z)) u v := by
  have len : (kept G hg Z e).length = Fintype.card ↥Z := List.length_ofFn
  rcases u with a | a <;> rcases v with (b | b) | p <;>
    simp [forward, copyPattern_iff, support, sumEnum, len, -List.getD_eq_getElem?_getD,
      -Fintype.card_coe, read_interior, read_source G hg Z, read_edge, Fin.val_inj,
      show ∀ j : ℕ, ¬ Fintype.card ↥Z + Fintype.card ↥Z + j < Fintype.card ↥Z by omega]
  all_goals omega

private theorem reverse_support (u : ↥Z) (v : ↥Z ⊕ (W × Bool)) :
    let c := sumEnum e (portEnum (onList G.w hg.wnodup hg.wtotal))
    support (Fintype.card H) (Fintype.card W) (kept G hg Z e) (table G hg Z) true
      (e.symm u) (c.symm v) = true ↔
        OCT.reverse (torso (portGraph G.outside G.cross G.base) (portEmbedding Z)) u v := by
  have len : (kept G hg Z e).length = Fintype.card ↥Z := List.length_ofFn
  cases v <;>
    simp [OCT.reverse, support, sumEnum, len, -List.getD_eq_getElem?_getD,
      -Fintype.card_coe, read_interior, read_sink G hg Z, read_edge, Fin.val_inj]
  omega

/-- Read one signed label. The forward pattern numbers both blocks of rows
before the source ports. The reverse pattern numbers only the original rows
before the sink ports. Both use the same grid of isolation weights. -/
public def labelAt (h w : ℕ) (keep : List ℕ) (bits : List Bool) (rev : Bool) (i j : ℕ) : ℤ :=
  let L := keep.length + keep.length + w * 2
  Matching.entry (support h w keep bits rev i j) (fun k => Isolation.weightAt L k i j)
    L (Isolation.count L) (Isolation.bound L)

/-- The labels computed on the two words returned by torso preprocessing agree
with both typed matrices, for any chosen order of the retained interiors. -/
public theorem labelAt_eq :
    let A : Input W ↥Z := ⟨e, onList G.w hg.wnodup hg.wtotal⟩
    let t := torsoTable G hg Z
    let E := torso (portGraph G.outside G.cross G.base) (portEmbedding Z)
    let _ := torsoDec G hg Z t rfl
    let keep := (List.ofFn e).map (fun v => ((onList G.h hg.hnodup hg.htotal).symm v.val).val)
    let f := labelAt (Fintype.card H) (Fintype.card W) keep
      (adjacencyMatrix fun i j => (t.get i).get j)
    let r := sumEnum e e
    let p := portEnum A.base
    (∀ u v, f false (r.symm u) ((sumEnum r p).symm v) = A.forwardLabels E u v) ∧
      (∀ u v, f true (e.symm u) ((sumEnum e p).symm v) = A.reverseLabels E u v) := by
  intro A t E inst keep f r p
  have hk : keep = kept G hg Z e := by
    unfold keep kept
    rw [List.map_ofFn]
    rfl
  have len : keep.length = Fintype.card ↥Z := by rw [hk, kept, List.length_ofFn]
  constructor
  · intro u v
    dsimp only [f, labelAt]
    rw [len, hk]
    apply Matching.entry_eq_label (forward E) _ _ _ u v
    · exact Bool.eq_iff_iff.mpr ((forward_support G hg Z e u v).trans decide_eq_true_iff.symm)
    · intro k
      exact Isolation.weightAt_eq (grid W ↥Z) k
        (indices r (Nat.le_add_right _ _) u) (indices (sumEnum r p) le_rfl v)
  · intro u v
    dsimp only [f, labelAt]
    rw [len, hk]
    apply Matching.entry_eq_label (OCT.reverse E) _ _ _ u v
    · exact Bool.eq_iff_iff.mpr ((reverse_support G hg Z e u v).trans decide_eq_true_iff.symm)
    · intro k
      have h : Fintype.card ↥Z ≤ Fintype.card ↥Z + Fintype.card ↥Z := Nat.le_add_right _ _
      exact Isolation.weightAt_eq (grid W ↥Z) k
        (indices e (h.trans (Nat.le_add_right _ _)) u)
        (indices (sumEnum e p) (Nat.add_le_add_right h _) v)

open Turing.MultiTapeTM.ComputableInPolyTime in
/-- Compute the signed integer label in polynomial time with a unary budget
covering the isolation bound. No promise is needed on the positions or bits. -/
public theorem computableInPolyTime_labelAt {α : Type} {enc : α ↪ List Bool}
    {h w i j B : α → ℕ} {keep : α → List ℕ} {bits : α → List Bool} {rev : α → Bool}
    (hh : ComputableInPolyTime h enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime keep enc (encList encUnary))
    (ht : ComputableInPolyTime bits enc encBits) (hr : ComputableInPolyTime rev enc encBool)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary)
    (hb : ∀ x, Isolation.bound ((keep x).length + (keep x).length + w x * 2) ≤ B x) :
    ComputableInPolyTime (fun x => labelAt (h x) (w x) (keep x) (bits x) (rev x) (i x) (j x))
      enc encIntBin := by
  let L (x : α) := (keep x).length + (keep x).length + w x * 2
  have hL : ComputableInPolyTime L enc encUnary := by polytime [L]
  have hbnd := Isolation.computableInPolyTime_bound hL hB hb
  exact Matching.computableInPolyTime_entry (w := fun x k => Isolation.weightAt (L x) k (i x) (j x))
    (support_time hh hw hk ht hr hi hj)
    (Isolation.computableInPolyTime_weightAt (hL.comp' (fst _ _)) (hbnd.comp' (fst _ _))
      (snd _ _) (hi.comp' (fst _ _)) (hj.comp' (fst _ _)))
    hL (Isolation.computableInPolyTime_count hL hbnd) hbnd

end Cslib.Complexity.OCT.Weights
