/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.EssentialBypass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.Product
import CslibFrontier.Tactic.PolyTime
import Batteries.Data.Vector.Lemmas

/-!
# Computing the port graph for cut-cover preprocessing

Read the interior names first. Each boundary occurrence contributes two consecutive
sources, one per color, and two corresponding sinks in a separate block. The same
order determines the rows, columns and both terminal masks.

## Main results

* `Cslib.Complexity.OCT.Preprocess.portInput_eq` identifies all three words with
  the numbered graph when the two lists enumerate their vertex types.
* `Cslib.Complexity.OCT.Preprocess.computableInPolyTime_portInput` constructs the
  words from the lists, interior coloring and two edge tests.
-/

public section

namespace Cslib.Complexity.OCT.Preprocess

open Network Weights Turing.MultiTapeTM

/-- Emit the row-major adjacency bits and terminal masks of the port graph.
Every occurrence contributes its own positions, even on incomplete lists. -/
@[expose] def portInput {W H : Type*} (G : Instance W H) [DecidableRel G.outside]
    [DecidableRel G.cross] : CutInput :=
  let ports := G.w ×ˢ [false, true]
  let vs : List (PortVertex W H) := G.h.map Sum.inl ++
    (ports.map (fun p => Sum.inr (Sum.inl p)) ++ ports.map (fun p => Sum.inr (Sum.inr p)))
  let D := portGraph G.outside G.cross G.base
  ⟨vs.flatMap fun u => vs.map fun v => decide (D.Adj u v),
    vs.map fun u => u.elim (fun _ => false) (fun p => p.elim (fun _ => true) (fun _ => false)),
    vs.map fun u => u.elim (fun _ => false) (fun p => p.elim (fun _ => false) (fun _ => true))⟩

/-- Changing the names on both lists preserves every adjacency bit and both
terminal masks. Neither injectivity nor agreement of boundary edges is needed. -/
theorem portInput_map {W H W' H' : Type*} (G : Instance W H) (F : Instance W' H')
    [DecidableRel G.outside] [DecidableRel G.cross] [DecidableRel F.outside]
    [DecidableRel F.cross] (f : W → W') (g : H → H')
    (hw : F.w = G.w.map f) (hh : F.h = G.h.map g)
    (hc : ∀ x y, F.cross (f x) (g y) ↔ G.cross x y)
    (ho : ∀ x y, F.outside (g x) (g y) ↔ G.outside x y)
    (hb : ∀ y, F.base (g y) = G.base y) :
    portInput F = portInput G := by
  have ep := Cslib.ForMathlib.List.product_map_map G.w [false, true] f (@id Bool)
  simp only [List.map_id_fun, id_eq] at ep
  simp only [portInput, portGraph, hh, List.map_map, Function.comp_def, hw, ep, List.map_append,
    decide_false, List.map_const', List.flatMap_append, List.flatMap_map, ho, Prod.map_fst, hc, hb,
    Prod.map_snd, id_eq, Sum.elim_inl, Sum.elim_inr, CutInput.mk.injEq, and_self, and_true]
  congr!

/-- With exact enumerations, the computed input uses the same numbering as the
cut-cover procedure on the original instance. -/
theorem portInput_eq {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
    (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G) :
    portInput G = ⟨adjacencyMatrix (fun i j => ((adjacency G hg).get i).get j),
      List.ofFn (fun i => decide (i ∈ sources G hg)),
      List.ofFn (fun i => decide (i ∈ sinks G hg))⟩ := by
  dsimp only [portInput]
  rw [← ofFn_vertices G hg]
  congr 1
  · simp only [adjacencyMatrix, adjacency, Vector.get_ofFn, List.ofFn_eq_map, List.flatMap_map,
      List.map_map, Function.comp_def]
  all_goals
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply, sources, sinks, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_eq]
    rcases vertices G hg i with v | (p | p) <;> simp

/-- A polynomial-time machine can prepare the cut-cover input even for infinite
name types. Neither boundary edges nor a completeness certificate are needed. -/
theorem computableInPolyTime_portInput {α W H : Type} {enc : α ↪ List Bool}
    {ew : W ↪ List Bool} {eh : H ↪ List Bool} {A : α → Instance W H}
    [∀ a, DecidableRel (A a).outside] [∀ a, DecidableRel (A a).cross]
    (hw : ComputableInPolyTime (fun a => (A a).w) enc (encList ew))
    (hh : ComputableInPolyTime (fun a => (A a).h) enc (encList eh))
    (hb : ComputableInPolyTime (fun p : α × H => (A p.1).base p.2) (encProd enc eh) encBool)
    (hcross : ComputableInPolyTime (fun p : α × W × H => decide ((A p.1).cross p.2.1 p.2.2))
      (encProd enc (encProd ew eh)) encBool)
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((A p.1).outside p.2.1 p.2.2))
      (encProd enc (encProd eh eh)) encBool) :
    ComputableInPolyTime (fun a => portInput (A a)) enc encCutInput := by
  let ep := encProd ew encBool
  let ev := encSum eh (encSum ep ep)
  have ha : ComputableInPolyTime (fun p : α × PortVertex W H × PortVertex W H =>
      let G := A p.1
      decide ((portGraph G.outside G.cross G.base).Adj p.2.1 p.2.2))
      (encProd enc (encProd ev ev)) encBool := by
    have h : ComputableInPolyTime (fun p : α × PortVertex W H × PortVertex W H =>
        let G := A p.1
        let hit := fun v (q : W × Bool) => decide (G.cross q.1 v ∧ G.base v = q.2)
        p.2.1.elim
          (fun u => p.2.2.elim (fun v => decide (G.outside u v ∨ G.outside v u))
            (fun q => q.elim (fun _ => false) (hit u)))
          (fun s => s.elim (fun q => p.2.2.elim (fun v => hit v q) (fun _ => false))
            (fun _ => false)))
        (encProd enc (encProd ev ev)) encBool := by polytime
    apply h.of_enc_eq
    rintro ⟨_, (_ | (_ | _)), (_ | (_ | _))⟩ <;> rfl
  simp only [portInput, SProd.sprod, List.product]
  apply encCutInput_mk_polyTime
  all_goals
    apply (bits_encList_polyTime encBool).2.comp'
    polytime

end Cslib.Complexity.OCT.Preprocess
