/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.MinorTime
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PortInput
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RankShortlist
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeGuard
import CslibFrontier.Computability.Complexity.Parameterized.OCT.RankCover
import CslibFrontier.Computability.Complexity.Parameterized.OCT.TorsoTime
import CslibFrontier.Computability.Complexity.Parameterized.OCT.WeightTime
import CslibFrontier.Tactic.PolyTime

/-!
# From a numbered port graph to the padded OCT minors

Run the rank-loss shortlist and successive bypasses, retaining the original
positions of the surviving interiors. Compare the isolation bound with the
unary budget in binary before constructing the two tables on the torso.

## Main results

* `Cslib.Complexity.OCT.Weights.bound_le_of_restart` shows that an accepted
  restart covers the isolation bound for this cut procedure.
* `Cslib.Complexity.OCT.Weights.computableInPolyTime_prepareMinors` computes the
  positions and ordered pairs of minors on a deterministic multitape machine.
-/

public section

namespace Cslib.Complexity.OCT.Weights

open Network Preprocess RankLoss Cslib.ForMathlib.Digraph
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The cubic coefficient `2 * 3 * 4 ^ 3 + 2` counts two columns per retained
interior and two source ports per boundary vertex. The cover size is at most
three times the cube of the total number of ports. -/
abbrev gridFactor : ℕ := 386

/-- For the rank-loss cover, the restart threshold with the cubic grid factor
already includes enough fuel for both orientations of the isolation family. -/
theorem bound_le_of_restart {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
    (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G)
    {k I i B : ℕ} (hw : Fintype.card W ≤ k + 1)
    (h : Resources.base k I (Isolation.budget gridFactor k) i ≤ B) :
    Isolation.bound (grid W ↥(wrap (bypassCover shortlist) G hg)) ≤ B := by
  have size : (wrap (bypassCover shortlist) G hg).card ≤ 64 * 3 * Fintype.card W ^ 3 :=
    Preprocess.card_le (fun _ F S T _ _ => cover_card_le F S T) G hg
  have hc : grid W ↥(wrap (bypassCover shortlist) G hg) ≤ gridFactor * (k + 1) ^ 3 := by
    have := Nat.pow_le_pow_left hw 3
    have : k + 1 ≤ (k + 1) ^ 3 := Nat.le_self_pow (by decide) _
    simp only [grid, Fintype.card_coe, gridFactor]
    omega
  apply (Isolation.grid_le_budget hc).2.trans
  refine le_trans ?_ h
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

/-- Input to the guarded construction of the two transfer tables. -/
structure MinorInput where
  /-- Available fuel for the isolation bound. -/
  budget : ℕ
  /-- Number of boundary vertices before expanding them to ports. -/
  boundary : ℕ
  /-- Number of interior vertices before preprocessing. -/
  interior : ℕ
  /-- Numbered port graph with source and sink masks. -/
  graph : CutInput

/-- Three delimited unary words for the budget and the two sizes, followed by
the row-major graph and its two terminal masks. -/
enc_structure encMinorInput : MinorInput where
  budget : encUnary,
  boundary : encUnary,
  interior : encUnary,
  graph : encCutInput

private example (x : MinorInput) :
    encMinorInput x = encProd encUnary (encProd encUnary (encProd encUnary encCutInput))
      (x.budget, x.boundary, x.interior, x.graph) := rfl

/-- A single polynomial-time machine takes a unary budget, two unary dimensions
and a port graph. On enumerated instances it returns the original unary positions
in torso order and the paired padded minors in port order. The empty word signals
insufficient budget. Every success starts with a tag bit, even for an empty torso. -/
theorem computableInPolyTime_prepareMinors :
    ∃ g : MinorInput → Option (List ℕ × List (List (List ℤ × List ℤ))),
      ComputableInPolyTime g encMinorInput
        (encSilentOption (encProd (encList encUnary) encMinorTable)) ∧
      ∀ {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
        (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G)
        (B : ℕ),
        let e := onList G.h hg.hnodup hg.htotal
        let _ := LinearOrder.lift' e.symm e.symm.injective
        let Z := wrap (bypassCover shortlist) G hg
        let t := torsoTable G hg Z
        let _ := torsoDec G hg Z t rfl
        let A : Input W ↥Z :=
          ⟨(Fintype.orderIsoFinOfCardEq ↥Z rfl).toEquiv, onList G.w hg.wnodup hg.wtotal⟩
        let rows := A.rows (torso (portGraph G.outside G.cross G.base) (portEmbedding Z))
        g ⟨B, Fintype.card W, G.h.length, portInput G⟩ =
          if Isolation.bound (grid W ↥Z) ≤ B then
            some ((List.ofFn A.interior).map (fun v => (e.symm v.val).val),
              List.ofFn fun i => List.ofFn fun j =>
                let v := A.interior i
                let p := portEnum A.base j
                (rows.copies v p, rows.originals v p))
          else none := by
  obtain ⟨f, hf, spec⟩ := polyTime_shortlist.bypassCover.torso
  let t (x : MinorInput) := f (x.interior, x.graph)
  let ok (x : MinorInput) := decide
    (Isolation.bound ((t x).1.length + (t x).1.length + x.boundary * 2) ≤ x.budget)
  -- Empty dimensions on failure keep the label reader polynomial on all inputs.
  let w (x : MinorInput) := if ok x then x.boundary else 0
  let keep (x : MinorInput) := if ok x then (t x).1 else []
  let a (x : MinorInput) := labelAt x.interior (w x) (keep x) (t x).2
  refine ⟨fun x => if ok x then some (keep x, minorTable (keep x).length (w x) (a x))
    else none, ?_, ?_⟩
  · have ht : ComputableInPolyTime t encMinorInput (encProd (encList encUnary) encBits) :=
      hf.comp' (by polytime)
    have hOK : ComputableInPolyTime ok encMinorInput encBool := by
      unfold ok Isolation.bound Isolation.threshold Isolation.rounds
      apply binary_le'
      · polytime
      · polytime
    have hw : ComputableInPolyTime w encMinorInput encUnary := hOK.ite' (by polytime) (const 0)
    have hk : ComputableInPolyTime keep encMinorInput (encList encUnary) :=
      hOK.ite' ht.fst' (const [])
    have hb (x : MinorInput) :
        Isolation.bound ((keep x).length + (keep x).length + w x * 2) ≤ x.budget + 2 := by
      by_cases yes : ok x = true
      · simp only [keep, w, yes, ↓reduceIte]
        exact le_trans (of_decide_eq_true yes) (Nat.le_add_right _ _)
      · simp only [keep, w, ite_eq_right yes, List.length_nil, zero_mul, add_zero]
        change 2 ≤ x.budget + 2
        exact Nat.le_add_left _ _
    have ha (rev : Bool) : ComputableInPolyTime
        (fun p : TableIndex MinorInput => a p.ctx rev p.row p.col)
        (encTableIndex encMinorInput) encIntBin := by
      have ctx := encTableIndex_ctx_polyTime encMinorInput id'
      exact computableInPolyTime_labelAt (by polytime) (hw.comp' ctx) (hk.comp' ctx)
        (ht.snd'.comp' ctx) (const rev) (encTableIndex_row_polyTime encMinorInput id')
        (encTableIndex_col_polyTime encMinorInput id')
        (B := fun p => p.ctx.budget + 2) (by polytime) (fun p => hb p.ctx)
    exact hOK.ite' ((optionSome _).comp'
      (hk.prod (computableInPolyTime_minorTable (by polytime) hw ha))) (const none)
  intro W H _ _ _ _ G _ _ hg B e inst Z table dec A rows
  have hs := spec G hg
  dsimp only at hs
  simp only [a, keep, w, ok, t, decide_eq_true_eq, hs, List.length_map, List.length_ofFn, grid, Z]
  split
  · rename_i h
    refine Eq.trans ?_ (ite_eq_left h).symm
    have len : G.h.length = Fintype.card H := by
      simpa only [List.length_ofFn] using
        congrArg List.length (ofFn_onList G.h hg.hnodup hg.htotal).symm
    rw [len]
    have eq := labelAt_eq G hg Z A.interior
    simp only [List.length_map, List.length_ofFn]
    congr 2
    exact minorTable_eq A (torso (portGraph G.outside G.cross G.base) (portEmbedding Z)) _ eq.1 eq.2
  · rename_i h
    exact (ite_eq_right h).symm

end Cslib.Complexity.OCT.Weights
