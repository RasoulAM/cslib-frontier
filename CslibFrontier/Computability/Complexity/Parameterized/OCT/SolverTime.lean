/-
Copyright (c) 2027 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.MinorPreparation
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Solver
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ShadowOrder
import CslibFrontier.Computability.Complexity.Parameterized.OCT.LiftTime
import CslibFrontier.Computability.Complexity.Parameterized.OCT.RegionTime
import CslibFrontier.Tactic.PolyTime

/-!
# Computing the OCT solver's numbered regions

The restart test pays for both the isolation family and the two combinatorial
enumerations. Read the paired minors in torso order and translate the selected
regions back to the original numbering. This uses the input lists for both
orders, even when the vertex types vary across inputs.

## Main results

* `Cslib.Complexity.OCT.Solver.computableInPolyTime_regions` computes the exact
  ordered tags of the solver on inputs passing the restart test.
-/

public section

namespace Cslib.Complexity.OCT.Solver

open Network Preprocess RankLoss Weights Layers Cslib.ForMathlib.Digraph
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- List a region by increasing positions in the supplied enumeration. -/
def positions {H : Type*} [Fintype H] [DecidableEq H] (l : List H) (nd : l.Nodup)
    (all : l.toFinset = Finset.univ) (J : Finset H) : List ℕ :=
  let e := onList l nd all
  letI := LinearOrder.lift' e.symm e.symm.injective
  tag (fun v => (e.symm v).val) J

/-- Testing the first index in a region tag recovers exactly the original set. -/
theorem mem_positions {H : Type*} [Fintype H] [DecidableEq H] (l : List H) (nd : l.Nodup)
    (all : l.toFinset = Finset.univ) (J : Finset H) (v : H) :
    l.idxOf v ∈ positions l nd all J ↔ v ∈ J := by
  let e := onList l nd all
  have hl : List.ofFn e = l := ofFn_onList l nd all
  have hi : l.idxOf v = (e.symm v).val := by
    have hlen : (e.symm v).val < l.length := by
      simpa only [← hl, List.length_ofFn] using (e.symm v).isLt
    have h : l[(e.symm v).val] = v := by
      simp [← hl]
    simpa only [h] using nd.idxOf_getElem _ hlen
  simp [hi, positions, tag, e, Fin.val_inj]

variable {α : Type} {enc : α ↪ List Bool} {W H : α → Type} [∀ x, Fintype (W x)]
  [∀ x, Fintype (H x)] [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]

/-- Given the numbered port graph and unary dimensions, the solver's ordered
region list is polynomial-time under its actual restart test. No additional
bound on a layer, a degree or the number of retained vertices is required. -/
theorem computableInPolyTime_regions (G : ∀ x, Instance (W x) (H x))
    [∀ x, DecidableRel (G x).outside] [∀ x, DecidableRel (G x).cross]
    (hg : ∀ x, Enumerates (G x)) {t : α → RestartInput}
    (ht : ComputableInPolyTime t enc encRestartInput)
    (hq : ComputableInPolyTime (fun x => MinorInput.mk (t x).fuel (Fintype.card (W x))
      (G x).h.length (portInput (G x))) enc encMinorInput)
    (hsize : ∀ x, Fintype.card (W x) ≤ (t x).k + 1)
    (hready : ∀ x, Resources.base (t x).k (t x).inputLength
      (Isolation.budget gridFactor (t x).k) (t x).index ≤ (t x).fuel) :
    let Z := fun x => wrap (bypassCover shortlist) (G x) (hg x)
    ComputableInPolyTime (fun x => (regions (G x) (hg x) (Z x) ((t x).k + 1)
      (Rates.block ((t x).k + 1) (t x).index)).map
        (positions (G x).h (hg x).hnodup (hg x).htotal)) enc encFamily := by
  intro Z
  let e (x : α) := onList (G x).h (hg x).hnodup (hg x).htotal
  let order : ∀ x, LinearOrder (H x) := fun x => LinearOrder.lift' (e x).symm (e x).symm.injective
  let u (x) := Fintype.orderIsoFinOfCardEq ↥(Z x) rfl
  let A (x) : Input (W x) ↥(Z x) :=
    ⟨(u x).toEquiv, onList (G x).w (hg x).wnodup (hg x).wtotal⟩
  let rows (x) :=
    letI := torsoDec (G x) (hg x) (Z x) (torsoTable (G x) (hg x) (Z x)) rfl
    (A x).rows (torso (portGraph (G x).outside (G x).cross (G x).base) (portEmbedding (Z x)))
  let a (x) := (rows x).copies
  let b (x) := (rows x).originals
  let p (x) := portEnum (A x).base
  let v (x) (y : H x) := ((e x).symm y).val
  let data (x) :=
    ((List.ofFn (A x).interior).map (fun y => v x y.val),
      List.ofFn fun i => List.ofFn fun j => (a x (u x i) (p x j), b x (u x i) (p x j)))
  have hdata : ComputableInPolyTime data enc (encProd (encList encUnary) encMinorTable) := by
    obtain ⟨g, hm, spec⟩ := computableInPolyTime_prepareMinors.{0,0}
    apply ((hm.comp' hq).optionGetDWithInput (const ([], []))).of_enc_eq
    intro x
    rw [spec (G x) (hg x) (t x).fuel, ite_eq_left
      (bound_le_of_restart (G x) (hg x) (hsize x) (hready x))]
    rfl
  have hgrid : ComputableInPolyTime (fun x => grid (W x) ↥(Z x)) enc encUnary := by
    have hu : ComputableInPolyTime (fun x => Fintype.card ↥(Z x)) enc encUnary := by
      simpa only [data, List.length_map, List.length_ofFn] using length_list' hdata.fst'
    have hw : ComputableInPolyTime (fun x => Fintype.card (W x)) enc encUnary :=
      encMinorInput_boundary_polyTime hq
    polytime [grid]
  have hf := encRestartInput_fuel_polyTime ht
  have build := Regions.computableInPolyTime_build (U := fun x => ↥(Z x))
    (S := fun x => W x × Bool) u p a b hdata.snd' hgrid
    (unary_succ.comp' (encRestartInput_k_polyTime ht))
    (computableInPolyTime_block.comp' ht) (hf.polyBounded.mono fun x => by
      let j := Rates.block ((t x).k + 1) (t x).index
      have h := hsize x
      refine le_trans (b := Dimension.d ((t x).k + 1) j) ?_ (le_trans ?_ (hready x))
      · exact (Nat.choose_le_choose j (by omega)).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      · exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    (hf.polyBounded.mono fun x => by
      have h := hready x
      dsimp only [Resources.base] at h
      omega)
  convert computableInPolyTime_lift v Z _ hdata.fst' build using 1
  funext x
  rw [regions_eq]
  unfold Reduction.lift
  congr!

end Cslib.Complexity.OCT.Solver
