/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Matching
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.PolyTime

/-!
# Computing one integer matching label

Read the support bit and the weights for the requested row and column.
Multiplying the differences at the other interpolation nodes implements the
unnormalized Lagrange factors. Both the evaluation point and the label are
handled in signed binary, with the grid parameters and weights in unary.

## Main results

* `Cslib.Complexity.OCT.Matching.entry_eq_label` identifies the computed integer.
* `Cslib.Complexity.OCT.Matching.computableInPolyTime_entry` compiles the two nested loops.
-/

public section

namespace Cslib.Complexity.OCT.Matching

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Sum over nodes using one as the factor at the current node. The weight function
is only consulted at indices below `n`. -/
def entry (active : Bool) (w : ℕ → ℕ) (L n W : ℕ) : ℤ :=
  ((List.range n).map fun j =>
    (∏ i ∈ Finset.range n, if i = j then 1 else point L n W - i) *
      (if active then 2 ^ w j else 0)).sum

/-- Any total weight accessor agreeing on the grid gives the same matrix entry. -/
theorem entry_eq_label {R C : Type*} {n : ℕ} (E : R → C → Prop) [DecidableRel E]
    (weights : Fin n → R → C → ℕ) (L W : ℕ) (a : R) (b : C) {active : Bool} {w : ℕ → ℕ}
    (ha : active = decide (E a b)) (hw : ∀ j : Fin n, w j = weights j a b) :
    entry active w L n W = label E weights L W a b := by
  rw [entry, List.sum_map_range_eq_sum_range, ← Fin.sum_univ_eq_sum_range, label, interpolate]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [Fin.val_inj, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.filter_ne',
    lagrange, weighted, ha, hw, decide_eq_true_eq, Int.cast_id]

/-- A polynomial-time unary weight procedure and support test suffice to compute the
matching label in signed binary. The procedure gets the input and a unary node index. -/
theorem computableInPolyTime_entry {α : Type} {enc : α ↪ List Bool} {active : α → Bool}
    {w : α → ℕ → ℕ} {L n W : α → ℕ}
    (ha : ComputableInPolyTime active enc encBool)
    (hw : ComputableInPolyTime (fun p : α × ℕ => w p.1 p.2) (encProd enc encUnary) encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun x => entry (active x) (w x) (L x) (n x) (W x)) enc encIntBin := by
  have hp : ComputableInPolyTime (fun x => point (L x) (n x) (W x)) enc encIntBin := by
    polytime [point, exponent]
  unfold entry
  apply intBin_sum.comp'
  apply mapWithInput (unary_range' hn)
  apply intBin_mul'
  · exact intBin_prod_range
      (f := fun p => if p.2 = p.1.2 then 1 else point (L p.1.1) (n p.1.1) (W p.1.1) - p.2)
      (by polytime) (hn.comp' (fst _ _))
  · exact (ha.comp' (fst _ _)).ite' (intBin_pow' (const 2) hw) (const 0)

end Cslib.Complexity.OCT.Matching
