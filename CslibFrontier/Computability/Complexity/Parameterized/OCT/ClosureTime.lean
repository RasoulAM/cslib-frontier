/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Closure
public import CslibFrontier.Computability.Complexity.Problems.STCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Batteries.Data.Vector.Lemmas

/-!
# A polynomial-time implementation of the directed torso table

The mask length determines the order. The input and output tables contain the rows
in order with one bit per entry. Each pass reads from the previous table and writes
a fresh table, matching the recurrence even on directed cycles.

## Main definitions

* `Cslib.Complexity.OCT.Closure.tableBits` takes a row-major Boolean matrix and a pivot mask.

## Main results

* `Cslib.Complexity.OCT.Closure.tableBits_eq` identifies the output with the directed
  torso table, including the diagonal clearing step.
* `Cslib.Complexity.OCT.Closure.computableInPolyTime_tableBits` implements the whole
  pivot loop when the bits and the mask are computed in polynomial time.

## References

The bit layout and pivot order follow SiliconRaven's [OCT/TapeClosure.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeClosure.lean
-/

public section

namespace Cslib.Complexity.OCT.Closure

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def pivotBits (mask prev : List Bool) (k : ℕ) :=
  let n := mask.length
  (List.range n).flatMap fun i => (List.range n).map fun j =>
    prev.getD (i * n + j) false ||
      (mask.getD k false && (prev.getD (i * n + k) false && prev.getD (k * n + j) false))

/-- Compute the row-major table, allowing precisely the marked vertices as pivots.
The mask gives the order. Missing input entries default to false and surplus bits
are ignored. The final diagonal is zero. -/
def tableBits (edges mask : List Bool) : List Bool :=
  let n := mask.length
  let t := (List.range n).reverse.foldl (pivotBits mask) edges
  (List.range n).flatMap fun i => (List.range n).map fun j =>
    decide (i ≠ j) && t.getD (i * n + j) false

variable {n : ℕ} (edges : Fin n → Fin n → Bool) (a : Fin n → Bool)

private theorem fold_pivots (ks : List (Fin n)) :
    (ks.map Fin.val).reverse.foldl (pivotBits (List.ofFn a)) (adjacencyMatrix edges) =
      adjacencyMatrix (fun i j => ((run edges a ks).get i).get j) := by
  induction ks with
  | nil => simp [run]
  | cons k ks ih =>
    rw [List.map_cons, List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    unfold pivotBits
    rw [List.length_ofFn]
    symm
    apply adjacencyMatrix_eq_flatMap
    intro i j
    simp only [run, Vector.get_ofFn, getD_adjacencyMatrix, List.getD_ofFn]

/-- On a square table the output agrees at every position, also at omitted vertices. -/
theorem tableBits_eq :
    tableBits (adjacencyMatrix edges) (List.ofFn a) =
      adjacencyMatrix (fun i j => ((table edges a).get i).get j) := by
  have h := fold_pivots edges a (List.finRange n)
  rw [List.map_coe_finRange_eq_range] at h
  unfold tableBits
  simp only [List.length_ofFn, h]
  symm
  apply adjacencyMatrix_eq_flatMap
  intro i j
  rw [getD_adjacencyMatrix]
  simp [table, Fin.ext_iff]

/-- Run all pivots and the diagonal clearing pass on a deterministic multitape machine. -/
@[fun_prop] theorem computableInPolyTime_tableBits {α : Type} {enc : α ↪ List Bool}
    {edges mask : α → List Bool} (he : ComputableInPolyTime edges enc encBits)
    (hm : ComputableInPolyTime mask enc encBits) :
    ComputableInPolyTime (fun x => tableBits (edges x) (mask x)) enc encBits := by
  have hl : ComputableInPolyTime (fun x => (List.range (mask x).length).reverse)
      enc (encList encUnary) := by polytime
  have ht := foldlWith (step := pivotBits) hm hl he (by
    unfold pivotBits
    apply (bits_encList_polyTime encBool).2.comp'
    polytime)
    (B := fun x => (edges x).length + (mask x).length * (mask x).length)
    (by growth_poly) (by
      intro x i _
      generalize ((List.range (mask x).length).reverse.take i) = ks
      induction ks using List.reverseRecOn with
      | nil => exact Nat.le_add_right _ _
      | append_singleton ks k _ =>
        simp [pivotBits, List.length_flatMap])
  apply (bits_encList_polyTime encBool).2.comp'
  unfold tableBits
  polytime

end Cslib.Complexity.OCT.Closure
