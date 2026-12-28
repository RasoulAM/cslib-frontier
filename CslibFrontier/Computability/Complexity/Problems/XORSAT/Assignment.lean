/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.XORSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Binary assignment witnesses for XOR-SAT

The output bits follow the compressed list of occurring labels. This lets a verifier evaluate
and count satisfied equations even when the original variable labels are large.

## Main definitions

* `Cslib.Complexity.XORSAT.assignment`: read an output bit in first-occurrence label order.

## Main results

* `Cslib.Complexity.XORSAT.assignment_map_labels`: this readout recovers the original assignment
  on the occurring labels.
* `Cslib.Complexity.XORSAT.computableInPolyTime_countSat_assignment`: the score is polynomial-time.
-/

public section

namespace Cslib.Complexity.XORSAT

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Read the bit at a variable's index in the compressed label list, defaulting to false when
the bit is missing. Only occurring labels affect equation satisfaction. -/
@[expose] def assignment (F : System) (w : List Bool) (v : ℕ) : Bool :=
  w.getD ((labels F).idxOf v) false

/-- Encoding an assignment on the compressed labels preserves each occurring variable's bit. -/
theorem assignment_map_labels (F : System) (a : ℕ → Bool) {v : ℕ} (hv : v ∈ labels F) :
    assignment F ((labels F).map a) v = a v := by
  have hi := List.idxOf_lt_length_iff.2 hv
  rw [assignment, List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),
    List.getElem_map, List.getElem_idxOf]

/-- Counting the equations satisfied by a binary assignment witness takes polynomial time. -/
theorem computableInPolyTime_countSat_assignment :
    ComputableInPolyTime (fun x : System × List Bool => x.1.countSat (assignment x.1 x.2))
      (encProd encoding encBits) encNat := by
  let enc := encProd encoding encBits
  have hread : ComputableInPolyTime
      (fun x : (System × List Bool) × ℕ => assignment x.1.1 x.1.2 x.2)
      (encProd enc encNat) encBool := by polytime [enc, assignment, labels, encoding]
  have hholds : ComputableInPolyTime
      (fun x : (System × List Bool) × AffineEquation ℕ =>
        decide (x.2.Holds (assignment x.1.1 x.1.2)))
      (encProd enc (encAffineEquation encNat)) encBool := by
    have := computableInPolyTime_sum
    polytime [AffineEquation.Holds]
  exact ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.countPWithInput (ComputableInPolyTime.fst encoding encBits) hholds)

end Cslib.Complexity.XORSAT
