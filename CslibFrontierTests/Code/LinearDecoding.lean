/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

-- module: exempt (kernel evaluation of internal decoder and elimination definitions)
-- upstream: local-only (executable decoding tests)

import CslibFrontier.Algorithms.WordRAM.LinearCode
import CslibFrontier.Foundations.Data.Code.BoundedDecoding
import CslibFrontier.Foundations.Data.Code.BinaryOrthogonality
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Small linear codes and decoder boundary cases

Examples from Chapter 2 of [GuruswamiRudraSudan2025].
-/

open Cslib Cslib.Code Cslib.LinearAlgebra Matrix

-- Exercise 2.6. The first two columns already supply a right inverse.
example : (!![1, 0, 1; 0, 1, 1] : Matrix (Fin 2) (Fin 3) (ZMod 3)).rank = 2 := by
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mp
  intro x
  refine ⟨![x 0, x 1, 0], ?_⟩
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]

-- A zero pivot column, a pivot below a zero row, and an inconsistent system.
example : solveField (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ![2, 0] =
    some ![0, 2] := by
  decide +kernel
example : solveField (!![0; 2] : Matrix (Fin 2) (Fin 1) (ZMod 3)) ![0, 1] = some ![2] := by
  decide +kernel
example : (solveField (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 3)) ![0, 1]).isNone := by
  decide +kernel

-- The first pivot swaps the columns. Solve in the new order and undo the swap.
example : ((triangulate (!![0, 1; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3))).map fun t =>
    backSubstitute t.upper (t.rhs ![2, 1]) ∘ t.columns.symm) = some ![1, 2] := by
  decide +kernel

-- A column swap leaves a zero already below the pivot. Dependent rows must fail.
example : (triangulate (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 3))).isSome := by
  decide +kernel
example : (triangulate (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3))).isNone := by
  decide +kernel

-- Erasing one copy is recoverable. Contradictory surviving copies are rejected.
example : decodeErasures (!![1, 1] : Matrix (Fin 1) (Fin 2) (ZMod 3)) ![none, some 2] =
  some ![2, 2] := by
  decide +kernel
example : (decodeErasures (!![1, 1] : Matrix (Fin 1) (Fin 2) (ZMod 3))
    ![some 1, some 2]).isNone := by
  decide +kernel

-- Zero syndrome, a single error, and syndrome 3 outside the shortened block.
example : decodeHamming ![true, true, true] = some ![true, true, true] := by
  decide +kernel
example : decodeHamming ![true, false, true] = some ![true, true, true] := by
  decide +kernel
example : decodeByFlip ![true, false, true] = some ![true, true, true] := by
  decide +kernel
example : (decodeHamming ![true, true]).isNone := by
  decide +kernel
example : decodeBySearch (!![1, -1, 0; 1, 0, -1] : Matrix (Fin 2) (Fin 3) (ZMod 3))
  [0, 1, 2] 1 ![2, 2, 1] = some ![2, 2, 2] := by
  decide +kernel

-- Exercise 2.30. The length-two repetition code has a nonzero word in its dual.
example : ∃ w ∈ LinearMap.range (repetitionEncode Unit 2), w ≠ 0 ∧
    w ∈ BitString.orthogonal (LinearMap.range (repetitionEncode Unit 2)) := by
  rw [orthogonal_range_repetitionEncode_two]
  refine ⟨_, LinearMap.mem_range_self _ 1, ?_, LinearMap.mem_range_self _ 1⟩
  intro h
  simpa [repetitionEncode_apply] using congrFun h ((), 0)

-- Exercise 2.32(2) fails for two message bits.
example : (BitString.hadamardCode ![true, false] ⬝ᵥ BitString.hadamardCode ![false, true]) =
    true := by
  decide +kernel

-- Check the actual final block used by the RAM erasure solver. Only the
-- second copy is visible, and both output rows must recover its value.
open Cslib.LinearAlgebra.AffineElimination Cslib.WordRAM.FieldElimination in
example :
    let G : Matrix (Fin 1) (Fin 2) (ZMod 3) := !![1, 1]
    let v : Fin 2 → Option (ZMod 3) := ![none, some 2]
    let A := system (constraints G v) (fun i => (v i).getD 0) (probes G)
    stage A 2 2 0 = 2 ∧ stage A 2 3 0 = 2 := by
  decide +kernel

-- Repeating a pivot equation does not increase the rank register.
open Cslib.LinearAlgebra.AffineElimination Cslib.WordRAM.FieldElimination in
example :
    let A := system (s := 0) (!![1, 1; 2, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ![1, 2] 0
    (pivots A 2).card = 1 := by
  decide +kernel
