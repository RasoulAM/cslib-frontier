/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (executable tests)

import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Algorithms.Lean.Knapsack.TropicalDP
meta import CslibFrontier.Algorithms.Lean.Knapsack.TropicalDP

/-! # Tropical coefficient extraction and unbounded knapsack -/

open Cslib.Algorithms.Tropical Cslib.Algorithms.Lean.Knapsack MinTropical

-- [MaclaganSturmfels2014], Example 1.2.4, pp. 13–14.
set_option linter.hashCommand false in
#guard
  let A := Matrix.of fun (i : Fin 2) (j : Fin 5) => if i = 0 then 4 - j.val else j.val
  let w := ![(2 : ℤ), 5, 11, 7, 3]
  let b := ![5, 7]
  let u := ![1, 0, 0, 1, 1]
  let t := coefficientTable A w b 3
  untrop (t.read b) = (12 : ℤ) ∧ t.candidates = 720 ∧
    A.mulVec u = b ∧ ∑ j, u j • w j = 12

-- No item fits. Truncated subtraction alone would incorrectly accept this target.
set_option linter.hashCommand false in
#guard
  let A : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of fun _ _ => 2
  untrop ((coefficientTable A ![(2 : ℤ)] ![1] 1).read ![1]) = ⊤

-- Repeated columns with distinct costs and a negative optimum.
set_option linter.hashCommand false in
#guard
  let A : Matrix (Fin 1) (Fin 2) ℕ := Matrix.of fun _ _ => 1
  untrop ((coefficientTable A ![(5 : ℤ), -2] ![2] 2).read ![2]) = (-4 : ℤ)

-- With column sum zero, both counts meet the target but their optima differ.
set_option linter.hashCommand false in
#guard
  let A : Matrix (Fin 1) (Fin 1) ℕ := 0
  let t := coefficientTable A ![(1 : ℤ)] 0
  untrop ((t 1).read 0) = (1 : ℤ) ∧ untrop ((t 0).read 0) = (0 : ℤ)

-- Two copies of the first item, one unit of capacity left unused.
set_option linter.hashCommand false in
#guard unboundedProfit ![2, 4] ![(3 : ℤ), 5] 5 = 6
set_option linter.hashCommand false in
#guard unboundedProfit ![1] ![(-1 : ℤ)] 3 = 0
set_option linter.hashCommand false in
#guard unboundedProfit (fun _ : Fin 0 => 1) (fun _ => (0 : ℤ)) 0 = 0
