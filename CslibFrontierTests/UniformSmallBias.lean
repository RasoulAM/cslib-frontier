/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PolyTime.BitString.KWiseSmallBias
import CslibFrontier.Computability.PolyTime.BitString.SmallBias
import CslibFrontier.Foundations.Data.BitString.List.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Checked clients of the uniform small-bias constructor, including empty width and the
constant-error schedule required by the gap-quadratic-system application. -/

set_option linter.privateModule false

open Cslib.BitString Turing.MultiTapeTM
open Cslib.Probability

-- Degree one works at empty width: four seeds, and no parity constraints.
example : poweringMasks 0 6 = [[], [], [], []] := by decide

-- Exercise the actual modulus search, table multiplication and parity evaluation together.
-- For each of the seven nonzero characters in dimension three, the imbalance is at most
-- half of the sixteen seeds (the sharper AGHP bound at this parameter).
example :
    let rows := poweringMasks 3 1
    rows.length = 16 ∧
      (∀ row ∈ rows, row.length = 3) ∧
      (enumList 3).all (fun z => z == [false, false, false] ||
        decide (2 * (rows.countP fun row => listDot row z) ≥ 8 ∧
          2 * (rows.countP fun row => listDot row z) ≤ 24)) = true := by decide

-- Fixing the error parameter still gives one uniform machine for all widths.
example : ComputableInPolyTime (fun n => poweringMasks n 6) encUnary (encList encBits) :=
  ComputableInPolyTime.comp (f := fun p : ℕ × ℕ => poweringMasks p.1 p.2)
    (g := fun n => (n, 6)) poweringMasks_polyTime
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 6))

-- A later reduction can use both the number of equations and its soundness parameter.
example (n : ℕ) :
    IsSmallBias (1 / 6 : ℝ)
      ((PMF.uniformOfFintype (Fin (poweringMasks n 6).length)).map
        fun i : Fin (poweringMasks n 6).length =>
        ofList n ((poweringMasks n 6).getD i [])) ∧
      (poweringMasks n 6).length ≤ 4 * (6 * n + 1) ^ 2 := by
  refine ⟨isSmallBias_poweringMasks n (by decide), ?_⟩
  simpa only [Nat.mul_comm n 6] using (poweringMasks_size n 6).2.1

-- Real-parameter Theorem 6.30 bound: `≤ 16 (n / ε)^2` rows and `ε`-bias for `n ≥ 1`, `0 < ε ≤ 2`.
example {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    ((poweringMasks n ⌈1 / ε⌉₊).length : ℝ) ≤ 16 * (n / ε) ^ 2 ∧
      IsSmallBias (ι := Fin n) ε
        ((PMF.uniformOfFintype (Fin (poweringMasks n ⌈1 / ε⌉₊).length)).map
          fun i : Fin (poweringMasks n ⌈1 / ε⌉₊).length =>
          ofList n ((poweringMasks n ⌈1 / ε⌉₊).getD i [])) :=
  ⟨poweringMasks_ceil_length_le hn hε0 hε2, isSmallBias_poweringMasks_ceil n hε0⟩

-- Exercise 6.22: single-bit square-and-multiply evaluation agrees with `poweringWord` across seeds
-- and indices (including `i = 0` and `i = 10 ≥ 2^3`) for a supplied degree-3 irreducible modulus.
example :
    let tab := Cslib.BinaryField.powerMulTable [true, true, false, true]
    (enumList 3).all (fun x =>
      (enumList 3).all (fun y =>
        [0, 1, 2, 5, 10].all (fun i =>
          poweringBit tab x y i == (poweringWord tab 11 x y).getD i false))) = true := by decide

-- Fixing a degree-3 irreducible modulus gives a polytime single-bit evaluator in `(x, y, i)`.
example :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × ℕ =>
        poweringBit (Cslib.BinaryField.powerMulTable [true, true, false, true]) p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encNat)) encBool :=
  poweringBit_powerMulTable_polyTime.comp
    ((ComputableInPolyTime.const [true, true, false, true]).prod ComputableInPolyTime.id')

-- Corollary 6.33: concrete pairwise-independent BCH subspace on 3 bits (size 8 ≤ 2^2 * 3,
-- duplicate-free, balanced on every nonempty subset of size ≤ 2).
example :
    let rows := bchSubspace 3 2
    rows.Nodup ∧ rows.length ≤ 12 ∧ (∀ row ∈ rows, row.length = 3) ∧
      (enumList 3).all (fun z =>
        let wt := z.countP id
        wt == 0 || wt > 2 || decide (2 * (rows.countP fun row => listDot row z) = rows.length)) =
        true := by decide

-- Theorem 6.35: explicit (1 / 2, 2)-wise independent power-of-two multiset on 3 bits at r = 2
-- (length 64, width 3, every nonempty parity of weight ≤ 2 has bias magnitude at most 1 / 2).
example :
    let rows := kWiseSmallBiasMasks 3 2 2
    rows.length = 64 ∧ (∀ row ∈ rows, row.length = 3) ∧
      (enumList 3).all (fun z =>
        let wt := z.countP id
        wt == 0 || wt > 2 ||
          decide (4 * (rows.countP fun row => listDot row z) ≥ rows.length ∧
            4 * (rows.countP fun row => listDot row z) ≤ 3 * rows.length)) = true := by decide
