/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.WaveletTree
meta import CslibFrontier.DataStructure.WaveletTree
meta import CslibFrontier.DataStructure.PrefixSums.Spec
meta import Cslib.Algorithms.Lean.Query.FreeM

/-!
# Static Balanced Wavelet Tree Tests and Non-Vacuity Witnesses

Concrete `#guard` evaluations and kernel-checked proofs exercising:

1. Singleton alphabet (`σ = 1`) on nonempty and empty sequences, including end and clamped prefix
   lengths and zero bit-rank queries.
2. Non-power-of-two alphabets (`σ = 3` and `σ = 5`), duplicate keys, absent symbols, exact height
   and separate routing-bit vs prefix-table space accounting, and tight `2 * Nat.clog 2 σ` query
   counts.
3. Duplicate-heavy middle order statistic of `[3, 1, 1]` equal to `1`, plus sub-slices.
4. Empty sequences, empty slices `[l, l)`, inverted slices `[3, 1)`, and clamped right endpoints.
5. `BitRank` agreement with `Cslib.DataStructure.PrefixSums.spec ℕ`, concrete slice filtering, and
   positive/negative `BitRank.Valid` and `WaveletTree.Represents` witnesses.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.DataStructure.WaveletTree

open Cslib.DataStructure
open Cslib.DataStructure.WaveletTree

/-! ## 1. Singleton alphabet (`σ = 1`) -/

private def seq1 : List (Fin 1) := [0, 0, 0]
private def tree1 : WaveletTree 1 := WaveletTree.build (by decide) seq1
private def emptyTree1 : WaveletTree 1 := WaveletTree.build (by decide) ([] : List (Fin 1))

#guard tree1.height == 0
#guard tree1.internalNodes == 0
#guard tree1.routingBits == 0
#guard tree1.tableEntries == 0
#guard tree1.rank 0 0 == 0
#guard tree1.rank 0 2 == 2
#guard tree1.rank 0 3 == 3
#guard tree1.rank 0 5 == 3
#guard tree1.rangeFreq 0 1 3 == 2
#guard tree1.rangeFreq 0 0 5 == 3
#guard tree1.quantile 0 3 0 == some 0
#guard tree1.quantile 0 3 2 == some 0
#guard tree1.quantile 0 3 3 == none
#guard tree1.quantile 0 5 2 == some 0
#guard tree1.quantile 0 5 3 == none
#guard (tree1.rankQ 0 2).countQueries BitRankQuery.tableOracle == 0
#guard (tree1.quantileQ 0 3 1).countQueries BitRankQuery.tableOracle == 0

#guard emptyTree1.height == 0
#guard emptyTree1.routingBits == 0
#guard emptyTree1.tableEntries == 0
#guard emptyTree1.rank 0 0 == 0
#guard emptyTree1.rank 0 4 == 0
#guard emptyTree1.quantile 0 0 0 == none
#guard emptyTree1.quantile 0 3 0 == none

/-! ## 2. Non-power-of-two alphabets (`σ = 3` and `σ = 5`) -/

private def seq3 : List (Fin 3) := [2, 0, 2, 1, 0]
private def tree3 : WaveletTree 3 := WaveletTree.build (by decide) seq3

#guard tree3.height == 2
#guard tree3.internalNodes == 2
#guard tree3.routingBits == 8
#guard tree3.tableEntries == 10
#guard tree3.rank 0 0 == 0
#guard tree3.rank 0 2 == 1
#guard tree3.rank 0 5 == 2
#guard tree3.rank 0 7 == 2
#guard tree3.rank 2 3 == 2
#guard tree3.rangeFreq 2 0 4 == 2
#guard tree3.rangeFreq 1 1 5 == 1
#guard (List.range 5).map (fun k => tree3.quantile 0 5 k) ==
  [some 0, some 0, some 1, some 2, some 2]
#guard tree3.quantile 0 5 5 == none
#guard (List.range 3).map (fun k => tree3.quantile 1 4 k) ==
  [some 0, some 1, some 2]
#guard (tree3.rankQ 2 4).countQueries BitRankQuery.tableOracle == 2
#guard (tree3.quantileQ 0 5 2).countQueries BitRankQuery.tableOracle == 4

private def seq5 : List (Fin 5) := [4, 1, 4, 0, 1, 2]
private def tree5 : WaveletTree 5 := WaveletTree.build (by decide) seq5

#guard tree5.height == 3
#guard tree5.internalNodes == 4
#guard tree5.tableEntries == tree5.routingBits + 4
#guard tree5.routingBits <= seq5.length * Nat.clog 2 5
#guard tree5.rank 3 0 == 0
#guard tree5.rank 3 4 == 0
#guard tree5.rank 3 6 == 0
#guard tree5.rank 3 9 == 0
#guard tree5.rangeFreq 3 0 6 == 0
#guard tree5.rangeFreq 4 0 3 == 2
#guard tree5.rangeFreq 1 1 5 == 2
#guard (List.range 6).map (fun k => tree5.quantile 0 6 k) ==
  [some 0, some 1, some 1, some 2, some 4, some 4]
#guard tree5.quantile 0 6 6 == none
#guard (tree5.quantileQ 0 6 4).countQueries BitRankQuery.tableOracle == 6
#guard (tree5.rankQ 4 6).countQueries BitRankQuery.tableOracle == 3

/-! ## 3. Middle order statistic of `[3, 1, 1]` -/

private def seq311 : List (Fin 4) := [3, 1, 1]
private def tree311 : WaveletTree 4 := WaveletTree.build (by decide) seq311

#guard tree311.quantile 0 3 1 == some 1
#guard tree311.quantile 0 3 0 == some 1
#guard tree311.quantile 0 3 2 == some 3
#guard tree311.quantile 0 3 3 == none
#guard tree311.quantile 0 2 0 == some 1
#guard tree311.quantile 0 2 1 == some 3
#guard tree311.quantile 1 3 0 == some 1
#guard tree311.quantile 1 3 1 == some 1
#guard tree311.quantile 1 3 2 == none

-- Kernel-checked middle order statistic of `[3, 1, 1]` by direct reduction on the balanced
-- wavelet tree for `[3, 1, 1]`.
example :
    let manualTree311 : WaveletTree 4 :=
      ⟨3, .node 2 (BitRank.ofList [true, false, false])
        (.node 1 (BitRank.ofList [true, true]) (.leaf 0) (.leaf 1))
        (.node 3 (BitRank.ofList [true]) (.leaf 2) (.leaf 3))⟩
    manualTree311.quantile 0 3 1 = some 1 ∧
      manualTree311.quantile 0 3 0 = some 1 ∧
      manualTree311.quantile 0 3 2 = some 3 ∧
      manualTree311.quantile 0 3 3 = none ∧
      manualTree311.rank 1 3 = 2 ∧
      manualTree311.rangeFreq 1 1 3 = 2 := by
  decide

/-! ## 4. Empty sequence, empty slices, inverted slices, and clamped endpoints -/

private def emptyTree5 : WaveletTree 5 := WaveletTree.build (by decide) ([] : List (Fin 5))

#guard emptyTree5.height == 3
#guard emptyTree5.internalNodes == 4
#guard emptyTree5.routingBits == 0
#guard emptyTree5.tableEntries == 4
#guard emptyTree5.rank 2 0 == 0
#guard emptyTree5.rank 2 3 == 0
#guard emptyTree5.rangeFreq 2 0 3 == 0
#guard emptyTree5.quantile 0 0 0 == none
#guard emptyTree5.quantile 0 3 0 == none

#guard tree5.rangeFreq 1 0 0 == 0
#guard tree5.rangeFreq 1 2 2 == 0
#guard tree5.rangeFreq 1 6 6 == 0
#guard tree5.quantile 0 0 0 == none
#guard tree5.quantile 2 2 0 == none
#guard tree5.quantile 6 6 0 == none
#guard (tree5.quantileQ 2 2 0).countQueries BitRankQuery.tableOracle == 0

#guard tree5.rangeFreq 1 3 1 == 0
#guard tree5.quantile 3 1 0 == none
#guard (tree5.quantileQ 3 1 0).countQueries BitRankQuery.tableOracle == 0
#guard tree5.quantile 0 10 5 == some 4
#guard tree5.quantile 0 10 6 == none

/-! ## 5. `BitRank` + `PrefixSums.spec` bridge and positive/negative invariant witnesses -/

private def sampleBits : List Bool := [true, false, true, true, false]
private def sampleRank : BitRank := BitRank.ofList sampleBits

#guard (List.range 8).all fun i =>
  sampleRank.rank true i ==
    ((PrefixSums.spec ℕ).stepFn (BitRank.indicator sampleBits true) (.sum i)).2 &&
  sampleRank.rank false i ==
    ((PrefixSums.spec ℕ).stepFn (BitRank.indicator sampleBits false) (.sum i)).2

#guard ((seq3.drop 1).take 3).filter (fun a => a.val < 1) ==
  ((seq3.filter fun a => a.val < 1).drop
    ((BitRank.ofList (seq3.map fun a => decide (1 ≤ a.val))).rank false 1)).take
    ((BitRank.ofList (seq3.map fun a => decide (1 ≤ a.val))).rank false 4 -
      (BitRank.ofList (seq3.map fun a => decide (1 ≤ a.val))).rank false 1)

-- Positive `BitRank.Valid` witness constructed manually.
example : BitRank.Valid ⟨[true, false, true], #[0, 1, 1, 2]⟩ := by
  refine ⟨rfl, fun i hi => ?_⟩
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    change i ≤ 3 at hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

-- Negative `BitRank.Valid` witness: truncated prefix table fails `size_eq`.
example : ¬ BitRank.Valid ⟨[true, false, true], #[0, 1, 1]⟩ := by
  intro hv
  have h : (3 : ℕ) = 4 := hv.size_eq
  omega

-- Negative `BitRank.Valid` witness: corrupted cumulative count fails `entry_eq`.
example : ¬ BitRank.Valid ⟨[true, false, true], #[0, 1, 2, 2]⟩ := by
  intro hv
  have h2 := hv.entry_eq 2 (by decide)
  have hlhs : (⟨[true, false, true], #[0, 1, 2, 2]⟩ : BitRank).prefixOnes[2] = 2 := rfl
  have hrhs : ([true, false, true].take 2).count true = 1 := by decide
  rw [hlhs, hrhs] at h2
  omega

-- Positive `WaveletTree.Represents` witness on a concrete alphabet.
example : tree311.Represents seq311 :=
  WaveletTree.represents_build (by decide) seq311

-- Negative `WaveletTree.Represents` witness: wrong stored `length` fails.
example : ¬ (⟨2, tree311.root⟩ : WaveletTree 4).Represents seq311 := by
  intro hrep
  have hlen : (2 : ℕ) = 3 := hrep.1
  omega

-- Negative `WaveletTree.Represents` witness: mismatched root routing bitmap fails.
example : ¬ (⟨2, .node 1 (BitRank.ofList [false, false]) (.leaf 0) (.leaf 1)⟩ :
    WaveletTree 2).Represents [0, 1] := by
  intro hrep
  have hrank := hrep.rank_eq 1 2
  have hlhs :
      (⟨2, .node 1 (BitRank.ofList [false, false]) (.leaf 0) (.leaf 1)⟩ :
        WaveletTree 2).rank 1 2 = 0 := by decide
  have hrhs : (([0, 1] : List (Fin 2)).take 2).count 1 = 1 := by decide
  omega

end CslibFrontierTests.DataStructure.WaveletTree
