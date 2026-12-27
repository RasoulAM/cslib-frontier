/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.IdealCache
public import CslibFrontier.Computability.ExternalMemory.Scan
public import CslibFrontier.Computability.ExternalMemory.BTree

/-!
# Tests for external-memory and ideal-cache demand-paging models

Kernel-checked boundary witnesses and concrete evaluations for:
1. `blockOf`, `contiguousBlocks`, and exact aligned vs unaligned linear scan block counts
   (exercising the tight `⌈n / B⌉ + 1` unaligned straddling boundary and `n = 0`).
2. Cyclic `(k + 1)`-block thrashing separating `lruIOCost P ∅` (`k = 2`), `idealIOCost P ∅`, and
   doubled-memory `lruIOCost P.doubleMem ∅` (`2k = 4`), plus a non-divisible `(M, B) = (5, 3)`
   witness (`cacheBlocks = 1`, `doubleMem.cacheBlocks = 3`) for the `2×` LRU-vs-ideal-cache
   replacement competitiveness lemma.
3. Simultaneous Word-RAM instruction-count (`41` steps), exact sum (`21`), and single-block-cache
   (`M = B = 4`) external-memory I/O (`3 = ⌈6 / 4⌉ + 1`) certification of `Scan.scanProgram`.
4. Concrete `eval`, `queryTrace`, `rangeVisits`, `IsWF`, `DenotesRanked`, and exact `lruIOCost`
   evaluations for B-tree `lookupR`, `minR`, `maxR`, `rankR`, and `rangeR` on a well-formed
   minimum-degree `t = 3` B-tree under single-block, 4-word, and realistic 18-word (`6 * t`)
   aligned and warm-cache word layouts, plus a height-2 `t = 6`, `N = 35` full-range boundary
   counterexample where 1-block parent-rereading incurs `12 > 11` misses (strictly exceeding
   `Cslib.ExternalMemory.rangeR_lruIOCost_le_log`'s RHS bound `11`) versus `7 <= 11` at
   `cacheBlocks = 2`.
5. Tall-cache threshold counterexample (`B = 4` column scan of a `4 x 4` row-major tile):
   `M = B^2 = 16` (`cacheBlocks = 4`) achieves `lruIOCost = idealIOCost = 4`, whereas one block
   below tall-cache at `M = 12 < B^2` (`cacheBlocks = 3`) thrashes to `lruIOCost = 16` and
   `idealIOCost = 8`.
6. Boundary witnesses for `idealIOCost : ℕ∞`: an oversized initial cache (`cacheBlocks = 1`,
   `s₀ = {0, 1}`) evaluates to `⊤` on both nonempty request lists and `[]`, contrasted with a
   valid initial cache `s₀ = {0}` yielding finite costs `0` (on `[]` and hits) and `1` (on a miss).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ExternalMemory

open PFunctor.FreeM Cslib.DataStructure Cslib.DataStructure.Online Cslib.DataStructure.Paging
open Cslib.DataStructure.BTree Cslib.DataStructure.BTree.NodeAccess
open Cslib.WordRAM Cslib.ExternalMemory Cslib.ExternalMemory.Scan
open scoped Cslib.ExternalMemory

/-! ### Block mapping and aligned vs unaligned scan boundaries -/

/-- Single-block cache (`M = B = 4`, `cacheBlocks = 1`). -/
def paramsOneBlock : Params := ⟨4, 4, by decide, by decide⟩

/-- Two-block cache (`M = 8, B = 4`, `cacheBlocks = 2`). -/
def paramsTwoBlocks : Params := ⟨8, 4, by decide, by decide⟩

-- Same resident set. The first miss evicts 2 in the first run and 1 in the second.
example :
    lruIOCost paramsTwoBlocks ⟨[1, 2], by decide, by decide⟩ [3, 1] = 1 ∧
    lruIOCost paramsTwoBlocks ⟨[2, 1], by decide, by decide⟩ [3, 1] = 2 := by
  decide +kernel

/-- Non-divisible hierarchy (`M = 5, B = 3`, `cacheBlocks = 1`, `doubleMem.cacheBlocks = 3`). -/
def paramsNonDiv : Params := ⟨5, 3, by decide, by decide⟩

example : blockOf 4 3 = 0 ∧ blockOf 4 4 = 1 ∧ blockOf 4 8 = 2 := by decide

/-- Automation check exercising `@[simp] lruIOCost_nil`, `@[simp] LRUState.recency_empty`, and
`scoped grind` rules on `Params.cacheBlocks`, `Params.doubleMem`, `Params.cacheBlocks_pos`, and
`blockOf`. -/
example (P : Params) (s₀ : LRUState P) :
    lruIOCost P s₀ [] = 0 ∧
      (∅ : LRUState P).recency = [] ∧
      P.cacheBlocks = P.memSize / P.blockSize ∧
      0 < P.cacheBlocks ∧
      P.doubleMem.blockSize = P.blockSize ∧
      blockOf 4 11 = 11 / 4 ∧
      lruIOCost paramsOneBlock ∅ [0, 0, 1] = 2 := by
  refine ⟨by simp, by simp, by grind, by grind, by grind, by grind, by decide⟩

example : contiguousBlocks 4 3 6 = [0, 1, 1, 1, 1, 2] := by decide

example : contiguousBlocks 4 8 6 = [2, 2, 2, 2, 3, 3] := by decide

/-- Sharp unaligned straddling boundary: `6` words starting at `base = 3` with `B = 4` touch
`3 = ⌈6 / 4⌉ + 1` blocks, whereas aligned `base = 8` touches `2 = ⌈6 / 4⌉` blocks, and `len = 0`
touches `0` blocks. -/
example :
    lruIOCost paramsOneBlock ∅ (contiguousBlocks 4 3 6) = 3 ∧
      idealIOCost paramsOneBlock ∅ (contiguousBlocks 4 3 6) = 3 ∧
      lruIOCost paramsOneBlock ∅ (contiguousBlocks 4 8 6) = 2 ∧
      idealIOCost paramsOneBlock ∅ (contiguousBlocks 4 8 6) = 2 ∧
      lruIOCost paramsOneBlock ∅ (contiguousBlocks 4 3 0) = 0 := by
  have h1 := pairwise_le_contiguousBlocks 4 3 6
  have h2 := pairwise_le_contiguousBlocks 4 8 6
  have h0 := pairwise_le_contiguousBlocks 4 3 0
  rw [lruIOCost_empty_of_pairwise_le paramsOneBlock h1,
    idealIOCost_empty_of_pairwise_le paramsOneBlock h1,
    lruIOCost_empty_of_pairwise_le paramsOneBlock h2,
    idealIOCost_empty_of_pairwise_le paramsOneBlock h2,
    lruIOCost_empty_of_pairwise_le paramsOneBlock h0]
  refine ⟨by decide, ?_, by decide, ?_, by decide⟩
  · exact congrArg Nat.cast (by decide)
  · exact congrArg Nat.cast (by decide)

/-! ### Cyclic thrashing and doubled-memory LRU competitiveness -/

private def cycleReqs : List ℕ := [0, 1, 2, 0, 1, 2]

/-- Offline schedule for `paramsTwoBlocks` (`k = 2`) serving `[0, 1, 2, 0, 1, 2]` with 4 misses:
after loading `{0, 1}`, evicts `1` for `2` so `0` hits, then evicts `0` for `1` so `2` hits. -/
private def cycleOptStates : List (Finset ℕ) :=
  [{0}, {0, 1}, {0, 2}, {0, 2}, {1, 2}, {1, 2}]

private theorem validSchedule_cycleOptStates :
    paramsTwoBlocks.pagingProblem.ValidSchedule ∅ cycleReqs cycleOptStates := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine ⟨by decide, by decide, by decide, ?_⟩ <;> decide

/-- On `[0, 1, 2, 0, 1, 2]` with `k = 2` (`M = 8, B = 4`):
* `lruIOCost (M, B) = 6` (thrashes on every step),
* `3 ≤ idealIOCost (M, B) ≤ 4` (cold-miss lower bound vs. explicit 4-miss offline schedule),
* `lruIOCost (2M, B) = 3` (hits all repeated requests, concretely below `2 * 3`). -/
example :
    lruIOCost paramsTwoBlocks ∅ cycleReqs = 6 ∧
      3 ≤ idealIOCost paramsTwoBlocks ∅ cycleReqs ∧
      idealIOCost paramsTwoBlocks ∅ cycleReqs ≤ 4 ∧
      lruIOCost paramsTwoBlocks.doubleMem ∅ cycleReqs = 3 := by
  have hlru2 : lruIOCost paramsTwoBlocks ∅ cycleReqs = 6 := by
    rw [lruIOCost_empty]; decide
  have hlo : 3 ≤ idealIOCost paramsTwoBlocks ∅ cycleReqs := by
    have := card_toFinset_le_idealIOCost_empty paramsTwoBlocks cycleReqs
    exact le_trans (ENat.natCast_le_natCast.mpr (by decide : 3 ≤ cycleReqs.toFinset.card)) this
  have hhi : idealIOCost paramsTwoBlocks ∅ cycleReqs ≤ 4 :=
    (idealIOCost_le_of_validSchedule (validCache_empty _) validSchedule_cycleOptStates).trans
      (ENat.natCast_le_natCast.mpr (by decide))
  have hlru4 : lruIOCost paramsTwoBlocks.doubleMem ∅ cycleReqs = 3 := by
    rw [lruIOCost_empty]; decide
  exact ⟨hlru2, hlo, hhi, hlru4⟩

/-- Non-divisible `(M, B) = (5, 3)` concrete check (`cacheBlocks = 1`,
`doubleMem.cacheBlocks = 3`): evaluates `lruIOCost = 6` at `(5, 3)`, `lruIOCost = 3` at `(10, 3)`,
and the cold-miss lower bound `3 ≤ idealIOCost` at `(5, 3)` without assuming `B ∣ M`. -/
example :
    paramsNonDiv.cacheBlocks = 1 ∧
      paramsNonDiv.doubleMem.cacheBlocks = 3 ∧
      lruIOCost paramsNonDiv ∅ cycleReqs = 6 ∧
      lruIOCost paramsNonDiv.doubleMem ∅ cycleReqs = 3 ∧
      3 ≤ idealIOCost paramsNonDiv ∅ cycleReqs := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · exact le_trans (ENat.natCast_le_natCast.mpr (by decide : 3 ≤ cycleReqs.toFinset.card))
      (card_toFinset_le_idealIOCost_empty paramsNonDiv cycleReqs)

/-! ### Tall-cache threshold counterexample (`M = B^2` vs `M < B^2` on a `4 x 4` tile) -/

/-- Tall-cache hierarchy at `B = 4` (`M = B^2 = 16`, `cacheBlocks = 4 = B`). -/
private def paramsTall4 : Params := ⟨16, 4, by decide, by decide⟩

/-- One block below the tall-cache threshold at `B = 4` (`M = 12 < B^2`,
`cacheBlocks = 3 = B - 1`). -/
private def paramsShort4 : Params := ⟨12, 4, by decide, by decide⟩

/-- Column-by-column scan of a `4 x 4` row-major tile (`B = 4`), cycling through row blocks `0..3`
four times (`16` word reads). -/
private def tileColReqs : List ℕ :=
  [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]

/-- Optimal 8-miss offline schedule for `paramsShort4` (`cacheBlocks = 3`) on `tileColReqs`. -/
private def tileColOptStates : List (Finset ℕ) :=
  [ {0}, {0, 1}, {0, 1, 2}, {0, 1, 3},
    {0, 1, 3}, {0, 1, 3}, {0, 2, 3}, {0, 2, 3},
    {0, 2, 3}, {1, 2, 3}, {1, 2, 3}, {1, 2, 3},
    {0, 1, 2}, {0, 1, 2}, {0, 1, 2}, {0, 1, 3} ]

private theorem validSchedule_tileColOptStates :
    paramsShort4.pagingProblem.ValidSchedule ∅ tileColReqs tileColOptStates := by
  iterate 16 refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  trivial

private theorem mem_finalState_snoc {k : ℕ} {s : Finset ℕ} {xs : List ℕ} {q : ℕ}
    {ss : List (Finset ℕ)} (hv : (problem ℕ k).ValidSchedule s (xs ++ [q]) ss) :
    q ∈ (problem ℕ k).finalState s ss := by
  obtain ⟨ss₁, ss₂, rfl, _, hv₂, _⟩ := validSchedule_split hv
  cases ss₂ with
  | nil => cases hv₂
  | cons s' rest =>
    cases rest with
    | nil =>
      rw [Problem.finalState_append]
      exact hv₂.1.2.2.1
    | cons _ _ => cases hv₂.2

private theorem one_le_scheduleCost_of_mem_notMem {s : Finset ℕ} {p : ℕ} {ws : List ℕ}
    {ss : List (Finset ℕ)} (hs : s.card ≤ 3) (hps : p ∈ s) (hpw : p ∉ ws.toFinset)
    (hcard : ws.toFinset.card = 3) (hv : (problem ℕ 3).ValidSchedule s ws ss) :
    1 ≤ (problem ℕ 3).scheduleCost s ws ss := by
  have hopt := card_sdiff_le_scheduleCost hv
  have hsub : (insert p ws.toFinset).card ≤ (ws.toFinset \ s).card + s.card := by
    have h1 : insert p ws.toFinset ⊆ (ws.toFinset \ s) ∪ s := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxw
      · exact Finset.mem_union_right _ hps
      · by_cases hxs : x ∈ s
        · exact Finset.mem_union_right _ hxs
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxw, hxs⟩)
    exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [Finset.card_insert_of_notMem hpw, hcard] at hsub
  omega

private theorem peel_phase3 {s : Finset ℕ} {p a b c : ℕ} {ys : List ℕ}
    {ss : List (Finset ℕ)} (hs : s.card ≤ 3) (hps : p ∈ s)
    (hpw : p ∉ ([a, b, c] : List ℕ).toFinset)
    (hcard : ([a, b, c] : List ℕ).toFinset.card = 3)
    (hv : (problem ℕ 3).ValidSchedule s ([a, b, c] ++ ys) ss) :
    ∃ s' ss', s'.card ≤ 3 ∧ c ∈ s' ∧ (problem ℕ 3).ValidSchedule s' ys ss' ∧
      1 + (problem ℕ 3).scheduleCost s' ys ss' ≤
        (problem ℕ 3).scheduleCost s ([a, b, c] ++ ys) ss := by
  obtain ⟨ss₁, ss₂, _, hv₁, hv₂, hcost⟩ := validSchedule_split hv
  refine ⟨_, ss₂, validCache_finalState hs hv₁,
    mem_finalState_snoc (xs := [a, b]) hv₁, hv₂, ?_⟩
  have h1 := one_le_scheduleCost_of_mem_notMem hs hps hpw hcard hv₁
  omega

private theorem eight_le_scheduleCost_tileColReqs {states : List (Finset ℕ)}
    (hv : paramsShort4.pagingProblem.ValidSchedule ∅ tileColReqs states) :
    8 ≤ paramsShort4.pagingProblem.scheduleCost ∅ tileColReqs states := by
  change (problem ℕ 3).ValidSchedule ∅
    ([0, 1, 2, 3] ++ ([0, 1, 2] ++ ([3, 0, 1] ++ ([2, 3, 0] ++ [1, 2, 3])))) states at hv
  obtain ⟨ss₀, ss₁, _, hv₀, hv₁, hcost₀⟩ := validSchedule_split hv
  have h0 : 4 ≤ (problem ℕ 3).scheduleCost ∅ [0, 1, 2, 3] ss₀ :=
    le_trans (by decide : 4 ≤ ([0, 1, 2, 3] : List ℕ).toFinset.card)
      (by simpa only [Finset.sdiff_empty] using card_sdiff_le_scheduleCost hv₀)
  have hs₁ : ((problem ℕ 3).finalState ∅ ss₀).card ≤ 3 :=
    validCache_finalState (validCache_empty 3) hv₀
  have hm₁ : 3 ∈ (problem ℕ 3).finalState ∅ ss₀ :=
    mem_finalState_snoc (xs := [0, 1, 2]) hv₀
  obtain ⟨s₂, ss₂, hs₂, hm₂, hv₂, h1⟩ := peel_phase3 hs₁ hm₁ (by decide) (by decide) hv₁
  obtain ⟨s₃, ss₃, hs₃, hm₃, hv₃, h2⟩ := peel_phase3 hs₂ hm₂ (by decide) (by decide) hv₂
  obtain ⟨s₄, ss₄, hs₄, hm₄, hv₄, h3⟩ := peel_phase3 hs₃ hm₃ (by decide) (by decide) hv₃
  have h4 := one_le_scheduleCost_of_mem_notMem hs₄ hm₄ (by decide) (by decide) hv₄
  change 8 ≤ (problem ℕ 3).scheduleCost ∅
    ([0, 1, 2, 3] ++ ([0, 1, 2] ++ ([3, 0, 1] ++ ([2, 3, 0] ++ [1, 2, 3])))) states
  omega

/-- **Tall-cache boundary witness (`M = B^2` vs `M < B^2` at `B = 4`):**
scanning a `4 x 4` row-major tile column-by-column incurs `lruIOCost = idealIOCost = 4` (`1` miss
per row block) when `M = B^2 = 16` (`cacheBlocks = 4`), whereas dropping by one block to
`M = 12 < B^2` (`cacheBlocks = 3`) thrashes LRU to `16` misses (`4x` blowup, `1` miss per word) and
forces even clairvoyant replacement to incur `idealIOCost = 8` (`2x` blowup). -/
example :
    lruIOCost paramsTall4 ∅ tileColReqs = 4 ∧
      idealIOCost paramsTall4 ∅ tileColReqs = 4 ∧
      lruIOCost paramsShort4 ∅ tileColReqs = 16 ∧
      idealIOCost paramsShort4 ∅ tileColReqs = 8 := by
  have hlru_tall : lruIOCost paramsTall4 ∅ tileColReqs = 4 := by decide
  have hid_tall : idealIOCost paramsTall4 ∅ tileColReqs = 4 := by
    refine le_antisymm ?_ ?_
    · exact (idealIOCost_le_lruIOCost paramsTall4 ∅ tileColReqs).trans_eq
        (congrArg Nat.cast hlru_tall)
    · exact le_trans (ENat.natCast_le_natCast.mpr (by decide : 4 ≤ tileColReqs.toFinset.card))
        (card_toFinset_le_idealIOCost_empty paramsTall4 tileColReqs)
  have hlru_short : lruIOCost paramsShort4 ∅ tileColReqs = 16 := by decide
  have hid_short : idealIOCost paramsShort4 ∅ tileColReqs = 8 := by
    refine le_antisymm ?_ ?_
    · exact (idealIOCost_le_of_validSchedule (validCache_empty _)
        validSchedule_tileColOptStates).trans (ENat.natCast_le_natCast.mpr (by decide))
    · obtain ⟨states, hv, hcost⟩ :=
        exists_validSchedule_idealIOCost paramsShort4 (validCache_empty _) tileColReqs
      rw [← hcost]
      exact ENat.natCast_le_natCast.mpr (eight_le_scheduleCost_tileColReqs hv)
  exact ⟨hlru_tall, hid_tall, hlru_short, hid_short⟩

/-! ### Certified Word-RAM linear scan witness -/

private def sampleMem (a : ℕ) : ℕ :=
  if 3 ≤ a ∧ a < 9 then a - 2 else 0

private def sampleScanInit : Data 7 :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => 3 -- base = 3 (unaligned for B = 4)
    | ⟨1, _⟩ => 6 -- len = 6
    | _ => 0,
   sampleMem⟩

/-- Simultaneous Word-RAM and external-memory linear scan witness on `[3, 9)` (`values [1..6]`):
computes exact sum `21` in `41` instructions with read-only memory and `3 ≤ ⌈6 / 4⌉ + 1` I/Os
even on a single-block cache `M = B = 4`. -/
example :
    ∃ y ts,
      TraceExec 16 scanProgram sampleScanInit y 41 ts ∧
        Exec 16 scanProgram sampleScanInit y 41 ∧
        y.mem = sampleMem ∧
        y.regs Scan.Reg.acc = 21 ∧
        idealIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 3 ∧
        lruIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 3 := by
  have hsum_val : ∑ j ∈ Finset.range 6, sampleMem (3 + j) = 21 := by decide
  have h1 : Fits 16 1 := by decide
  have haddr : Fits 16 (sampleScanInit.regs Scan.Reg.base + sampleScanInit.regs Scan.Reg.len) := by
    decide
  have hsum : Fits 16 (∑ j ∈ Finset.range (sampleScanInit.regs Scan.Reg.len),
      sampleScanInit.mem (sampleScanInit.regs Scan.Reg.base + j)) := by
    change Fits 16 (∑ j ∈ Finset.range 6, sampleMem (3 + j))
    rw [hsum_val]
    decide
  obtain ⟨y, htr, hym, _, _, hya⟩ := scanProgram_traceExec sampleScanInit h1 haddr hsum
  have hio : lruIOCost paramsOneBlock ∅ (traceBlocks 4 (scanTrace sampleMem 3 6)) = 3 := by
    rw [traceBlocks_scanTrace,
      lruIOCost_empty_of_pairwise_le paramsOneBlock (pairwise_le_contiguousBlocks 4 3 6)]
    decide
  have hid : idealIOCost paramsOneBlock ∅ (traceBlocks 4 (scanTrace sampleMem 3 6)) = 3 := by
    rw [traceBlocks_scanTrace,
      idealIOCost_empty_of_pairwise_le paramsOneBlock (pairwise_le_contiguousBlocks 4 3 6)]
    exact congrArg Nat.cast (by decide)
  refine ⟨y, scanTrace sampleMem 3 6, htr, htr.exec, hym, ?_, hid, hio⟩
  change y.regs Scan.Reg.acc = ∑ j ∈ Finset.range 6, sampleMem (3 + j) at hya
  exact hya.trans hsum_val

private def sampleAlignedScanInit : Data 7 :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => 8 -- base = 8 (block-aligned for B = 4)
    | ⟨1, _⟩ => 6 -- len = 6
    | _ => 0,
   fun a => if 8 ≤ a ∧ a < 14 then 1 else 0⟩

/-- Direct instantiation of `scanProgram_spec` on a block-aligned array `[8, 14)` (`B = 4`):
certifies exact sum `6` in `41` Word-RAM instructions and exact `2 = ⌈6 / 4⌉` I/Os under both
ideal-cache and LRU for `M = B = 4`. -/
example :
    ∃ y ts,
      TraceExec 16 scanProgram sampleAlignedScanInit y 41 ts ∧
        y.regs Scan.Reg.acc = 6 ∧
        idealIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 2 ∧
        lruIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 2 := by
  have hsum_val :
      ∑ j ∈ Finset.range 6, (if 8 ≤ 8 + j ∧ 8 + j < 14 then 1 else 0) = 6 := by decide
  have h1 : Fits 16 1 := by decide
  have haddr : Fits 16 (sampleAlignedScanInit.regs Scan.Reg.base +
      sampleAlignedScanInit.regs Scan.Reg.len) := by decide
  have hsum : Fits 16 (∑ j ∈ Finset.range (sampleAlignedScanInit.regs Scan.Reg.len),
      sampleAlignedScanInit.mem (sampleAlignedScanInit.regs Scan.Reg.base + j)) := by
    change Fits 16 (∑ j ∈ Finset.range 6, (if 8 ≤ 8 + j ∧ 8 + j < 14 then 1 else 0))
    rw [hsum_val]; decide
  obtain ⟨y, ts, htr, _, hya, hio⟩ := scanProgram_spec sampleAlignedScanInit h1 haddr hsum
  obtain ⟨heq, _, hdvd⟩ := hio paramsOneBlock
  have hlru2 : lruIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 2 := by
    have := hdvd (by decide)
    exact this
  refine ⟨y, ts, htr, ?_, heq.trans (congrArg Nat.cast hlru2), hlru2⟩
  change y.regs Scan.Reg.acc =
    ∑ j ∈ Finset.range 6, (if 8 ≤ 8 + j ∧ 8 + j < 14 then 1 else 0) at hya
  exact hya.trans hsum_val

/-! ### External-memory B-tree concrete witness (`t = 3`) -/

/-- Well-formed height-2 B-tree of minimum degree `t = 3` holding 10 entries (each non-root child
has `2` or `3` keys, satisfying `t - 1 = 2 ≤ rest.length ≤ 2 * t - 1 = 5`). -/
def sampleBTree3 : BTree ℕ String :=
  .node
    (.node .leaf [(1, "a", .leaf), (2, "b", .leaf), (3, "c", .leaf)])
    [ (4, "d", .node .leaf [(5, "e", .leaf), (6, "f", .leaf)]),
      (7, "g", .node .leaf [(8, "h", .leaf), (9, "i", .leaf), (10, "j", .leaf)]) ]

private def btree3RankedStore : RankedStore ℕ String ℕ
  | 0 => ⟨⟨some 1, 3⟩, [⟨4, "d", ⟨some 2, 2⟩⟩, ⟨7, "g", ⟨some 3, 3⟩⟩]⟩
  | 1 => ⟨⟨none, 0⟩, [⟨1, "a", ⟨none, 0⟩⟩, ⟨2, "b", ⟨none, 0⟩⟩, ⟨3, "c", ⟨none, 0⟩⟩]⟩
  | 2 => ⟨⟨none, 0⟩, [⟨5, "e", ⟨none, 0⟩⟩, ⟨6, "f", ⟨none, 0⟩⟩]⟩
  | 3 => ⟨⟨none, 0⟩, [⟨8, "h", ⟨none, 0⟩⟩, ⟨9, "i", ⟨none, 0⟩⟩, ⟨10, "j", ⟨none, 0⟩⟩]⟩
  | _ => ⟨⟨none, 0⟩, []⟩

private def btree3Store : Store ℕ String ℕ := btree3RankedStore.toStore

private theorem denotesRanked_btree3 :
    DenotesRanked btree3RankedStore (some 0) sampleBTree3 := by
  simp only [sampleBTree3, denotesRanked_some_node_iff, btree3RankedStore, BTree.size, BTree.toList,
    BTree.toListRest, List.nil_append, List.cons_append, List.length_cons, List.length_nil,
    denotesRankedRest_cons_cons_iff, denotesRankedRest_nil_nil, denotesRanked_none_leaf, and_self]

/-- Well-formedness (`t = 3`) and store denotation witness for `sampleBTree3`. -/
example : IsWF 3 sampleBTree3 ∧ DenotesRanked btree3RankedStore (some 0) sampleBTree3 :=
  ⟨by decide, denotesRanked_btree3⟩

/-- Concrete evaluations for `sampleBTree3` under single-block `oracleBlockTrace` and aligned
4-word `wordLayoutBlockTrace` (`B = 4`, `addr h = 4 * h`, `words h = 4`): checks exact outputs,
`queryTrace`, `rangeVisits = 4` (for `K = 8` output keys, strictly tighter than `2 * height + K`),
and exact single-block-cache `lruIOCost` counts (`2` for point queries, `4` for `rangeR`). -/
example :
    PFunctor.FreeM.eval btree3Store (lookupR 2 6 (some 0)) = some "f" ∧
      queryTrace btree3Store (lookupR 2 6 (some 0)) = [0, 2] ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (lookupR 2 6 (some 0))) = 2 ∧
      PFunctor.FreeM.eval btree3Store (minR 2 (some 0)) = some (1, "a") ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (minR 2 (some 0))) = 2 ∧
      PFunctor.FreeM.eval btree3Store (maxR 2 (some 0)) = some (10, "j") ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (maxR 2 (some 0))) = 2 ∧
      PFunctor.FreeM.eval btree3RankedStore (rankR 2 8 (some 0)) = 7 ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3RankedStore (fun h => [h]) (rankR 2 8 (some 0))) = 2 ∧
      rangeVisits 2 9 sampleBTree3 = 4 ∧
      (BTree.range 2 9 sampleBTree3).length = 8 ∧
      queryTrace btree3Store (rangeR 2 2 9 (some 0)) = [0, 1, 2, 3] ∧
      lruIOCost paramsOneBlock ∅
        (wordLayoutBlockTrace 4 btree3Store (fun h => 4 * h) (fun _ => 4)
          (rangeR 2 2 9 (some 0))) = 4 := by
  have hd : Denotes btree3Store (some 0) sampleBTree3 := denotesRanked_btree3.toDenotes
  have hf : sampleBTree3.height ≤ 2 := by decide
  refine ⟨by decide, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_,
    ?_, ?_, by decide, ?_⟩
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · rw [← countQueries_rangeR_eq hd hf 2 9]; decide
  · rw [← eval_rangeR hd hf 2 9]; decide
  · rw [lruIOCost_empty]; decide

/-- Boundary check on `sampleBTree3` contrasting `oracleBlockTrace` (`queryTrace = [0, 1, 2, 3]`,
which retains root page `0`'s remaining `PageEntry` elements in the uncharged `PFunctor.FreeM`
continuation and incurs `4` misses on `paramsOneBlock`) against an explicit parent-re-reading block
trace `[0, 1, 0, 2, 0, 3]` (which thrashes to `6 > 4` misses on `paramsOneBlock` where
`cacheBlocks = 1`, and drops back to `4` misses on `paramsTwoBlocks` where `cacheBlocks = 2`
retains root `0` across child reads). -/
example :
    0 ∉ (queryTrace btree3Store (rangeR 2 2 9 (some 0))).drop 1 ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (rangeR 2 2 9 (some 0))) = 4 ∧
      lruIOCost paramsOneBlock ∅ [0, 1, 0, 2, 0, 3] = 6 ∧
      lruIOCost paramsTwoBlocks ∅ [0, 1, 0, 2, 0, 3] = 4 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-! ### Realistic 18-word (`6 * t`) node-stride word layout and warm-cache composition -/

/-- Single-block cache at realistic `t = 3` Word-RAM arena stride (`B = 6 * 3 = 18` words, matching
`BTree.WordRAM.nodeStride 3 = 18`). -/
private def paramsNode18 : Params := ⟨18, 18, by decide, by decide⟩

/-- Two-block cache at 18-word node stride (`M = 36, B = 18`, `cacheBlocks = 2`). -/
private def paramsTwoNodes18 : Params := ⟨36, 18, by decide, by decide⟩

/-- Realistic 18-word (`6 * t` at `t = 3`) `wordLayoutBlockTrace` evaluation and warm-cache
bounds:
* aligned `addr h = 18 * h`, `words h = 18` incurs `4` misses from `∅` on `paramsNode18`, and drops
  to `2` misses (`<= 4`) on `paramsTwoNodes18` when warm-started with root and child blocks `[0, 1]`
  (exercising `rangeR_wordLayout_lruIOCost_le_log` and `lruIOCost_le_empty`),
* unaligned `addr h = 18 * h + 6`, `words h = 18` satisfies `lruIOCost_wordLayoutBlockTrace_le`
  from a warm cache (`<= (1 + 1) * 4 = 8`),
* warm-cache `lruIOCost_le_length_destutter`, `lruIOCost_contiguousBlocks_le`,
  `lruIOCost_contiguousBlocks_le_of_dvd`, and fuel-truncated `lookupR_lruIOCost_le_log` at
  `fuel = 0` (`< sampleBTree3.height`) all hold cleanly. -/
example :
    lruIOCost paramsNode18 ∅
        (wordLayoutBlockTrace 18 btree3Store (fun h => 18 * h) (fun _ => 18)
          (rangeR 2 2 9 (some 0))) = 4 ∧
      lruIOCost paramsTwoNodes18 ⟨[0, 1], by decide, by decide⟩
        (wordLayoutBlockTrace 18 btree3Store (fun h => 18 * h) (fun _ => 18)
          (rangeR 2 2 9 (some 0))) = 2 ∧
      lruIOCost paramsTwoNodes18 ⟨[0, 1], by decide, by decide⟩
        (wordLayoutBlockTrace 18 btree3Store (fun h => 18 * h) (fun _ => 18)
          (rangeR 2 2 9 (some 0))) ≤
        1 * (2 * (Nat.log 3 ((sampleBTree3.size + 1) / 2) + 1) +
          (BTree.range 2 9 sampleBTree3).length / (3 - 1)) ∧
      lruIOCost paramsTwoNodes18 ⟨[0, 1], by decide, by decide⟩
        (wordLayoutBlockTrace 18 btree3Store (fun h => 18 * h + 6) (fun _ => 18)
          (rangeR 2 2 9 (some 0))) ≤
        (1 + 1) * countQueries btree3Store (rangeR 2 2 9 (some 0)) ∧
      lruIOCost paramsTwoBlocks ⟨[1, 2], by decide, by decide⟩ [1, 1, 2, 2, 3, 3] ≤
        (([1, 1, 2, 2, 3, 3] : List ℕ).destutter (· ≠ ·)).length ∧
      lruIOCost paramsTwoBlocks ⟨[1, 2], by decide, by decide⟩ (contiguousBlocks 4 3 6) ≤
        (6 + 4 - 1) / 4 + 1 ∧
      lruIOCost paramsTwoBlocks ⟨[2, 3], by decide, by decide⟩ (contiguousBlocks 4 8 6) ≤
        (6 + 4 - 1) / 4 ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (lookupR 0 6 (some 0))) ≤
        1 * (Nat.log 3 ((sampleBTree3.size + 1) / 2) + 1) := by
  have hwf : IsWF 3 sampleBTree3 := by decide
  have hd : Denotes btree3Store (some 0) sampleBTree3 := denotesRanked_btree3.toDenotes
  exact ⟨by decide, by decide,
    rangeR_wordLayout_lruIOCost_le_log paramsTwoNodes18 _ hwf hd
      (fun h => ⟨h, rfl⟩) (fun _ => by decide) 2 9,
    lruIOCost_wordLayoutBlockTrace_le paramsTwoNodes18 _ btree3Store
      (fun h => 18 * h + 6) (fun _ => 18) (c := 1) (fun _ => by decide) _,
    lruIOCost_le_length_destutter paramsTwoBlocks _ _,
    lruIOCost_contiguousBlocks_le paramsTwoBlocks _ 3 6,
    lruIOCost_contiguousBlocks_le_of_dvd paramsTwoBlocks _ (by decide) 6,
    lookupR_lruIOCost_le_log paramsOneBlock ∅ hwf hd (c := 1) (fun _ => le_rfl) 6⟩

/-! ### Height-2 `t = 6` parent-reread counterexample violating `rangeR_lruIOCost_le_log` -/

private def leaf5 (a : ℕ) : BTree ℕ Unit :=
  .node .leaf
    [(a, (), .leaf), (a + 1, (), .leaf), (a + 2, (), .leaf),
     (a + 3, (), .leaf), (a + 4, (), .leaf)]

/-- Well-formed height-2 B-tree of minimum degree `t = 6` with `5` root keys and `6` leaf children
holding `5 = t - 1` keys each (`size = 35`). -/
private def sampleBTree6 : BTree ℕ Unit :=
  .node (leaf5 1)
    [ (6, (), leaf5 7),
      (12, (), leaf5 13),
      (18, (), leaf5 19),
      (24, (), leaf5 25),
      (30, (), leaf5 31) ]

private def leaf5View (a : ℕ) : NodeView ℕ Unit ℕ :=
  ⟨none, [⟨a, (), none⟩, ⟨a + 1, (), none⟩, ⟨a + 2, (), none⟩,
    ⟨a + 3, (), none⟩, ⟨a + 4, (), none⟩]⟩

private def btree6Store : Store ℕ Unit ℕ
  | 0 => ⟨some 1, [⟨6, (), some 2⟩, ⟨12, (), some 3⟩, ⟨18, (), some 4⟩,
    ⟨24, (), some 5⟩, ⟨30, (), some 6⟩]⟩
  | 1 => leaf5View 1
  | 2 => leaf5View 7
  | 3 => leaf5View 13
  | 4 => leaf5View 19
  | 5 => leaf5View 25
  | 6 => leaf5View 31
  | _ => ⟨none, []⟩

private theorem denotes_leaf5 {h a : ℕ} (heq : btree6Store h = leaf5View a) :
    Denotes btree6Store (some h) (leaf5 a) := by
  simp only [leaf5, leaf5View, denotes_some_node_iff, heq, denotesRest_cons_cons_iff,
    denotesRest_nil_nil, denotes_none_leaf, and_self]

private theorem denotes_btree6 : Denotes btree6Store (some 0) sampleBTree6 := by
  rw [sampleBTree6, denotes_some_node_iff]
  change Denotes btree6Store (some 1) (leaf5 1) ∧
    DenotesRest btree6Store
      [⟨6, (), some 2⟩, ⟨12, (), some 3⟩, ⟨18, (), some 4⟩, ⟨24, (), some 5⟩, ⟨30, (), some 6⟩] _
  simp only [denotesRest_cons_cons_iff, denotesRest_nil_nil, true_and, and_true]
  exact ⟨denotes_leaf5 rfl, denotes_leaf5 rfl, denotes_leaf5 rfl,
    denotes_leaf5 rfl, denotes_leaf5 rfl, denotes_leaf5 rfl⟩

/-- Parent-re-reading block trace on `sampleBTree6` when a true 1-block bounded-register machine
cannot retain root page `0` across child visits `1..6`. -/
private def parentRereadTrace6 : List ℕ :=
  [0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6]

/-- **Bound-violating 1-block parent-reread boundary witness (`t = 6, N = 35, K = 35`):**
`Cslib.ExternalMemory.rangeR_lruIOCost_le_log` at `c = 1` bounds `oracleBlockTrace` misses on
`sampleBTree6` by `1 * (2 * (Nat.log 6 18 + 1) + 35 / 5) = 11` (attaining `7` misses because root
`0` is held in the uncharged `PFunctor.FreeM` continuation). By contrast, a 1-block
bounded-register machine that must re-read root `0` between child visits (`parentRereadTrace6`)
incurs `12 > 11` misses on `paramsOneBlock` (`cacheBlocks = 1`), strictly violating the
`oracleBlockTrace` bound unless either `cacheBlocks >= 2` (`7 <= 11` misses on `paramsTwoBlocks`)
or horizontal leaf links eliminate parent re-reads (`7` misses on `[0, 1, 2, 3, 4, 5, 6]`). -/
example :
    IsWF 6 sampleBTree6 ∧
      Denotes btree6Store (some 0) sampleBTree6 ∧
      sampleBTree6.size = 35 ∧
      1 * (2 * (Nat.log 6 ((sampleBTree6.size + 1) / 2) + 1) +
        (BTree.range 1 35 sampleBTree6).length / (6 - 1)) = 11 ∧
      queryTrace btree6Store (rangeR 2 1 35 (some 0)) = [0, 1, 2, 3, 4, 5, 6] ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree6Store (fun h => [h]) (rangeR 2 1 35 (some 0))) = 7 ∧
      lruIOCost paramsOneBlock ∅ parentRereadTrace6 = 12 ∧
      1 * (2 * (Nat.log 6 ((sampleBTree6.size + 1) / 2) + 1) +
        (BTree.range 1 35 sampleBTree6).length / (6 - 1)) <
        lruIOCost paramsOneBlock ∅ parentRereadTrace6 ∧
      lruIOCost paramsTwoBlocks ∅ parentRereadTrace6 = 7 := by
  have hf : sampleBTree6.height ≤ 2 := by decide
  have hlen : (BTree.range 1 35 sampleBTree6).length = 35 := by
    rw [← eval_rangeR denotes_btree6 hf 1 35]
    decide
  have hsz : sampleBTree6.size = 35 := by decide
  have hrhs :
      1 * (2 * (Nat.log 6 ((sampleBTree6.size + 1) / 2) + 1) +
        (BTree.range 1 35 sampleBTree6).length / (6 - 1)) = 11 := by
    rw [hsz, hlen]
    decide
  refine ⟨by decide, denotes_btree6, hsz, hrhs, by decide, by decide, by decide, ?_, by decide⟩
  rw [hrhs]
  decide

/-! ### Oversized initial cache boundary (`idealIOCost = ⊤`) vs. valid cache -/

/-- Minimal single-block cache (`M = B = 1`, `cacheBlocks = 1`). -/
private def paramsUnitBlock : Params := ⟨1, 1, Nat.one_pos, le_rfl⟩

/-- Boundary witness: for `cacheBlocks = 1` and oversized initial cache `s₀ = {0, 1}`,
`idealIOCost` evaluates to `⊤` on both nonempty request sequences and `[]` (rather than `0`),
whereas the valid initial cache `{0}` yields finite costs `0` (on `[]` and cache hits `[0, 0]`)
and `1` (on a single cold miss `[1]`). -/
example :
    ¬ ValidCache paramsUnitBlock.cacheBlocks ({0, 1} : Finset ℕ) ∧
      idealIOCost paramsUnitBlock {0, 1} [2, 3, 4] = ⊤ ∧
      idealIOCost paramsUnitBlock {0, 1} [] = ⊤ ∧
      idealIOCost paramsUnitBlock {0} [] = 0 ∧
      idealIOCost paramsUnitBlock {0} [0, 0] = 0 ∧
      idealIOCost paramsUnitBlock {0} [1] = 1 := by
  have hinv : ¬ ValidCache paramsUnitBlock.cacheBlocks ({0, 1} : Finset ℕ) := by
    unfold ValidCache paramsUnitBlock Params.cacheBlocks
    decide
  have hval : ValidCache paramsUnitBlock.cacheBlocks ({0} : Finset ℕ) := by
    unfold ValidCache paramsUnitBlock Params.cacheBlocks
    decide
  have hhit : idealIOCost paramsUnitBlock {0} [0, 0] = 0 := by
    refine le_antisymm ?_ zero_le
    have hv : paramsUnitBlock.pagingProblem.ValidSchedule {0} [0, 0] [{0}, {0}] := by
      refine ⟨?_, ?_, trivial⟩ <;> exact ⟨hval, hval, by decide, by decide⟩
    exact (idealIOCost_le_of_validSchedule hval hv).trans (ENat.natCast_le_natCast.mpr (by decide))
  have hmiss : idealIOCost paramsUnitBlock {0} [1] = 1 := by
    refine le_antisymm ?_ ?_
    · exact (idealIOCost_le_length paramsUnitBlock hval [1]).trans
        (ENat.natCast_le_natCast.mpr (by decide))
    · exact le_trans (ENat.natCast_le_natCast.mpr (by decide : 1 ≤ ([1].toFinset \ {0}).card))
        (card_sdiff_le_idealIOCost paramsUnitBlock {0} [1])
  exact ⟨hinv,
    (idealIOCost_eq_top_iff paramsUnitBlock {0, 1} [2, 3, 4]).mpr hinv,
    (idealIOCost_eq_top_iff paramsUnitBlock {0, 1} []).mpr hinv,
    idealIOCost_nil paramsUnitBlock hval,
    hhit, hmiss⟩

end CslibFrontierTests.ExternalMemory
