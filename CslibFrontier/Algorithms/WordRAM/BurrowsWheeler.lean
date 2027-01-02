/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Decode
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Algorithms.WordRAM.Histogram
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.SortedCount
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Burrows–Wheeler Inversion on the Word-RAM

Linear-time implementation of Algorithm D of [BurrowsWheeler1994] (Sections 2 and 4.2) on the
standard-basis Word-RAM (`Basis.standard`) for words over a bounded integer alphabet `[0, σ)`:

1. **`buildTablesCode`** clears `σ` buckets at `cBase` via `zeroFill`, scans the last column `L`
   once to populate both the rank array `P[0..|L|)` (`rankTable L`) at `pBase` and per-symbol
   frequencies in `cBase`, and runs an exclusive prefix-sum scan over `[0, σ)` so that
   `C[b] = L.countP (· < b)`, in `11 * σ + 11 * |L| + 13` machine instructions.
2. **`lfDecodeCode`** executes up to `|L|` table-driven LF steps `r ↦ P[r] + C[L[r]]` from row
   `I`, writing decoded symbols backwards into an output buffer so that halting returns
   `inverseBwt (L, I)` as a length-prefixed array without a post-copy pass, in `14 * |L| + 9`
   machine instructions.
3. **`decodeCode` / `decodeProgram`** unpacks an encoded input `inp = ⟨L, I, σ⟩` (`[I, σ] ++ L`),
   places `C`, `P`, and the output buffer in disjoint regions after the input, and returns
   `inverseBwt (L, I)` in at most `25 * |L| + 11 * σ + 34` instructions at any word width `w` with
   `Fits w (3 * |L| + σ + 4)` and `Fits w I` (equivalently `InputFits w inp.encode` under
   `inp.Valid`). On `bwt u` (with `∀ c ∈ u, c < σ`),
   `decodeProgram_bwt` discharges `InputFits` automatically from `bwtIndex u ≤ |u|` and recovers
   `u` in `O(|u| + σ)` instructions.

## Main definitions

* `Cslib.Algorithms.WordRAM.BurrowsWheeler.Input`: integer-alphabet decoder input `⟨L, I, σ⟩`.
* `Cslib.Algorithms.WordRAM.BurrowsWheeler.buildTablesCode`: `O(|L| + σ)` `C` and `P` table builder.
* `Cslib.Algorithms.WordRAM.BurrowsWheeler.lfDecodeCode`: `O(|L|)` table-driven LF-step decoder.
* `Cslib.Algorithms.WordRAM.BurrowsWheeler.decodeCode`, `decodeProgram`: end-to-end BWT inversion.

## Main results

* `Cslib.Algorithms.WordRAM.BurrowsWheeler.buildTablesCode_exec`: builds `C` and `rankTable L`
  within `11 * σ + 11 * |L| + 13` instructions.
* `Cslib.Algorithms.WordRAM.BurrowsWheeler.lfDecodeCode_exec`: decodes `inverseBwt (L, I)` within
  `14 * |L| + 9` instructions.
* `Cslib.Algorithms.WordRAM.BurrowsWheeler.decodeCode_exec`,
  `Cslib.Algorithms.WordRAM.BurrowsWheeler.decodeProgram_computesListInTime`: end-to-end
  `O(|L| + σ)` Word-RAM BWT inversion.
* `Cslib.Algorithms.WordRAM.BurrowsWheeler.decodeProgram_bwt`: recovers `u` from `bwt u` within
  `25 * |u| + 11 * σ + 34` instructions whenever `∀ c ∈ u, c < σ` and `Fits w (3 * |u| + σ + 4)`.

## References

* [BurrowsWheeler1994]
-/

public section

namespace Cslib.Algorithms.WordRAM.BurrowsWheeler

open Cslib.WordRAM
open Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Input encoding and pure count identities -/

/-- Input to the integer-alphabet Burrows–Wheeler decoder: the last column `last`, the starting
row index `index`, and the strict alphabet upper bound `alphabetSize`. -/
structure Input where
  /-- The last column `L`. -/
  last : List ℕ
  /-- The starting row index `I`. -/
  index : ℕ
  /-- Strict upper bound `σ` on symbols appearing in `last`. -/
  alphabetSize : ℕ
  deriving DecidableEq, Repr

/-- Every symbol of `inp.last` lies in `[0, inp.alphabetSize)`. -/
@[expose] def Input.Valid (inp : Input) : Prop :=
  ∀ c ∈ inp.last, c < inp.alphabetSize

/-- Word-array encoding `[I, σ] ++ L`: `Data.init` places `|L| + 2` at address `0`, `I` at `1`,
`σ` at `2`, and `L[0..|L|)` at `3..|L|+2`. -/
@[expose] def Input.encode (inp : Input) : List ℕ :=
  inp.index :: inp.alphabetSize :: inp.last

@[simp] theorem length_encode (inp : Input) : inp.encode.length = inp.last.length + 2 := by
  simp [Input.encode]

private theorem lfMap_le_length (L : List ℕ) {r : ℕ} (hr : r < L.length) :
    lfMap L r ≤ L.length := by
  have hc : L[r]? = some L[r] := List.getElem?_eq_getElem hr
  rw [lfMap, hc]
  simp only
  have htake : (L.take r).count L[r] ≤ L.count L[r] :=
    (List.take_sublist r L).count_le L[r]
  have hsum := Cslib.ForMathlib.List.countP_lt_add_count_eq_countP_le L L[r]
  exact (Nat.add_le_add_left htake _).trans (hsum.trans_le List.countP_le_length)

/-! ## Register layout (`Fin 16`, `Basis.standard`) -/

namespace Reg

/-- Base address of input last column `L`. -/
abbrev src : Fin 16 := 0
/-- Length `n = |L|`. -/
abbrev len : Fin 16 := 1
/-- Alphabet upper bound `σ`. -/
abbrev sigma : Fin 16 := 2
/-- Starting / current row index `r`. -/
abbrev row : Fin 16 := 3
/-- Base address of cumulative count table `C[0..σ)`. -/
abbrev cBase : Fin 16 := 4
/-- Base address of rank table `P[0..n)`. -/
abbrev pBase : Fin 16 := 5
/-- Base address of output buffer `[buf..buf+n]`. -/
abbrev buf : Fin 16 := 6
/-- Output list header address returned at halt. -/
abbrev out : Fin 16 := 7
/-- Loop index / backward write cursor. -/
private abbrev idx : Fin 16 := 8
/-- Running prefix sum / decoded symbol count. -/
private abbrev acc : Fin 16 := 9
/-- Remaining LF steps. -/
private abbrev rem : Fin 16 := 10
/-- Temporary address register. -/
private abbrev addr : Fin 16 := 11
/-- Current symbol `c = L[r]`. -/
private abbrev sym : Fin 16 := 12
/-- Temporary word register. -/
private abbrev tmp : Fin 16 := 13
/-- Constant `0`. -/
private abbrev zero : Fin 16 := 14
/-- Constant `1`. -/
private abbrev one : Fin 16 := 15

end Reg

open Reg

/-! ## Word-RAM structured code -/

/-- Zero `cBase[0..sigma)` via `Histogram.clearBlock` and load constants `zero = 0`, `one = 1`. -/
private def clearC : Code .standard 16 :=
  Histogram.clearBlock cBase sigma idx addr zero one

/-- One step of the combined rank-table and histogram pass over `L`. -/
private def rankCountBody : Code .standard 16 := ram[
  addr ← src + idx;
  sym ← *addr;
  addr ← cBase + sym;
  tmp ← *addr;
  acc ← pBase + idx;
  *acc ← tmp;
  tmp ← tmp + one;
  *addr ← tmp;
  idx ← idx + one ]

/-- Single pass over `L[0..len)` populating `P[0..len)` at `pBase` and counts at `cBase`. -/
private def scanRankAndCount : Code .standard 16 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx len) rankCountBody)

/-- One step of the exclusive prefix-sum scan over `cBase[0..sigma)`. -/
private def prefixSumBody : Code .standard 16 := ram[
  addr ← cBase + idx;
  tmp ← *addr;
  *addr ← acc;
  acc ← acc + tmp;
  idx ← idx + one ]

/-- Convert symbol counts at `cBase[0..sigma)` in place into `C[b] = L.countP (· < b)`. -/
private def prefixSumC : Code .standard 16 :=
  .seq (ram[ idx ← #0; acc ← #0 ]) (.loop (.lt idx sigma) prefixSumBody)

/-- Build both `C[0..sigma)` at `cBase` and `P[0..len)` at `pBase` in `O(len + sigma)` time. -/
def buildTablesCode : Code .standard 16 :=
  .seq clearC (.seq scanRankAndCount prefixSumC)

/-- One guarded table-driven LF step writing decoded symbols backwards from `buf + len`. -/
private def lfStepBody : Code .standard 16 :=
  .branch (.lt row len)
    (ram[
      addr ← src + row;
      sym ← *addr;
      *idx ← sym;
      idx ← idx - one;
      acc ← acc + one;
      rem ← rem - one;
      addr ← pBase + row;
      tmp ← *addr;
      addr ← cBase + sym;
      row ← *addr;
      row ← tmp + row ])
    (ram[ rem ← #0 ])

/-- Run up to `len` LF steps from `row` using `C` at `cBase` and `P` at `pBase`, storing the
length-prefixed decoded word in `[buf..buf+len]` and leaving its header address in `out`. -/
def lfDecodeCode : Code .standard 16 :=
  .seq
    (ram[
      zero ← #0;
      one ← #1;
      idx ← buf + len;
      acc ← #0;
      rem ← len ])
    (.seq (.loop (.lt zero rem) lfStepBody) (ram[ *idx ← acc; out ← idx ]))

/-- Unpack `Input.encode` (`[I, σ] ++ L` at `Data.init`), allocate `C`, `P`, and `buf` after the
input, build the tables, and run LF decoding. -/
def decodeCode : Code .standard 16 :=
  .seq
    (ram[
      zero ← #0;
      one ← #1;
      tmp ← #2;
      len ← *zero;
      len ← len - tmp;
      row ← *one;
      sigma ← *tmp;
      src ← #3;
      cBase ← src + len;
      pBase ← cBase + sigma;
      buf ← pBase + len ])
    (.seq buildTablesCode lfDecodeCode)

/-- Flat Word-RAM program computing `inverseBwt (inp.last, inp.index)` from `inp.encode`. -/
def decodeProgram : Program .standard 16 :=
  decodeCode.program out

/-! ## Correctness and running time of `buildTablesCode` -/

private def rankCountMem (mem : ℕ → ℕ) (L : List ℕ) (cb σ pb j : ℕ) (a : ℕ) : ℕ :=
  if cb ≤ a ∧ a < cb + σ then (L.take j).count (a - cb)
  else if pb ≤ a ∧ a < pb + j then (L.take (a - pb)).count (L.getD (a - pb) 0)
  else mem a

private theorem rankCountMem_succ (mem : ℕ → ℕ) (L : List ℕ) (cb σ pb j : ℕ)
    (hdisj : cb + σ ≤ pb) (hj : j < L.length) (hc : L[j] < σ) :
    Function.update
      (Function.update (rankCountMem mem L cb σ pb j) (pb + j) ((L.take j).count L[j]))
      (cb + L[j]) ((L.take j).count L[j] + 1) =
    rankCountMem mem L cb σ pb (j + 1) := by
  have htake : L.take (j + 1) = L.take j ++ [L[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  funext a
  by_cases ha_cb : a = cb + L[j]
  · subst a
    rw [Function.update_self]
    have hcond : cb ≤ cb + L[j] ∧ cb + L[j] < cb + σ := by omega
    simp only [rankCountMem, hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left, htake,
      List.count_append, List.count_singleton_self]
  · rw [Function.update_of_ne ha_cb]
    by_cases ha_pb : a = pb + j
    · subst a
      rw [Function.update_self]
      have hnot_cb : ¬(cb ≤ pb + j ∧ pb + j < cb + σ) := by omega
      have hcond_pb : pb ≤ pb + j ∧ pb + j < pb + (j + 1) := by omega
      have hget : L.getD j 0 = L[j] := List.getD_eq_getElem L 0 hj
      simp only [rankCountMem, hnot_cb, ↓reduceIte, hcond_pb, and_self,
        Nat.add_sub_cancel_left, hget]
    · rw [Function.update_of_ne ha_pb]
      simp only [rankCountMem]
      split_ifs with h1 h2 h3
      · have hne : L[j] ≠ a - cb := by omega
        rw [htake, List.count_append, List.count_cons_of_ne hne, List.count_nil, Nat.add_zero]
      · rfl
      · omega
      · omega
      · rfl

private theorem exec_scanRankAndCount {w : ℕ} (x : Data 16) (L : List ℕ)
    (hlen_eq : x.regs len = L.length)
    (hs : Fits w (x.regs src + L.length))
    (hc : Fits w (x.regs cBase + x.regs sigma))
    (hp : Fits w (x.regs pBase + L.length))
    (hdisj_sc : x.regs src + L.length ≤ x.regs cBase)
    (hdisj_cp : x.regs cBase + x.regs sigma ≤ x.regs pBase)
    (hvalid : ∀ c ∈ L, c < x.regs sigma)
    (hinput : ∀ i (hi : i < L.length), x.mem (x.regs src + i) = L[i])
    (hzero : ∀ b < x.regs sigma, x.mem (x.regs cBase + b) = 0)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) :
    ∃ y, ExecWithin w scanRankAndCount x y (11 * L.length + 3) ∧
      y.mem = rankCountMem x.mem L (x.regs cBase) (x.regs sigma) (x.regs pBase) L.length ∧
      (∀ i : Fin 16, i.val ≤ 6 → y.regs i = x.regs i) ∧
      y.regs zero = 0 ∧ y.regs one = 1 := by
  let P (j : ℕ) (y : Data 16) : Prop :=
    y.mem = rankCountMem x.mem L (x.regs cBase) (x.regs sigma) (x.regs pBase) j
  wram_exec * [scanRankAndCount]
  wram_loop_count P limit (x.regs len) cost 9
  · funext a
    by_cases h1 : x.regs cBase ≤ a ∧ a < x.regs cBase + x.regs sigma
    · have ha : x.regs cBase + (a - x.regs cBase) = a := by omega
      have h0 := hzero (a - x.regs cBase) (by omega)
      rw [ha] at h0
      simp only [rankCountMem, h1, and_self, ↓reduceIte, List.take_zero, List.count_nil, h0]
    · have h2 : ¬(x.regs pBase ≤ a ∧ a < x.regs pBase + 0) := by omega
      simp only [rankCountMem, h1, h2, ↓reduceIte]
  · intro j hlt v m hj_eq hm
    have hj : j < L.length := by omega
    have hsym_lt : L[j] < x.regs sigma := hvalid _ (List.getElem_mem hj)
    have hread_L : m (x.regs src + j) = L[j] := by
      rw [hm]
      have hnc : ¬(x.regs cBase ≤ x.regs src + j ∧
          x.regs src + j < x.regs cBase + x.regs sigma) := by omega
      have hnp : ¬(x.regs pBase ≤ x.regs src + j ∧ x.regs src + j < x.regs pBase + j) := by omega
      simp only [rankCountMem, hnc, hnp, ↓reduceIte]
      exact hinput _ hj
    have hread_C : m (x.regs cBase + L[j]) = (L.take j).count L[j] := by
      rw [hm]
      have hc_in : x.regs cBase ≤ x.regs cBase + L[j] ∧
          x.regs cBase + L[j] < x.regs cBase + x.regs sigma := by omega
      simp only [rankCountMem, hc_in, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hcnt_le : (L.take j).count L[j] ≤ j := by
      have h1 := List.count_le_length (a := L[j]) (l := L.take j)
      have h2 := List.length_take_le j L
      omega
    wram_exec * [rankCountBody, ho, hj_eq, hread_L, hread_C]
    refine ⟨by wram_simp, ?_⟩
    wram_simp
    rw [hm, rankCountMem_succ _ _ _ _ _ _ hdisj_cp hj hsym_lt]
  · intro v m _ hm
    rw [hlen_eq] at hm
    exact ⟨by wram_simp [hlen_eq]; omega, hm,
      fun i hi => by fin_cases i <;> norm_num at hi <;> wram_simp,
      by wram_simp [hz], by wram_simp [ho]⟩

private def cTableMem (mem : ℕ → ℕ) (L : List ℕ) (cb j : ℕ) : ℕ → ℕ :=
  writeWords mem cb (fun i : Fin j => L.countP (· < i.val))

private theorem cTableMem_succ (mem : ℕ → ℕ) (L : List ℕ) (cb j : ℕ) :
    Function.update (cTableMem mem L cb j) (cb + j) (L.countP (· < j)) =
      cTableMem mem L cb (j + 1) := rfl

private theorem exec_prefixSumC {w : ℕ} (x : Data 16) (L : List ℕ)
    (hc : Fits w (x.regs cBase + x.regs sigma))
    (hn : Fits w L.length)
    (hcnt : ∀ b < x.regs sigma, x.mem (x.regs cBase + b) = L.count b)
    (ho : x.regs one = 1) :
    ∃ y, ExecWithin w prefixSumC x y (7 * x.regs sigma + 4) ∧
      y.mem = cTableMem x.mem L (x.regs cBase) (x.regs sigma) ∧
      (∀ i : Fin 16, i.val ≤ 6 → y.regs i = x.regs i) := by
  let P (j : ℕ) (y : Data 16) : Prop :=
    y.regs acc = L.countP (· < j) ∧ y.mem = cTableMem x.mem L (x.regs cBase) j
  wram_exec * [prefixSumC]
  wram_loop_count P limit (x.regs sigma) cost 5
  · exact ⟨by simp, rfl⟩
  · intro j hlt v m hj_eq ⟨hacc, hm⟩
    have hread : m (x.regs cBase + j) = L.count j := by
      rw [hm, cTableMem, writeWords_of_not_owns (by simp [Block.Owns])]
      exact hcnt _ hlt
    have hsum : L.countP (· < j) + L.count j = L.countP (· < j + 1) := by
      rw [Cslib.ForMathlib.List.countP_lt_add_count_eq_countP_le]
      refine List.countP_congr fun x _ => ?_
      simp only [decide_eq_true_eq]
      omega
    have hsum_le : L.countP (· < j + 1) ≤ L.length := List.countP_le_length
    wram_exec * [prefixSumBody, ho, hj_eq, hacc, hread]
    refine ⟨by wram_simp, by wram_simp [hsum], ?_⟩
    wram_simp
    rw [hm, cTableMem_succ]
  · intro v m _ ⟨_, hm⟩
    exact ⟨by omega, hm, fun i hi => by fin_cases i <;> norm_num at hi <;> wram_simp⟩

/-- `buildTablesCode` builds `C[0..sigma)` at `cBase` and `rankTable L` at `pBase` within
`11 * sigma + 11 * |L| + 13` instructions, preserving all other memory cells and the parameter
registers `0..6`. -/
theorem buildTablesCode_exec {w : ℕ} (x : Data 16) (L : List ℕ)
    (h1 : Fits w 1)
    (hlen_eq : x.regs len = L.length)
    (hs : Fits w (x.regs src + L.length))
    (hc : Fits w (x.regs cBase + x.regs sigma))
    (hp : Fits w (x.regs pBase + L.length))
    (hdisj_sc : x.regs src + L.length ≤ x.regs cBase)
    (hdisj_cp : x.regs cBase + x.regs sigma ≤ x.regs pBase)
    (hvalid : ∀ c ∈ L, c < x.regs sigma)
    (hinput : ∀ i (hi : i < L.length), x.mem (x.regs src + i) = L[i]) :
    ∃ y, ExecWithin w buildTablesCode x y (11 * x.regs sigma + 11 * L.length + 13) ∧
      (∀ b < x.regs sigma, y.mem (x.regs cBase + b) = L.countP (· < b)) ∧
      Block.HoldsList (x.regs pBase) (rankTable L) y.mem ∧
      (∀ a, ¬(x.regs cBase ≤ a ∧ a < x.regs cBase + x.regs sigma) →
        ¬(x.regs pBase ≤ a ∧ a < x.regs pBase + L.length) → y.mem a = x.mem a) ∧
      (∀ i : Fin 16, i.val ≤ 6 → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  unfold buildTablesCode clearC
  wram_call (Histogram.exec_clearBlock cBase sigma idx addr zero one (by decide) x h1 hc) framed
    with v₁ m₁ ⟨hm₁, -, hz₁, ho₁⟩
  have hin₁ : ∀ i (hi : i < L.length), m₁ (x.regs src + i) = L[i] := fun i hi => by
    rw [hm₁, Cslib.WordRAM.clear, ite_eq_right (by omega)]; exact hinput i hi
  have hzero₁ : ∀ b < x.regs sigma, m₁ (x.regs cBase + b) = 0 := fun b hb => by
    rw [hm₁, Cslib.WordRAM.clear, ite_eq_left (by omega)]
  wram_call (exec_scanRankAndCount _ L ..) framed
    [hlen_eq, hs, hc, hp, hdisj_sc, hdisj_cp, hvalid, hin₁, hzero₁, hz₁, ho₁, implies_true]
    with v₂ m₂ ⟨hm₂, -⟩
  have hcnt₂ : ∀ b < x.regs sigma, m₂ (x.regs cBase + b) = L.count b := fun b hb => by
    rw [hm₂, rankCountMem, ite_eq_left (by omega)]; simp [List.take_length]
  wram_call (exec_prefixSumC _ L ..) framed [hc, hcnt₂, ho₁]
    with v₃ m₃ ⟨hm₃, -⟩
  refine ⟨by omega, ?_, ?_, ?_,
    fun i hi => by fin_cases i <;> norm_num at hi <;> wram_simp⟩
  · intro b hb
    rw [hm₃, cTableMem]
    exact writeWords_add_fin _ _ _ ⟨b, hb⟩
  · intro ⟨i, hi_rt⟩
    have hi : i < L.length := by simpa only [length_rankTable] using hi_rt
    change m₃ (x.regs pBase + i) = (rankTable L)[i]
    rw [getElem_rankTable L hi, hm₃, cTableMem,
      writeWords_of_not_owns (by simp only [Block.Owns]; omega),
      hm₂, rankCountMem, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, List.getD_eq_getElem L 0 hi]
  · intro a hnc hnp
    rw [hm₃, cTableMem, writeWords_of_not_owns (by simp only [Block.Owns]; exact hnc)]
    wram_simp [hm₂, rankCountMem, hnc, hnp, hm₁, Cslib.WordRAM.clear]

/-! ## Correctness and running time of `lfDecodeCode` -/

private theorem while_lfStepBody_spec {w : ℕ} (L : List ℕ) (σ : ℕ)
    (hvalid : ∀ c ∈ L, c < σ)
    (k : ℕ) :
    ∀ (x : Data 16) (accList : List ℕ),
      Fits w (x.regs buf + L.length) →
      Fits w (x.regs src + L.length) →
      Fits w (x.regs cBase + σ) →
      Fits w (x.regs pBase + L.length) →
      Fits w (x.regs row) →
      x.regs src + L.length ≤ x.regs buf →
      x.regs cBase + σ ≤ x.regs buf →
      x.regs pBase + L.length ≤ x.regs buf →
      x.regs zero = 0 →
      x.regs one = 1 →
      x.regs len = L.length →
      x.regs rem = k →
      x.regs acc = accList.length →
      accList.length + k = L.length →
      x.regs idx = x.regs buf + k →
      (∀ i (hi : i < L.length), x.mem (x.regs src + i) = L[i]) →
      (∀ b < σ, x.mem (x.regs cBase + b) = L.countP (· < b)) →
      (∀ i (hi : i < L.length), x.mem (x.regs pBase + i) = (L.take i).count L[i]) →
      Block.HoldsList (x.regs buf + k + 1) accList x.mem →
      ∃ y, ExecWithin w (.loop (.lt zero rem) lfStepBody) x y (14 * k + 2) ∧
        y.regs acc = (lfDecode L k (x.regs row) accList).length ∧
        x.regs buf ≤ y.regs idx ∧
        y.regs idx + (lfDecode L k (x.regs row) accList).length = x.regs buf + L.length ∧
        Block.HoldsList (y.regs idx + 1) (lfDecode L k (x.regs row) accList) y.mem ∧
        Fits w (y.regs row) := by
  induction k with
  | zero =>
    intro x accList _ _ _ _ hrow _ _ _ hz _ _ hrem hacc hsum hidx _ _ _ hhold
    have hstop : ¬(Cond.lt zero rem).Holds x := by simp only [Cond.holds_lt, hz, hrem]; omega
    simp only [lfDecode]
    exact ⟨x, ExecWithin.loop_exit hstop, hacc, by omega, by omega, hidx ▸ hhold, hrow⟩
  | succ k' ih =>
    intro x accList hf_buf hf_src hf_cb hf_pb hrow hd_sb hd_cb hd_pb hz ho hlen hrem hacc hsum hidx
      hL hC hP hhold
    have hc : (Cond.lt zero rem).Holds x := by simp only [Cond.holds_lt, hz, hrem]; omega
    refine WP.exists_execWithin (WP.loop_iter hc ?_)
    unfold lfStepBody
    by_cases hlt : x.regs row < L.length
    · have hsym_lt : L[x.regs row] < σ := hvalid _ (List.getElem_mem hlt)
      have hread_L : x.mem (x.regs src + x.regs row) = L[x.regs row] := hL (x.regs row) hlt
      have hread_P : x.mem (x.regs pBase + x.regs row) =
          (L.take (x.regs row)).count L[x.regs row] := hP (x.regs row) hlt
      have hread_C : x.mem (x.regs cBase + L[x.regs row]) = L.countP (· < L[x.regs row]) :=
        hC _ hsym_lt
      have hlf_eq : (L.take (x.regs row)).count L[x.regs row] + L.countP (· < L[x.regs row]) =
          lfMap L (x.regs row) := by
        rw [lfMap, List.getElem?_eq_getElem hlt, Nat.add_comm]
      have hlf_le : lfMap L (x.regs row) ≤ L.length := lfMap_le_length L hlt
      wram_exec * [hlen, hlt, ho, hread_L, hread_P, hread_C, hlf_eq]
      have hhold₁ : Block.HoldsList (x.regs buf + k' + 1) (L[x.regs row] :: accList)
          (Function.update x.mem (x.regs buf + (k' + 1)) L[x.regs row]) := by
        have hidx' : x.regs buf + k' + 1 = x.regs buf + (k' + 1) := by omega
        rw [hidx']
        exact Block.holdsList_cons_iff.mpr ⟨Function.update_self _ _ _,
          hhold.frame fun a ha _ => Function.update_of_ne (by omega) _ _⟩
      have hL₁ : ∀ i (hi : i < L.length),
          Function.update x.mem (x.regs buf + (k' + 1)) L[x.regs row] (x.regs src + i) = L[i] :=
        fun i hi => (Function.update_of_ne (by omega) _ _).trans (hL i hi)
      have hC₁ : ∀ b < σ,
          Function.update x.mem (x.regs buf + (k' + 1)) L[x.regs row] (x.regs cBase + b) =
            L.countP (· < b) := fun b hb =>
        (Function.update_of_ne (by omega) _ _).trans (hC b hb)
      have hP₁ : ∀ i (hi : i < L.length),
          Function.update x.mem (x.regs buf + (k' + 1)) L[x.regs row] (x.regs pBase + i) =
            (L.take i).count L[i] := fun i hi =>
        (Function.update_of_ne (by omega) _ _).trans (hP i hi)
      wram_call (ih _ (L[x.regs row] :: accList) ..)
        [hf_buf, hf_src, hf_cb, hf_pb, hd_sb, hd_cb, hd_pb, hz, ho, hlen, hrem, hacc, hsum, hidx,
          hL₁, hC₁, hP₁, hhold₁, List.length_cons]
        with y ⟨hy_acc, hy_le, hy_sum, hy_hold, hy_row⟩
      wram_simp at hy_acc hy_le hy_sum hy_hold
      have hdec : lfDecode L (k' + 1) (x.regs row) accList =
          lfDecode L k' (lfMap L (x.regs row)) (L[x.regs row] :: accList) := by
        rw [lfDecode, List.getElem?_eq_getElem hlt]
      rw [← hdec] at hy_acc hy_sum hy_hold
      exact ⟨by omega, hy_acc, hy_le, hy_sum, hy_hold, hy_row⟩
    · wram_exec * [hlen, hlt]
      refine WP.loop_exit (by simp +decide [Cond.holds_lt, hz]) ?_
      have hdec : lfDecode L (k' + 1) (x.regs row) accList = accList := by
        rw [lfDecode, List.getElem?_eq_none (by omega)]
      simp only [hdec]
      exact ⟨by omega, by wram_simp [hacc], by wram_simp; omega, by wram_simp; omega,
        by wram_simp [hidx, hhold], by wram_simp [hrow]⟩

/-- `lfDecodeCode` computes `inverseBwt (L, row)` as a length-prefixed array inside `[buf..buf+|L|]`
within `14 * |L| + 9` instructions, preserving `Fits w (y.regs row)` when `Fits w (x.regs row)`. -/
theorem lfDecodeCode_exec {w : ℕ} (x : Data 16) (L : List ℕ) (σ : ℕ)
    (h1 : Fits w 1)
    (hvalid : ∀ c ∈ L, c < σ)
    (hlen_eq : x.regs len = L.length)
    (hf_buf : Fits w (x.regs buf + L.length))
    (hf_src : Fits w (x.regs src + L.length))
    (hf_cb : Fits w (x.regs cBase + σ))
    (hf_pb : Fits w (x.regs pBase + L.length))
    (hrow : Fits w (x.regs row))
    (hd_sb : x.regs src + L.length ≤ x.regs buf)
    (hd_cb : x.regs cBase + σ ≤ x.regs buf)
    (hd_pb : x.regs pBase + L.length ≤ x.regs buf)
    (hL : ∀ i (hi : i < L.length), x.mem (x.regs src + i) = L[i])
    (hC : ∀ b < σ, x.mem (x.regs cBase + b) = L.countP (· < b))
    (hP : ∀ i (hi : i < L.length), x.mem (x.regs pBase + i) = (L.take i).count L[i]) :
    ∃ y, ExecWithin w lfDecodeCode x y (14 * L.length + 9) ∧
      outputList y.mem (y.regs out) = inverseBwt (L, x.regs row) ∧
      x.regs buf ≤ y.regs out ∧
      y.regs out + (inverseBwt (L, x.regs row)).length = x.regs buf + L.length ∧
      Fits w (y.regs row) := by
  unfold lfDecodeCode
  wram_exec * [hlen_eq]
  wram_call (while_lfStepBody_spec L σ hvalid L.length _ [] ..)
    [hf_buf, hf_src, hf_cb, hf_pb, hrow, hd_sb, hd_cb, hd_pb, hlen_eq, hL, hC, hP,
      Block.holdsList_nil, List.length_nil, Nat.zero_add]
    with y₁ ⟨hy₁_acc, hy₁_le, hy₁_sum, hy₁_hold, hy₁_row⟩
  wram_simp at hy₁_acc hy₁_le hy₁_sum hy₁_hold
  wram_exec *
  refine ⟨?_, by wram_simp [hy₁_le], by wram_simp [inverseBwt, hy₁_sum], by wram_simp [hy₁_row]⟩
  wram_simp [inverseBwt, outputList_eq_iff]
  exact ⟨Function.update_self _ _ _,
    hy₁_hold.frame fun a ha _ => Function.update_of_ne (by omega) _ _⟩

/-! ## End-to-end Word-RAM BWT decoder -/

/-- `decodeCode` inverts `inp = ⟨L, I, σ⟩` from `Data.init inp.encode` within
`25 * |L| + 11 * σ + 33` instructions at any width with `Fits w (3 * |L| + σ + 4)` and
`Fits w inp.index` (equivalently `InputFits w inp.encode` under `inp.Valid`), preserving
`Data.Bounded w`. -/
theorem decodeCode_exec (inp : Input) (w : ℕ)
    (hvalid : inp.Valid)
    (hw : Fits w (3 * inp.last.length + inp.alphabetSize + 4))
    (hidx : Fits w inp.index) :
    ∃ y, ExecWithin w decodeCode (.init inp.encode) y
        (25 * inp.last.length + 11 * inp.alphabetSize + 33) ∧
      y.Bounded w ∧
      outputList y.mem (y.regs out) = inverseBwt (inp.last, inp.index) ∧
      Fits w (y.regs out + (inverseBwt (inp.last, inp.index)).length) := by
  suffices h : ∃ y, ExecWithin w decodeCode (.init inp.encode) y
        (25 * inp.last.length + 11 * inp.alphabetSize + 33) ∧
      outputList y.mem (y.regs out) = inverseBwt (inp.last, inp.index) ∧
      Fits w (y.regs out + (inverseBwt (inp.last, inp.index)).length) by
    obtain ⟨y, hexec, hout, hfits⟩ := h
    have hif : InputFits w inp.encode := by
      refine ⟨?_, fun c hc => ?_⟩
      · rw [length_encode]
        fits
      · simp only [Input.encode, List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact hidx
        · fits
        · have := hvalid c hc
          fits
    exact ⟨y, hexec, hexec.bounded (Data.Bounded.init hif), hout, hfits⟩
  have hm0 : (Data.init inp.encode : Data 16).mem 0 = inp.last.length + 2 := rfl
  have hm1 : (Data.init inp.encode : Data 16).mem 1 = inp.index := by simp [Input.encode]
  have hm2 : (Data.init inp.encode : Data 16).mem 2 = inp.alphabetSize := by simp [Input.encode]
  have hL_init : ∀ i (hi : i < inp.last.length),
      (Data.init inp.encode : Data 16).mem (3 + i) = inp.last[i] := fun i hi => by
    have haddr : 3 + i = (i + 2) + 1 := by omega
    rw [haddr, Data.init_mem_succ]
    simpa only [Input.encode, List.getD_cons_succ] using List.getD_eq_getElem inp.last 0 hi
  dsimp only [Input.Valid] at hvalid
  unfold decodeCode
  wram_exec * [hm0, hm1, hm2]
  wram_call (buildTablesCode_exec _ inp.last ..) framed
    [hvalid, hL_init, implies_true, hw]
    with v₂ m₂ ⟨hC₂, hP₂, hpres₂, -⟩
  have hL₂ : ∀ i (hi : i < inp.last.length), m₂ (3 + i) = inp.last[i] := fun i hi =>
    (hpres₂ (3 + i) (by omega) (by omega)).trans (hL_init i hi)
  have hP₂' : ∀ i (hi : i < inp.last.length),
      m₂ (3 + inp.last.length + inp.alphabetSize + i) = (inp.last.take i).count inp.last[i] := by
    intro i hi
    rw [← getElem_rankTable inp.last hi]
    exact hP₂.get i (by rwa [length_rankTable])
  wram_call (lfDecodeCode_exec _ inp.last inp.alphabetSize ..)
    [hvalid, hL₂, hC₂, hP₂', hw, hidx]
    with y ⟨hout, _, hy_end, -⟩
  wram_simp at hout hy_end
  refine ⟨by omega, hout, ?_⟩
  rw [hy_end]
  fits

/-- `decodeProgram` computes `inverseBwt (inp.last, inp.index)` in `25 * |L| + 11 * σ + 34`
instructions at every fitting width with `inp.Valid`, `Fits w (3 * |L| + σ + 4)`, and
`InputFits w inp.encode` (the `ComputesListInTime` input-fit hypothesis, which bounds an arbitrary
encoded starting row `I`). -/
theorem decodeProgram_computesListInTime :
    decodeProgram.ComputesListInTime
      (fun _ (inp : Input) => inp.encode)
      (fun inp _ => 25 * inp.last.length + 11 * inp.alphabetSize + 34)
      (fun inp w => inp.Valid ∧ Fits w (3 * inp.last.length + inp.alphabetSize + 4))
      (fun inp => inverseBwt (inp.last, inp.index)) :=
  decodeCode.computesListInTime_program out fun inp w ⟨hvalid, hw⟩ hif =>
    let ⟨y, hexec, _, hout, hfits⟩ :=
      decodeCode_exec inp w hvalid hw (hif.2 inp.index (by simp [Input.encode]))
    ⟨y, hexec, hout, hfits⟩

/-- On `bwt u` over an integer alphabet `< σ`, `decodeProgram` recovers `u` within
`25 * |u| + 11 * σ + 34` instructions at any word width `w` with `Fits w (3 * |u| + σ + 4)`. -/
theorem decodeProgram_bwt (u : List ℕ) (σ w : ℕ)
    (hu : ∀ c ∈ u, c < σ)
    (hw : Fits w (3 * u.length + σ + 4)) :
    ∃ t, ExecutesList w decodeProgram (.init (Input.mk (bwtLast u) (bwtIndex u) σ).encode) u t ∧
      t ≤ 25 * u.length + 11 * σ + 34 := by
  let inp : Input := ⟨bwtLast u, bwtIndex u, σ⟩
  have hvalid : inp.Valid := fun c hc => hu c ((bwtLast_perm u).subset hc)
  have hlen_last : (bwtLast u).length = u.length := length_bwtLast u
  have hw_inp : Fits w (3 * inp.last.length + inp.alphabetSize + 4) := by
    dsimp only [inp]
    rwa [hlen_last]
  have hidx_le : bwtIndex u ≤ u.length := by
    rcases eq_or_ne u [] with rfl | hne
    · have hlt := bwtIndex_lt_length ([] : List ℕ)
      rw [bwtMatrix_nil, List.length_singleton] at hlt
      omega
    · have hlt := bwtIndex_lt_length u
      rw [length_bwtMatrix hne] at hlt
      omega
  have hfits : InputFits w inp.encode := by
    refine ⟨by dsimp only [inp]; rw [length_encode, hlen_last]; fits, ?_⟩
    intro x hx
    simp only [Input.encode, inp, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · fits
    · fits
    · have : x < σ := hvalid x hx
      fits
  obtain ⟨t, hexec, ht⟩ := decodeProgram_computesListInTime inp w ⟨hvalid, hw_inp⟩ hfits
  have hinv : inverseBwt (bwtLast u, bwtIndex u) = u := by
    simpa only [← fst_bwt, ← snd_bwt, Prod.eta] using inverseBwt_bwt u
  dsimp only [inp] at hexec ht
  rw [hinv] at hexec
  rw [hlen_last] at ht
  exact ⟨t, hexec, ht⟩

end Cslib.Algorithms.WordRAM.BurrowsWheeler
