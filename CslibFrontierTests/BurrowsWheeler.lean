/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
import CslibFrontier.Algorithms.Lean.BurrowsWheeler.BackwardSearch
import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Decode
import CslibFrontier.Algorithms.WordRAM.BurrowsWheeler
import Mathlib.Data.Char
meta import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
meta import CslibFrontier.Algorithms.Lean.BurrowsWheeler.BackwardSearch
meta import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Decode
meta import CslibFrontier.Algorithms.WordRAM.BurrowsWheeler
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval
meta import Mathlib.Data.Char

/-!
# Burrows–Wheeler Transform Tests

Executable `#guard` checks and non-vacuity instantiations for
`Cslib.Algorithms.Lean.BurrowsWheeler` (`Basic.lean`, `Decode.lean`, and `BackwardSearch.lean`) and
the linear-time Word-RAM decoder `Cslib.Algorithms.WordRAM.BurrowsWheeler`.
-/

set_option linter.privateModule false

namespace Cslib.Algorithms.Lean.BurrowsWheeler.Tests

open Cslib.Algorithms.Lean.BurrowsWheeler
open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.BurrowsWheeler

set_option linter.hashCommand false

/-! ## The running example of [BurrowsWheeler1994], Section 2 -/

-- Algorithm C on `S = abraca`: `L = caraab`, `I = 1`.
#guard bwt "abraca".toList = ("caraab".toList, 1)
-- Step D1: `F = aaabcr`.
#guard bwtFirst "abraca".toList = "aaabcr".toList
-- Step D2: `T = (4 0 5 1 2 3)`.
#guard (List.range 6).map (lfMap "caraab".toList) = [4, 0, 5, 1, 2, 3]
-- Section 4.2: the rank array `P` for `L = caraab`.
#guard rankTable "caraab".toList = [0, 0, 0, 1, 2, 0]
#guard inverseBwt ("caraab".toList, 1) = "abraca".toList
#guard inverseBwtTable "caraab".toList 1 (fun c => "caraab".toList.countP (· < c))
    (rankTable "caraab".toList) = "abraca".toList

/-! ## Further examples -/

#guard bwt "banana".toList = ("nnbaaa".toList, 3)
#guard inverseBwt ("nnbaaa".toList, 3) = "banana".toList
-- A periodic word, `(can)^2` (the remark after step D3).
#guard bwt "cancan".toList = ("ccnnaa".toList, 2)
#guard inverseBwtTable "ccnnaa".toList 2 (fun c => "ccnnaa".toList.countP (· < c))
    (rankTable "ccnnaa".toList) = "cancan".toList
-- The LF orbit of `I = 2` for `cancan` repeats with period 3: `[2, 4, 0, 2, 4, 0]`.
#guard (List.range 6).map (fun i => (lfMap "ccnnaa".toList)^[i] 2) = [2, 4, 0, 2, 4, 0]

/-! ## Edge cases -/

#guard bwt ([] : List Char) = ([], 0)
#guard inverseBwt (([] : List Char), 0) = []
#guard bwt "x".toList = ("x".toList, 0)
#guard bwt "aaaa".toList = ("aaaa".toList, 0)
#guard inverseBwt ("aaaa".toList, 0) = "aaaa".toList
-- Without the index, the transform is not injective: `ab` and `ba` share `L`.
#guard bwtLast "ab".toList = bwtLast "ba".toList
#guard bwt "ab".toList ≠ bwt "ba".toList
-- Natural-number alphabets: rotations share `L` and are told apart by the index.
#guard bwt [3, 1, 2] = ([3, 1, 2], 2)
#guard bwt [2, 3, 1] = ([3, 1, 2], 1)
#guard inverseBwt ([3, 1, 2], 2) = [3, 1, 2]
#guard inverseBwt ([3, 1, 2], 1) = [2, 3, 1]

/-! ## Word-RAM execution and running-time checks -/

private meta def evalDecode (w : ℕ) (inp : Input) : Option (List ℕ × ℕ) :=
  (decodeCode.eval w (2 * inp.last.length + inp.alphabetSize + 4)
    (Data.init inp.encode)).map fun (y, steps) =>
      (outputList y.mem (y.regs Reg.out), steps)

-- "abraca" as `[0, 1, 3, 0, 2, 0]` over `σ = 4`: `bwt` is `([2, 0, 3, 0, 0, 1], 1)`.
-- At width 5 (`2^5 = 32 > 3 * 6 + 4 + 4 = 26`).
#guard match evalDecode 5 ⟨[2, 0, 3, 0, 0, 1], 1, 4⟩ with
  | some (dec, steps) => dec == [0, 1, 3, 0, 2, 0] && steps ≤ 25 * 6 + 11 * 4 + 33
  | none => false

-- Periodic word "cancan" as `[1, 0, 2, 1, 0, 2]` over `σ = 3`: `bwt` is `([1, 1, 2, 2, 0, 0], 2)`.
#guard match evalDecode 5 ⟨[1, 1, 2, 2, 0, 0], 2, 3⟩ with
  | some (dec, steps) => dec == [1, 0, 2, 1, 0, 2] && steps ≤ 25 * 6 + 11 * 3 + 33
  | none => false

-- Single-symbol alphabet `σ = 1` on a constant word `[0, 0, 0, 0]`.
#guard match evalDecode 5 ⟨[0, 0, 0, 0], 0, 1⟩ with
  | some (dec, steps) => dec == [0, 0, 0, 0] && steps ≤ 25 * 4 + 11 * 1 + 33
  | none => false

-- Out-of-range starting row stops early cleanly (`inverseBwt ([2, 0, 1], 9) = []`).
#guard match evalDecode 5 ⟨[2, 0, 1], 9, 3⟩ with
  | some (dec, steps) => dec == [] && steps ≤ 25 * 3 + 11 * 3 + 33
  | none => false

-- Empty word at minimal valid width `w = 3` (`3 * 0 + 0 + 4 = 4 < 8`).
#guard match evalDecode 3 ⟨[], 0, 0⟩ with
  | some (dec, steps) => dec == [] && steps ≤ 33
  | none => false

/-! ## Non-vacuity of the main theorems -/

example : inverseBwt (bwt [2, 7, 1, 8, 2, 8]) = [2, 7, 1, 8, 2, 8] := inverseBwt_bwt _

example : bwt [1, 2] ≠ bwt [2, 1] := fun h => by
  have := bwt_injective h
  simp at this

example :
    inverseBwtTable (bwtLast [3, 1, 4, 1, 5, 9, 2, 6]) (bwtIndex [3, 1, 4, 1, 5, 9, 2, 6])
      (fun c => (bwtLast [3, 1, 4, 1, 5, 9, 2, 6]).countP (· < c))
      (rankTable (bwtLast [3, 1, 4, 1, 5, 9, 2, 6])) = [3, 1, 4, 1, 5, 9, 2, 6] :=
  inverseBwtTable_bwt _ fun _ _ => rfl

example : bwtFirst [3, 1, 2] = (bwtLast [3, 1, 2]).mergeSort (· ≤ ·) :=
  bwtFirst_eq_mergeSort_bwtLast _

example :
    ((List.range (bwtMatrix "cancan".toList).length).map (lfMap (bwtLast "cancan".toList))).Perm
      (List.range (bwtMatrix "cancan".toList).length) :=
  map_lfMap_range_perm _

example : ∃ t, ExecutesList 6 decodeProgram
    (.init (Input.mk (bwtLast [3, 1, 4, 1, 5, 9, 2, 6])
      (bwtIndex [3, 1, 4, 1, 5, 9, 2, 6]) 10).encode)
    [3, 1, 4, 1, 5, 9, 2, 6] t ∧ t ≤ 25 * 8 + 11 * 10 + 34 :=
  decodeProgram_bwt [3, 1, 4, 1, 5, 9, 2, 6] 10 6 (by decide) (by decide)

example : ∃ y, ExecWithin 3 decodeCode (.init (Input.mk [] 7 0).encode) y 33 ∧
    y.Bounded 3 ∧ outputList y.mem (y.regs Reg.out) = [] := by
  obtain ⟨y, hexec, hbnd, hout, -⟩ :=
    decodeCode_exec ⟨[], 7, 0⟩ 3 (by simp [Input.Valid]) (by decide) (by decide)
  exact ⟨y, hexec, hbnd, hout⟩

-- Boundary check: `inp.Valid` and `Fits 3 (3 * 0 + 0 + 4)` hold, while `inp.index = 8` overflows.
example : (Input.mk [] 8 0).Valid ∧ Fits 3 (3 * 0 + 0 + 4) ∧ ¬ Fits 3 (Input.mk [] 8 0).index := by
  refine ⟨by simp [Input.Valid], by decide, by decide⟩

example :
    let x₀ : Data 16 := ((⟨fun _ => 0, fun _ => 0⟩ : Data 16).set Reg.row 7).set Reg.buf 3
    ∃ y, ExecWithin 3 lfDecodeCode x₀ y 9 ∧
      outputList y.mem (y.regs Reg.out) = [] ∧ Fits 3 (y.regs Reg.row) := by
  intro x₀
  obtain ⟨y, hexec, hout, -, -, hrow⟩ := lfDecodeCode_exec (w := 3) x₀ [] 0
    (by decide) (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
  exact ⟨y, hexec, hout, hrow⟩

/-! ## FM-index backward search and suffix-array correspondence -/

-- Two overlapping matches of `ana` in `banana`.
#guard SuffixArray.suffixArray (terminate "banana".toList) = [6, 5, 3, 1, 0, 4, 2]
#guard bwtLast (terminate "banana".toList) =
  [('a' : WithBot Char), 'n', 'n', 'b', ⊥, 'a', 'a']
#guard fmBackwardSearch (bwtLast (terminate "banana".toList)) "ana".toList = (2, 4)
#guard fmCount (bwtLast (terminate "banana".toList)) "ana".toList = 2
#guard SuffixArray.search (terminate "banana".toList)
    (SuffixArray.suffixArray (terminate "banana".toList))
    ("ana".toList.map ((↑) : Char → WithBot Char)) = (2, 4)
#guard SuffixArray.occurrences "banana".toList
    (SuffixArray.suffixArray "banana".toList) "ana".toList = [3, 1]

-- No wraparound match for `ab` in `ba`, contrasted with sentinel-free rotations.
#guard fmBackwardSearch (bwtLast (terminate "ba".toList)) "ab".toList = (2, 2)
#guard fmCount (bwtLast (terminate "ba".toList)) "ab".toList = 0
#guard "ab".toList ∈ bwtMatrix "ba".toList

-- Empty text `[] : List Char`.
#guard fmBackwardSearch (bwtLast (terminate ([] : List Char))) [] = (0, 1)
#guard fmCount (bwtLast (terminate ([] : List Char))) [] = 1
#guard fmBackwardSearch (bwtLast (terminate ([] : List Char))) "a".toList = (1, 1)
#guard fmCount (bwtLast (terminate ([] : List Char))) "a".toList = 0

-- Empty pattern matches all `n + 1` positions of `terminate w`.
#guard fmBackwardSearch (bwtLast (terminate "banana".toList)) [] = (0, 7)
#guard fmCount (bwtLast (terminate "banana".toList)) [] = 7
#guard SuffixArray.search (terminate "banana".toList)
    (SuffixArray.suffixArray (terminate "banana".toList)) [] = (0, 7)

-- Absent/overlong patterns (including exact endpoint agreement with `SuffixArray.search`) and
-- repeated-character overlapping matches (`aa` in `aaaa`).
#guard fmBackwardSearch (bwtLast (terminate "ba".toList)) "ab".toList =
  SuffixArray.search (terminate "ba".toList) (SuffixArray.suffixArray (terminate "ba".toList))
    ("ab".toList.map ((↑) : Char → WithBot Char))
#guard fmBackwardSearch (bwtLast (terminate "banana".toList)) "nab".toList =
  SuffixArray.search (terminate "banana".toList)
    (SuffixArray.suffixArray (terminate "banana".toList))
    ("nab".toList.map ((↑) : Char → WithBot Char))
#guard fmBackwardSearch (bwtLast (terminate "banana".toList)) "bananana".toList =
  SuffixArray.search (terminate "banana".toList)
    (SuffixArray.suffixArray (terminate "banana".toList))
    ("bananana".toList.map ((↑) : Char → WithBot Char))
#guard fmCount (bwtLast (terminate "banana".toList)) "nab".toList = 0
#guard fmCount (bwtLast (terminate "banana".toList)) "bananana".toList = 0
#guard fmCount (bwtLast (terminate "aaaa".toList)) "aa".toList = 3

-- Truncated `Occ` oracle returning a sentinel beyond `L.length` still computes `(2, 4)`.
private meta def truncatedOcc (L : List (WithBot Char)) (c : WithBot Char) (i : ℕ) : ℕ :=
  if i ≤ L.length then occ L c i else 999

#guard backwardSearchWith (countLt (bwtLast (terminate "banana".toList)))
    (truncatedOcc (bwtLast (terminate "banana".toList))) 7
    ("ana".toList.map ((↑) : Char → WithBot Char)) = (2, 4)

-- `FreeM` / `SumQuery` oracle evaluation and separate `Occ` vs `C` query accounting.
private meta def bananaOracle :
    {ι : Type} →
      Cslib.Query.SumQuery (Cslib.Query.OccQuery (WithBot Char))
        (Cslib.Query.CQuery (WithBot Char)) ι → ι :=
  let L := bwtLast (terminate "banana".toList)
  Cslib.Query.SumQuery.combine (Cslib.Query.OccQuery.oracleOf (occ L))
    (Cslib.Query.CQuery.oracleOf (countLt L))

#guard (Cslib.Query.backwardSearchQuery 7
    ("ana".toList.map ((↑) : Char → WithBot Char))).eval bananaOracle = (2, 4)
#guard Cslib.Query.SumQuery.countInl bananaOracle
    (Cslib.Query.backwardSearchQuery 7 ("ana".toList.map ((↑) : Char → WithBot Char))) = 6
#guard Cslib.Query.SumQuery.countInr bananaOracle
    (Cslib.Query.backwardSearchQuery 7 ("ana".toList.map ((↑) : Char → WithBot Char))) = 3
#guard (Cslib.Query.backwardSearchQuery 7
    ("ana".toList.map ((↑) : Char → WithBot Char))).countQueries bananaOracle = 9
#guard Cslib.Query.SumQuery.countInl bananaOracle
    (Cslib.Query.backwardSearchQuery 7 ([] : List (WithBot Char))) = 0

-- Boundary witness for `hlen : lo < hi → p.length < t.length` in `backwardStepWith_spec`:
-- on sentinel-free `"ba"`, `bwtLast "ba" = "ba"` and `bwtMatrix "ba" = ["ab", "ba"]`; prepending
-- `'a'` to `"ba"` yields `[0, 1)` even though `"aba"` does not prefix `"ab"`.
#guard bwtLast "ba".toList = "ba".toList
#guard backwardStepWith (countLt (bwtLast "ba".toList))
    (occ (bwtLast "ba".toList)) 'a' (1, 2) = (0, 1)

example :
    backwardStepWith (countLt "ba".toList) (occ "ba".toList) 'a' (1, 2) = (0, 1) ∧
      ¬ ("aba".toList <+: "ab".toList) := by
  decide

-- Kernel-checked non-vacuity and unconditional endpoint-agreement witnesses on concrete inputs.
example :
    fmBackwardSearch (bwtLast (terminate [1, 0, 2, 0, 2, 0])) [0, 2, 0] =
      SuffixArray.search (terminate [1, 0, 2, 0, 2, 0])
        (SuffixArray.suffixArray (terminate [1, 0, 2, 0, 2, 0]))
        ([0, 2, 0].map ((↑) : ℕ → WithBot ℕ)) ∧
      fmBackwardSearch (bwtLast (terminate [1, 0, 2, 0, 2, 0])) [2, 1] =
        SuffixArray.search (terminate [1, 0, 2, 0, 2, 0])
          (SuffixArray.suffixArray (terminate [1, 0, 2, 0, 2, 0]))
          ([2, 1].map ((↑) : ℕ → WithBot ℕ)) ∧
      fmCount (bwtLast (terminate [1, 0, 2, 0, 2, 0])) [0, 2, 0] = 2 := by
  refine ⟨fmBackwardSearch_eq_search (SuffixArray.isSuffixArray_suffixArray _) _,
    fmBackwardSearch_eq_search (SuffixArray.isSuffixArray_suffixArray _) _, ?_⟩
  rw [fmCount_eq_countP_of_ne_nil _ (by simp)]
  decide

end Cslib.Algorithms.Lean.BurrowsWheeler.Tests
