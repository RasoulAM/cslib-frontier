/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public meta import CslibFrontier.Algorithms.Lean.LempelZiv.LZ78Bits
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Tactic.NormNum

/-!
# Tests for Lempel–Ziv incremental parsing (LZ78)

Concrete runs of `CslibFrontier.Algorithms.Lean.LempelZiv`:

* the example `ABBABBABBBAABABAA` of [CoverThomas2006], Ch. 13: its phrases, its
  (pointer, symbol) pairs, and its bit code of `17 + 8 = 25` bits;
* edge cases: the empty input, a last phrase that repeats an earlier one, a phrase sequence that
  is not tree structured, and bit strings that do not decode;
* `1 ^ 100` with `14` phrases and `55` bits, against the exact length formula;
* the distinct-parsing inequality on small instances, and an input length (`n = 256`, `k = 2`)
  at which the hypotheses `2 ≤ n` and `ε_n < 1` of the `n / ((1 - ε_n) log n)` bound hold,
  evaluated through the public `epsilon_def` (this file is a `module`, so it sees only the
  public API).
-/

public section

namespace CslibFrontierTests.Algorithms.Lean.LempelZiv

open Cslib.Algorithms.Lean.LempelZiv Cslib.Algorithms.Lean.LempelZiv.LZ78
open Cslib.Algorithms.Lean.LempelZiv.DistinctParsing (epsilon epsilon_def)

/-! ### The Cover–Thomas example -/

/-- `ABBABBABBBAABABAA` parses as `A, B, BA, BB, AB, BBA, ABA, BAA`. -/
example : parse "ABBABBABBBAABABAA".toList =
    ["A", "B", "BA", "BB", "AB", "BBA", "ABA", "BAA"].map String.toList := by
  decide

/-- Its (pointer, symbol) pairs. -/
example : encode "ABBABBABBBAABABAA".toList =
    [(0, 'A'), (0, 'B'), (2, 'A'), (2, 'B'), (1, 'B'), (4, 'A'), (5, 'A'), (3, 'A')] := by
  decide

/-- Decoding the pairs gives the input back. -/
example : decode [(0, 'A'), (0, 'B'), (2, 'A'), (2, 'B'), (1, 'B'), (4, 'A'), (5, 'A'),
    (3, 'A')] = "ABBABBABBBAABABAA".toList := by
  decide

/-- Its last phrase `BAA` is new, so all eight phrases are distinct
(`nodup_parse_of_getLast_notMem`). -/
example : (parse "ABBABBABBBAABABAA".toList).Nodup :=
  nodup_parse_of_getLast_notMem _ (by decide)

/-- The same input over `Fin 2` (`A = 0`, `B = 1`). -/
def ct : List (Fin 2) := [0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0]

/-- Its bit code has `∑_{i=1}^{8} (⌈log₂ i⌉ + 1) = 17 + 8 = 25` bits. -/
example : (encodeBits (Equiv.refl _) ct).length = 25 := by
  rw [length_encodeBits]
  decide

/-- The bit code is lossless (`decodeBits_encodeBits`). -/
example : decodeBits (Equiv.refl _) (encodeBits (Equiv.refl _) ct) = some ct :=
  decodeBits_encodeBits _ le_rfl ct

/-! ### Edge cases -/

/-- The empty input has no phrases and an empty code. -/
example : parse ([] : List (Fin 2)) = [] ∧ encodeBits (Equiv.refl (Fin 2)) [] = [] := by
  decide

/-- The last phrase may repeat an earlier one: `AA` parses as `A, A`, so the parse is not
duplicate free, but the phrases before the last are. -/
example : parse "AA".toList = ["A", "A"].map String.toList ∧ ¬ (parse "AA".toList).Nodup ∧
    (parse "AA".toList).dropLast.Nodup := by
  decide

/-- The repeated last phrase `A` is still encoded as the empty phrase followed by `A`. -/
example : encode "AA".toList = [(0, 'A'), (0, 'A')] ∧
    decode (encode "AA".toList) = "AA".toList := by
  decide

/-- A phrase sequence that is not tree structured: `AB` is not `[]` followed by one symbol. -/
example : ¬ IsTreeStructured [] [['A', 'B']] := by
  simp

/-- Over three symbols every symbol takes `⌈log₂ 3⌉ = 2` bits, so the symbol number `3` is
rejected... -/
example : decodeBits (Equiv.refl (Fin 3)) [true, true] = none := by
  decide

/-- ... and so is a truncated pair. -/
example : decodeBits (Equiv.refl (Fin 3)) [true] = none := by
  decide

/-- Empty bit strings decode to `[]` when fuel is positive and fail on zero fuel. -/
example : bitsToPairs (Equiv.refl (Fin 2)) 1 0 [] = some [] ∧
    bitsToPairs (Equiv.refl (Fin 2)) 0 0 [] = none ∧
    decodeBits (Equiv.refl (Fin 2)) [] = some [] := by
  decide

/-- At phrase `i = 2` (`w = ⌈log₂ 3⌉ = 2` pointer bits, valid pointers `{0, 1, 2}`), out-of-range
pointer `3` (`[true, true]`) is rejected while valid pointer `2` (`[false, true]`) decodes. -/
example :
    bitsToPairs (Equiv.refl (Fin 2)) 7 0 [false, false, false, true, true, false] = none ∧
    decodeBits (Equiv.refl (Fin 2)) [false, false, false, true, true, false] = none ∧
    bitsToPairs (Equiv.refl (Fin 2)) 2 2 [true, true, false] = none ∧
    bitsToPairs (Equiv.refl (Fin 2)) 2 2 [false, true, false] = some [(2, 0)] ∧
    decodeBits (Equiv.refl (Fin 2)) [false, false, true, false, true, false] =
      some [0, 1, 1, 0] := by
  decide

/-- `PointersLt` holds for valid pointer sequences and rejects out-of-range pointer `3` at
position `2`. -/
example :
    PointersLt 0 [(0, 'a'), (0, 'a'), (2, 'a')] ∧
    ¬ PointersLt 0 [(0, 'a'), (0, 'a'), (3, 'a')] := by
  simp

/-- Accepted bitstreams yield pointer-bounded pairs (`bitsToPairs_pointersLt`) and re-encode
verbatim (`pairsToBits_of_bitsToPairs`). -/
example :
    PointersLt 0 [(0, (0 : Fin 2)), (0, 1), (2, 0)] ∧
    pairsToBits (Equiv.refl (Fin 2)) 0 [(0, 0), (0, 1), (2, 0)] =
      [false, false, true, false, true, false] :=
  ⟨bitsToPairs_pointersLt (Equiv.refl (Fin 2)) 7 0 [false, false, true, false, true, false]
      (by decide),
    pairsToBits_of_bitsToPairs (Equiv.refl (Fin 2)) 7 0 [false, false, true, false, true, false]
      (by decide)⟩

-- Compiled `@[csimp]` implementations agree with the specifications on empty, singleton,
-- repeated, Cover-Thomas, rejected, and bounded-alphabet inputs, and handle long inputs quickly.
/-- info: [true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval
  let e := Equiv.refl (Fin 2)
  let ctChars := "ABBABBABBBAABABAA".toList
  let ctPairs := [(0, 'A'), (0, 'B'), (2, 'A'), (2, 'B'), (1, 'B'), (4, 'A'), (5, 'A'), (3, 'A')]
  let longInput : List (Fin 2) := (List.range 2000).map fun i =>
    if (i * 1103515245 + 12345) / 65536 % 2 == 0 then 0 else 1
  let longBits := encodeBits e longInput
  [parseImpl ([] : List (Fin 2)) == parse [] && parseImpl [(0 : Fin 2)] == parse [0],
    parseImpl "AA".toList == parse "AA".toList && parseImpl ctChars == parse ctChars,
    encodeImpl ([] : List (Fin 2)) == encode [] && encodeImpl "AA".toList == encode "AA".toList,
    encodeImpl ctChars == ctPairs,
    decodePairsImpl [] [(0, 'A'), (0, 'B'), (2, 'A'), (1, 'B')] ==
      decodePairs [] [(0, 'A'), (0, 'B'), (2, 'A'), (1, 'B')],
    decodeImpl ctPairs == ctChars,
    bitsToPairsImpl e 1 0 [] == some [] && bitsToPairsImpl e 0 0 [] == none,
    bitsToPairsImpl e 7 0 [false, false, false, true, true, false] == none,
    bitsToPairsImpl e 7 0 [false, false, true, false, true, false] == some [(0, 0), (0, 1), (2, 0)],
    decodeBitsImpl e longBits == some longInput && decodeBits e longBits == some longInput &&
      (parse longInput).flatten == longInput]

/-! ### A long run -/

/-- `1 ^ 100` parses into the phrases `1 ^ 1, …, 1 ^ 13` and the repeated `1 ^ 9`. -/
example : (parse (List.replicate 100 (1 : Fin 2))).map List.length =
    (List.range 13).map (· + 1) ++ [9] := by
  decide

/-- Its code has `∑_{i=1}^{14} (⌈log₂ i⌉ + 1) = 41 + 14 = 55` bits. -/
example : (encodeBits (Equiv.refl _) (List.replicate 100 (1 : Fin 2))).length = 55 := by
  rw [length_encodeBits]
  decide

/-! ### The distinct-parsing bound -/

/-- `m * c ≤ n + 2 * k ^ m` with `m = 2`, `c = 8`, `n = 17`, `k = 2`: `16 ≤ 25`. -/
example : 2 * (parse ct).length ≤ ct.length + 2 * Fintype.card (Fin 2) ^ 2 :=
  mul_length_parse_le (by simp) ct 2

/-- The example has `c = 8` phrases. -/
example : (parse ct).length = 8 := by
  decide

/-- `c log_k c ≤ n + 2 c` for `1 ^ 100`: `14 * 3 ≤ 100 + 28`. -/
example : (parse (List.replicate 100 (1 : Fin 2))).length *
      Nat.log (Fintype.card (Fin 2)) (parse (List.replicate 100 (1 : Fin 2))).length ≤
    100 + 2 * (parse (List.replicate 100 (1 : Fin 2))).length := by
  simpa using length_parse_mul_log_le (List.replicate 100 (1 : Fin 2))

/-- At `n = 256` and `k = 2`, `ε_n = (log₂ 8 + 4) / 8 = 7 / 8 < 1`, so the hypotheses of
`length_parse_le_div` hold for every input of length `256`. -/
example : epsilon 2 256 < 1 := by
  have h8 : Real.logb 2 (256 : ℕ) = 8 := by
    rw [show ((256 : ℕ) : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.logb_two_pow]
    norm_num
  have h3 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_two_pow]
    norm_num
  rw [epsilon_def, ite_eq_left (by omega), Nat.cast_ofNat, h8, h3]
  norm_num

end CslibFrontierTests.Algorithms.Lean.LempelZiv
