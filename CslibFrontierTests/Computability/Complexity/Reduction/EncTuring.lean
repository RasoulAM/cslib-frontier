/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Reduction.EncTuring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-! # Tests for polynomial-time binary-indexed bit-graph Turing reductions -/

-- This test module exports no API; its anonymous examples and helpers are intentionally private.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Reduction.EncTuring

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

-- `delimCode encBits` separates bitstrings that differ only in trailing `false` bits.
example : delimCode encBits [true] ≠ delimCode encBits [true, false] :=
  fun h => by simpa using delimCode_injective encBits h

example : (delimCode encBits [false, false]).size = 3 :=
  size_delimCode encBits [false, false]

-- Concrete rational function reduction and collapse back to `ComputableInPolyTime`.
example : ComputableInPolyTime (fun q : ℚ => q + 1) encRat encRat := by
  have hred : EncTuringReducible encRat encRat encRat encRat (fun q => q + 1) id :=
    EncTuringReducible.of_batchRatBits (fun q => [q]) (fun q => (encRat q).length)
      (fun p => p.2.headD 0 + 1) (by fun_prop)
      (ComputableInPolyTime.encoding_length encRat) (by fun_prop)
      (fun q q' hq' => by rw [List.mem_singleton.mp hq']; exact le_rfl)
      fun q => rfl
  exact hred.computableInPolyTime_of_decoder Decoder.rat ComputableInPolyTime.id'

-- Binary-indexed random-access separation on exponentially padded outputs:
-- For `expPaddedTarget h w = List.replicate (2 ^ w.length) false ++ [h w]`, every bit index below
-- `2 ^ w.length` in `delimCode encBits (expPaddedTarget h w)` is `false` independent of `h w`
-- (and the output length is not `PolyBounded`), so no sequential-tape prefix scan of `< 2 ^ |w|`
-- bits can read `h w`; by contrast, a single binary-indexed `AnswersBits` query at index
-- `2 ^ w.length` recovers `h w` in polynomial time for arbitrary (even uncomputable) `h`.

/-- Exponentially zero-padded target appending `h w` at bit position `2 ^ w.length`. -/
private def expPaddedTarget (h : List Bool → Bool) (w : List Bool) : List Bool :=
  List.replicate (2 ^ w.length) false ++ [h w]

private theorem testBit_foldr_replicate_false_append (b : Bool) :
    ∀ (m i : ℕ), i ≤ m →
      ((List.replicate m false ++ [b]).foldr Nat.bit 1).testBit i = (decide (i = m) && b)
  | 0, i, hi => by
    obtain rfl := Nat.le_zero.mp hi
    cases b <;> rfl
  | m + 1, 0, _ => by
    simp [List.replicate_succ]
  | m + 1, i + 1, hi => by
    rw [List.replicate_succ, List.cons_append, List.foldr_cons, Nat.testBit_bit_succ,
      testBit_foldr_replicate_false_append b m i (Nat.le_of_succ_le_succ hi)]
    simp

-- Prefix bits `< 2 ^ w.length` of `delimCode encBits (expPaddedTarget h w)` are all `false`,
-- whereas bit `2 ^ w.length` equals `h w`.
example (h : List Bool → Bool) (w : List Bool) :
    (∀ i < 2 ^ w.length, (delimCode encBits (expPaddedTarget h w)).testBit i = false) ∧
      (delimCode encBits (expPaddedTarget h w)).testBit (2 ^ w.length) = h w := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [delimCode_eq_foldr, encBits_apply, expPaddedTarget,
      testBit_foldr_replicate_false_append _ _ _ hi.le]
    simp [hi.ne]
  · rw [delimCode_eq_foldr, encBits_apply, expPaddedTarget,
      testBit_foldr_replicate_false_append _ _ _ le_rfl]
    simp

-- `expPaddedTarget h` is not polynomially output-length-bounded.
example (h : List Bool → Bool) :
    ¬ PolyBounded List.length (fun w : List Bool => (encBits (expPaddedTarget h w)).length) := by
  rintro ⟨bound, hbound, hle⟩
  obtain ⟨n, hn⟩ := hbound.eventually_lt_two_pow.exists
  have hlen := hle (List.replicate n false)
  simp only [encBits_apply, expPaddedTarget, List.length_append, List.length_replicate,
    List.length_singleton] at hlen
  omega

-- Single-query binary-indexed `EncTuringReducible` witness at index `2 ^ w.length`.
open Classical in
example (h : List Bool → Bool) :
    EncTuringReducible encBits encBits encBool encBits h (expPaddedTarget h) := by
  let qWord : List Bool → List (List Bool) :=
    fun w => [encProd encBits encNat (w, 2 ^ w.length)]
  have htwo : ComputableInPolyTime (fun w : List Bool => 2 ^ w.length) encBits encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.encoding_length encBits)
  have hqWord : ComputableInPolyTime qWord encBits (encList encBits) := by
    have hp : ComputableInPolyTime (fun w : List Bool => encProd encBits encNat (w, 2 ^ w.length))
        encBits encBits :=
      ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id'.prod htwo)
    exact hp.cons' (ComputableInPolyTime.const [])
  refine PolyTimeOracleProgram.of_program
    (program := fun w => Decoder.bool.decode <$> queryWords (qWord w)) ?_
    fun A hA => funext fun w => ?_
  · refine IsOraclePPTOn.isOraclePolyTimeOn ?_
    simp only [OracleComp.interpret_map]
    exact (isOraclePPTOn_queryWords.preprocess hqWord).map Decoder.bool.computableInPolyTime
  · simp only [OracleComp.interpret_map, interpret_queryWords, qWord, List.map_cons, List.map_nil]
    change Decoder.bool.decode [decide (encProd encBits encNat (w, 2 ^ w.length) ∈ A)] = h w
    rw [show [decide (encProd encBits encNat (w, 2 ^ w.length) ∈ A)] =
        encBool (decide (encProd encBits encNat (w, 2 ^ w.length) ∈ A)) by
      cases decide (encProd encBits encNat (w, 2 ^ w.length) ∈ A) <;> rfl,
      Decoder.bool.decode_enc]
    refine Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((hA w (2 ^ w.length)).trans ?_))
    dsimp only
    rw [delimCode_eq_foldr, encBits_apply, expPaddedTarget,
      testBit_foldr_replicate_false_append _ _ _ le_rfl]
    simp

end CslibFrontierTests.Computability.Complexity.Reduction.EncTuring
