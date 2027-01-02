/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Native generation of Boolean constant words

The generator emits the existing two-gate constant circuit and each output's binary wire
reference. The numeral is binary encoded and the requested output width is unary encoded.

## Main definitions

* `Cslib.Circuits.Boolean.falseWordCode`: raw code for the one-gate all-`false` word circuit.
* `Cslib.Circuits.Boolean.wordConstBitsCode`: raw code for a constant word given an explicit bit
  list.
* `Cslib.Circuits.Boolean.wordConstCode`: total raw constant-word circuit code from a numeral.

## Main results

* `Cslib.Circuits.Boolean.falseWordCode_eq_code`,
  `Cslib.Circuits.Boolean.computableInPolyTime_falseWordCode`: exact code and polynomial-time
  generation for `falseWordCircuit`.
* `Cslib.Circuits.Boolean.wordConstBitsCode_eq_code`,
  `Cslib.Circuits.Boolean.computableInPolyTime_wordConstBitsCode`: exact code and polynomial-time
  generation for explicit bit lists.
* `Cslib.Circuits.Boolean.wordConstCode_eq_bits`: exact code, including truncated numerals.
* `Cslib.Circuits.Boolean.wordConstCode_eq`: agreement for a bounded numeral.
* `Cslib.Circuits.Boolean.computableInPolyTime_wordConstCode`: native generation of the full code.

Extracted from the threshold generator with the circuit and encoding unchanged. Oversized
numerals generate their low bits.

## References

* Builds on in-repo `Foundations.Data.BitString.List` (Bolton Bailey, Samuel Schlesinger),
  `Foundations.Data.BitString.Binary` (Samuel Schlesinger, Renfei Zhou), and
  `Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary` (Samuel Schlesinger,
  Karn Seth).
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM ComputableInPolyTime

/-- Raw code of `falseWordCircuit n w`: one shared `false` gate with `w` repeated output wires. -/
@[expose] def falseWordCode (n w : ℕ) : List (Op × List ℕ) × List ℕ :=
  ([(.const false, [])], List.replicate w n)

/-- Raw code agreement between `falseWordCode` and `falseWordCircuit`. -/
theorem falseWordCode_eq_code (n w : ℕ) :
    falseWordCode n w = (falseWordCircuit n w).code := by
  refine Prod.ext rfl ?_
  change List.replicate w n = List.ofFn (fun _ : Fin w => n)
  simp

/-- Native generation of `falseWordCode` in time polynomial in binary `n` and unary `w`. -/
@[fun_prop] theorem computableInPolyTime_falseWordCode {α : Type} {enc : α ↪ List Bool}
    {n w : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => falseWordCode (n a) (w a)) enc encCode := by
  polytime [falseWordCode]

/-- Raw code for a constant word circuit given an explicit list of bits. -/
@[expose] def wordConstBitsCode (n : ℕ) (bits : List Bool) : List (Op × List ℕ) × List ℕ :=
  ([(.const false, []), (.const true, [])],
    bits.map fun b => if b then n + 1 else n)

/-- Raw code agreement between `wordConstBitsCode` and `wordConstCircuit`. -/
theorem wordConstBitsCode_eq_code {n w : ℕ} (bits : List Bool) (hb : bits.length = w) :
    wordConstBitsCode n bits = (wordConstCircuit n (BitString.ofList w bits)).code := by
  have hw (i : Fin w) : ((wordConstCircuit n (BitString.ofList w bits)).outputs i).toNat =
      if bits.getD i.val false then n + 1 else n := by
    dsimp only [wordConstCircuit, Circuit.comp, Circuit.wiring, Function.comp_apply,
      Program.appendedWire, BitString.ofList]
    by_cases h : bits.getD i.val false = true
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h]
      rfl
  refine Prod.ext rfl (List.ext_getElem (by simp [wordConstBitsCode, Circuit.code, hb])
    fun i hi _ => ?_)
  have hi' : i < w := by simpa [wordConstBitsCode, hb] using hi
  simp only [wordConstBitsCode, List.getElem_map, Circuit.code, List.getElem_ofFn, hw,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hb.symm ▸ hi'), Option.getD_some]

/-- Native generation of `wordConstBitsCode` from binary input arity and an explicit bit list. -/
@[fun_prop] theorem computableInPolyTime_wordConstBitsCode {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {bits : α → List Bool} (hn : ComputableInPolyTime n enc encNat)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => wordConstBitsCode (n a) (bits a)) enc encCode := by
  have _ : ComputableInPolyTime bits enc (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hb
  polytime [wordConstBitsCode]

/-- The two constant gates and their selected output wires for a binary numeral. -/
@[expose] def wordConstCode (n w q : ℕ) : List (Op × List ℕ) × List ℕ :=
  ([(.const false, []), (.const true, [])],
    (List.range w).map (fun i => if q.testBit i then n + 1 else n))

/-- The total raw code selects the numeral's low bits, including an oversized numeral. -/
theorem wordConstCode_eq_bits (n w q : ℕ) :
    wordConstCode n w q = (wordConstCircuit n (fun i : Fin w => q.testBit i.val)).code := by
  have hcode : wordConstCode n w q = wordConstBitsCode n ((List.range w).map q.testBit) := by
    simp [wordConstCode, wordConstBitsCode, List.map_map, Function.comp_def]
  rw [hcode, wordConstBitsCode_eq_code (w := w) _ (by simp)]
  refine congrArg (fun b : BitString w => (wordConstCircuit n b).code) (funext fun i => ?_)
  simp [BitString.ofList]

/-- The raw numeral code is exactly the typed constant-word circuit. -/
theorem wordConstCode_eq (n w : ℕ) (q : Fin (2 ^ w)) :
    wordConstCode n w q.val = (wordConstCircuit n ((BitString.equivFin w).symm q)).code := by
  rw [wordConstCode_eq_bits]
  apply congrArg (fun b : BitString w => (wordConstCircuit n b).code)
  funext i
  exact (BitString.equivFin_symm_apply q i).symm

/-- Native generation charges every output reference, from unary width and a binary numeral. -/
@[fun_prop] theorem computableInPolyTime_wordConstCode {α : Type} {enc : α ↪ List Bool}
    {n w q : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hw : ComputableInPolyTime w enc encUnary) (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime (fun a => wordConstCode (n a) (w a) (q a)) enc encCode := by
  polytime [wordConstCode]

end Cslib.Circuits.Boolean
