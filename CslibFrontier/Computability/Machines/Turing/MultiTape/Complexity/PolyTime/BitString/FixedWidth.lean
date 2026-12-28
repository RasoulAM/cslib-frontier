/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.FixedWidth
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time fixed-width bit-string packing and framing

Compositional `@[fun_prop]` polynomial-time certificates for `Cslib.BitString.packFixedWidth`,
`Cslib.BitString.unpackFixedWidth`, `Cslib.BitString.frameFixedWidth`, and
`Cslib.BitString.unframeFixedWidth`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.bitsPackFixedWidth`: fixed-width packing of binary
  naturals in polynomial time.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsUnpackFixedWidth`: fixed-width unpacking to binary
  naturals in polynomial time.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsFrameFixedWidth`: framing a variable-length bit word
  into a constant-length container in polynomial time.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsUnframeFixedWidth`: unconditional polynomial-time
  unframing of a length-prefixed bit word.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Polynomial-time packing of fixed-width binary naturals. -/
@[fun_prop]
theorem bitsPackFixedWidth {γ : Type} {enc : γ ↪ List Bool}
    {bitWidth : γ → ℕ} {xs : γ → List ℕ}
    (hb : ComputableInPolyTime bitWidth enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun c => Cslib.BitString.packFixedWidth (bitWidth c) (xs c))
      enc encBits := by
  polytime [Cslib.BitString.packFixedWidth]

/-- Polynomial-time unpacking of fixed-width binary naturals. -/
@[fun_prop]
theorem bitsUnpackFixedWidth {γ : Type} {enc : γ ↪ List Bool}
    {count bitWidth : γ → ℕ} {word : γ → List Bool}
    (hc : ComputableInPolyTime count enc encUnary)
    (hb : ComputableInPolyTime bitWidth enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun c => Cslib.BitString.unpackFixedWidth (count c) (bitWidth c) (word c))
      enc (encList encNat) :=
  (map bitsToNat).comp (bitsRowsWithInput hc hb hw)

/-- Polynomial-time framing of a variable-length word into a constant-length container. -/
@[fun_prop]
theorem bitsFrameFixedWidth {γ : Type} {enc : γ ↪ List Bool}
    {lenBits maxLen : γ → ℕ} {word : γ → List Bool}
    (hl : ComputableInPolyTime lenBits enc encUnary)
    (hm : ComputableInPolyTime maxLen enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun c => Cslib.BitString.frameFixedWidth (lenBits c) (maxLen c) (word c))
      enc encBits :=
  bitsAppend (bitsLow hl (unary_to_binary.comp (length_bits_comp hw)))
    (bitsRowWithInput hm (const 0) hw)

/-- Polynomial-time unframing of a length-framed bit word (unconditional for all input words). -/
@[fun_prop]
theorem bitsUnframeFixedWidth {γ : Type} {enc : γ ↪ List Bool}
    {lenBits : γ → ℕ} {word : γ → List Bool}
    (hl : ComputableInPolyTime lenBits enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun c => Cslib.BitString.unframeFixedWidth (lenBits c) (word c))
      enc encBits := by
  refine (bitsTakeWithInput (bitsDropWithInput hw hl)
    (bitsBoundedBinaryValueWithInput (length_bits_comp hw)
      (bitsReverse.comp (bitsTakeWithInput hw hl)))).of_enc_eq fun c => congrArg encBits ?_
  dsimp only [Cslib.BitString.unframeFixedWidth, Function.comp_apply]
  rw [Cslib.BitString.boundedBinaryValue_eq, ← ofBits_reverse, List.reverse_reverse]
  by_cases h : (word c).length ≤ ofBits ((word c).take (lenBits c))
  · rw [Nat.min_eq_left h, List.take_of_length_le (by simp; omega),
      List.take_of_length_le (by simp)]
  · rw [Nat.min_eq_right (le_of_not_ge h)]

end Turing.MultiTapeTM.ComputableInPolyTime
