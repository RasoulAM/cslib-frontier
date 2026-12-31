/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Basic
import CslibFrontier.Foundations.Data.List.Append

/-!
# A code of the short words by the words of one length

A word `w` of length at most `L` is coded among the words of length `L + 1` by `L - |w|` zeros,
a one, then `w` (`Cslib.BitString.encodeWord`); a word is decoded by dropping everything up to
its first one (`Cslib.BitString.decodeWord`). Every word of length at most `L` is the decoding of
its code, and every word of length at most `L + 1` decodes to a word of length at most `L`.

## Main definitions

* `Cslib.BitString.decodeWord`, `Cslib.BitString.encodeWord`: decoding and coding.

## Main results

* `Cslib.BitString.decodeWord_encodeWord`: decoding inverts coding.
* `Cslib.BitString.length_encodeWord`: the code of a word of length at most `L` has length
  `L + 1`.
* `Cslib.BitString.length_decodeWord_le`: a word decoded from a word of length at most `L + 1` has
  length at most `L`.
-/

@[expose] public section

namespace Cslib.BitString

/-- The word coded by `u`: what follows its first `true`. -/
def decodeWord (u : List Bool) : List Bool := u.drop (u.idxOf true + 1)

/-- The code of a word `w` of length at most `L` among the words of length `L + 1`: `L - |w|`
zeros, a one, then `w`. -/
def encodeWord (L : ℕ) (w : List Bool) : List Bool :=
  List.replicate (L - w.length) false ++ true :: w

/-- Decoding inverts coding. -/
theorem decodeWord_encodeWord (L : ℕ) (w : List Bool) : decodeWord (encodeWord L w) = w := by
  simp [decodeWord, encodeWord, List.idxOf_true_replicate_false_append, List.drop_append]

/-- The code of a word of length at most `L` has length `L + 1`. -/
theorem length_encodeWord {L : ℕ} {w : List Bool} (hw : w.length ≤ L) :
    (encodeWord L w).length = L + 1 := by
  simp only [encodeWord, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Any word decoded from a word of length at most `L + 1` has length at most `L`. -/
theorem length_decodeWord_le {L : ℕ} {u : List Bool} (hu : u.length ≤ L + 1) :
    (decodeWord u).length ≤ L := by
  simp only [decodeWord, List.length_drop]
  omega

end Cslib.BitString
