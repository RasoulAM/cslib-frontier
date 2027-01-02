/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List.WordCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Decoding the code of the short words in polynomial time

Decoding a word of the code of `Cslib.BitString.encodeWord` is polynomial-time.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.bitsDecodeWord`: `Cslib.BitString.decodeWord` is
  polynomial-time.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Decoding a word is polynomial-time. -/
theorem bitsDecodeWord : ComputableInPolyTime Cslib.BitString.decodeWord encBits encBits := by
  fun_prop [Cslib.BitString.decodeWord]

end Turing.MultiTapeTM.ComputableInPolyTime
