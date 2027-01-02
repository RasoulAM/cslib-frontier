/-
Copyright (c) 2027 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Encoding the paired OCT minors

The determinant machine emits one row per retained interior. The shadow selector
reads a sublist of these rows for each candidate, preserving both coefficient
lists and their padding.
-/

public section

namespace Cslib.Complexity.OCT

open Turing.MultiTapeTM

/-- A pair of lists of signed binary coefficients, framing the first list before
appending the second. Both lists keep their original padding. -/
abbrev Coefficients.encFormPair : (List ℤ × List ℤ) ↪ List Bool :=
  encProd (encList encIntBin) (encList encIntBin)

/-- Row-major lists with delimited rows and entries. Each entry pairs the delimited
copy list with the original list, both storing delimited signed binary coefficients. -/
abbrev Weights.encMinorTable := encList (encList Coefficients.encFormPair)

private example (rows : List (List (List ℤ × List ℤ))) :
    Weights.encMinorTable rows =
      encList (encList (encProd (encList encIntBin) (encList encIntBin))) rows := rfl

end Cslib.Complexity.OCT
