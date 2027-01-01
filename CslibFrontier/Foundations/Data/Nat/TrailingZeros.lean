/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.PadicValNat

/-!
# Binary trailing zeros

`Cslib.trailingZeros` computes the multiplicity of two in a natural number. Its unary
form supports the polynomial-time rule used to select masks in Shoup's construction.
Hoza's layer weights use the same count.

## Main definitions

* `Cslib.trailingZeros` counts factors of two using `Nat.maxPowDvdDiv`.
  The lemma `Cslib.trailingZeros_eq_multiplicity` connects it to Mathlib's `multiplicity`.
-/

public section

namespace Cslib

/-- Count the trailing zeros of a positive binary numeral, returning zero on input zero. -/
@[expose] def trailingZeros (n : ℕ) : ℕ := (Nat.maxPowDvdDiv 2 n).1

/-- The executable count agrees with the multiplicity of two, including at zero. -/
theorem trailingZeros_eq_multiplicity {n : ℕ} : trailingZeros n = multiplicity 2 n :=
  Nat.fst_maxPowDvdDiv 2 n

end Cslib
