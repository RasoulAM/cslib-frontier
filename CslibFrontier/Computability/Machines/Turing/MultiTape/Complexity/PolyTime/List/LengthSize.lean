/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Bit-length of a framed list

Computes `(xs x).length.size` and `(xs x).length.size - 1` in unary from a framed list encoding
`encList encB`, reusing `Turing.MultiTapeTM.ComputableInPolyTime.length_list`,
`Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary`, and
`Turing.MultiTapeTM.ComputableInPolyTime.binary_size`. It sits beside the list API rather than in
it so that only its clients import it.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.length_size_unary`: uniform `@[fun_prop]`
  polynomial-time certificate for `(xs x).length.size` in unary (`encUnary`).
* `Turing.MultiTapeTM.ComputableInPolyTime.length_size_sub_one_unary`: uniform `@[fun_prop]`
  polynomial-time certificate for `(xs x).length.size - 1` in unary (`encUnary`).
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Computing `(xs x).length.size` in unary from a framed list encoding runs in uniform polynomial
time. -/
@[fun_prop]
theorem length_size_unary {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime (fun x => (xs x).length.size) enc encUnary :=
  ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encB).comp hxs))

/-- Computing `(xs x).length.size - 1` in unary from a framed list encoding runs in uniform
polynomial time. -/
@[fun_prop]
theorem length_size_sub_one_unary {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime (fun x => (xs x).length.size - 1) enc encUnary :=
  ComputableInPolyTime.unary_sub' (length_size_unary hxs) (ComputableInPolyTime.const 1)

end Turing.MultiTapeTM.ComputableInPolyTime
