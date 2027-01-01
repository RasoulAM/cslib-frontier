/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.BitString.List

/-!
# Transposing row-major bit-list matrices

`Cslib.BitString.transposeBits r c w` transposes an `r × c` row-major flat bit list into a `c × r`
row-major flat bit list, placing bit `j` of row `i` (`i * c + j`) at position `j * r + i`
(equivalently, round-robin bit interleaving of `r` blocks of length `c`), padding missing entries
with `false`.

## Main definitions

* `Cslib.BitString.transposeBits`: transpose an `r × c` row-major flat bit list into `c × r` order.

## Main results

* `Cslib.BitString.length_transposeBits`: `(transposeBits r c w).length = c * r`.
* `Cslib.BitString.transposeBits_zero_left`: transposing zero rows yields the empty list.
* `Cslib.BitString.getD_transposeBits`: entry `(j, i)` of `transposeBits r c w` is entry `(i, j)`
  of `w`.
* `Cslib.BitString.transposeBits_one_left`: transposing a single row of length `c` is the identity.
-/

@[expose] public section

namespace Cslib.BitString

/-- Transpose an `r × c` row-major bit list into a `c × r` row-major bit list: bit `j` of row `i`
(index `i * c + j`) is placed at index `j * r + i` (round-robin interleaving of `r` blocks of
length `c`), padding missing entries with `false`. -/
def transposeBits (r c : ℕ) (w : List Bool) : List Bool :=
  (List.range c).flatMap fun j => (List.range r).map fun i => w.getD (i * c + j) false

/-- Transposing an `r × c` bit list produces a list of length `c * r`. -/
@[simp] theorem length_transposeBits (r c : ℕ) (w : List Bool) :
    (transposeBits r c w).length = c * r := by
  simp [transposeBits, List.length_flatMap, List.map_const', List.sum_replicate_nat]

/-- Transposing zero rows yields the empty list. -/
@[simp] theorem transposeBits_zero_left (c : ℕ) (w : List Bool) :
    transposeBits 0 c w = [] := by
  simp [transposeBits]

/-- Entry `(j, i)` of `transposeBits r c w` is entry `(i, j)` of `w`. -/
theorem getD_transposeBits {r c : ℕ} (w : List Bool) {j i : ℕ} (hj : j < c) (hi : i < r) :
    (transposeBits r c w).getD (j * r + i) false = w.getD (i * c + j) false := by
  rw [← getD_listRow hi, show listRow r j (transposeBits r c w) =
      (List.range r).map fun i => w.getD (i * c + j) false by
    simpa [transposeBits, hj] using listRow_flatMap_append (α := ℕ) (width := r)
      (fun j => (List.range r).map fun i => w.getD (i * c + j) false)
      (List.range c) (fun _ _ => by simp) [] j (by simpa using hj)]
  simp [List.getD_eq_getElem?_getD, hi]

/-- Transposing a single row of length `c` is the identity. -/
theorem transposeBits_one_left {c : ℕ} {w : List Bool} (hw : w.length = c) :
    transposeBits 1 c w = w := by
  refine List.ext_getElem (by simp [hw]) fun j hj₁ hj₂ => ?_
  have h := getD_transposeBits (r := 1) (c := c) w (hw ▸ hj₂) Nat.zero_lt_one
  simpa only [Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂, Option.getD_some] using h

end Cslib.BitString
