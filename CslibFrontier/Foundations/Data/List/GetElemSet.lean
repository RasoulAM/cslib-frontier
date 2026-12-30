/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Preserving `List` lookup and membership under append and `List.set`

Small index-free preservation lemmas for `List` indexing and membership when appending a suffix or
updating a slot whose existing value differs from the target element. Kept in a dedicated
low-fan-in module separate from `CslibFrontier.Foundations.Data.List.Lookup` to avoid widening the
rebuild cone of callers.

## Main results

* `Cslib.ForMathlib.List.getElem?_append_of_eq_some`: an existing `l[idx]? = some e` entry persists
  in `l ++ xs`.
* `Cslib.ForMathlib.List.getElem?_set_of_ne_val`: updating index `idx` holding `e₀` preserves
  `l[k]? = some e` whenever `e₀ ≠ e`.
* `Cslib.ForMathlib.List.mem_set_of_ne`: updating index `idx` holding `old` preserves membership of
  every `x ∈ l` with `x ≠ old`.
-/

public section

namespace Cslib.ForMathlib.List

variable {α : Type*}

/-- If `l[idx]? = some e`, then appending any suffix `xs` preserves `(l ++ xs)[idx]? = some e`. -/
theorem getElem?_append_of_eq_some {l xs : List α} {idx : ℕ} {e : α}
    (h : l[idx]? = some e) : (l ++ xs)[idx]? = some e :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h

/-- If `l[idx]? = some e₀` and `l[k]? = some e` with `e₀ ≠ e`, then
`(l.set idx e₁)[k]? = some e`. -/
theorem getElem?_set_of_ne_val {l : List α} {idx k : ℕ} {e₀ e₁ e : α}
    (hidx : l[idx]? = some e₀) (hk : l[k]? = some e) (hne : e₀ ≠ e) :
    (l.set idx e₁)[k]? = some e :=
  (List.getElem?_set_ne fun (h : idx = k) =>
    hne (Option.some.inj (hidx.symm.trans (h ▸ hk)))).trans hk

/-- If `l[idx]? = some old` and `x ∈ l` with `x ≠ old`, then `x ∈ l.set idx new`. -/
theorem mem_set_of_ne {l : List α} {idx : ℕ} {old new x : α}
    (hidx : l[idx]? = some old) (hm : x ∈ l) (hne : x ≠ old) : x ∈ l.set idx new :=
  let ⟨_, hj, h⟩ := List.mem_iff_getElem.mp hm
  List.mem_of_getElem?
    (getElem?_set_of_ne_val hidx (List.getElem?_eq_some_iff.mpr ⟨hj, h⟩) hne.symm)

end Cslib.ForMathlib.List
