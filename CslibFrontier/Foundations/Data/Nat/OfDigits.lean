/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.Radix

/-!
# Finite-function digit numbering

## Main results

* `Cslib.ForMathlib.Nat.ofDigits_finFunctionFinEquiv`: agreement with Mathlib's finite-function
  numbering.
* `Cslib.ForMathlib.Nat.ofDigits_ofFn_snoc`: appending a most-significant digit `last` adds
  `last * B ^ k`.
* `Cslib.ForMathlib.Nat.ofDigits_ofFn_split_last`: splitting a nonempty finite function into its
  `Fin.init` prefix and most-significant digit.

The weighted-digit identity is the existing `Nat.ofDigits_ofFn_eq_sum` from fixed-length radix
arithmetic; this module supplies its bridge to Mathlib's finite-function enumeration together with
the `Fin.snoc` and `Fin.init`/`Fin.last` splitting lemmas.
-/

public section

open _root_.Nat

namespace Cslib.ForMathlib.Nat

/-- `finFunctionFinEquiv` uses exactly `ofDigits`'s least-significant-first convention. -/
theorem ofDigits_finFunctionFinEquiv {b L : ℕ} (f : Fin L → Fin b) :
    ofDigits b (List.ofFn fun i => (f i).val) = (finFunctionFinEquiv f).val :=
  ofDigits_ofFn_eq_sum b _

/-- Appending a most-significant digit `last` adds `last * B ^ k` to `ofDigits B`. -/
theorem ofDigits_ofFn_snoc (B : ℕ) {k : ℕ} (init : Fin k → ℕ) (last : ℕ) :
    ofDigits B (List.ofFn (Fin.snoc init last)) =
      ofDigits B (List.ofFn init) + last * B ^ k := by
  rw [ofDigits_ofFn_eq_sum, ofDigits_ofFn_eq_sum, Fin.sum_univ_castSucc]
  simp

/-- Splits `ofDigits B` of a nonempty finite function into its `Fin.init` prefix and
most-significant digit `a (Fin.last m)`. -/
theorem ofDigits_ofFn_split_last (B : ℕ) {m : ℕ} (a : Fin (m + 1) → ℕ) :
    ofDigits B (List.ofFn a) =
      ofDigits B (List.ofFn (Fin.init a)) + a (Fin.last m) * B ^ m := by
  simpa only [Fin.snoc_init_self] using ofDigits_ofFn_snoc B (Fin.init a) (a (Fin.last m))

end Cslib.ForMathlib.Nat
