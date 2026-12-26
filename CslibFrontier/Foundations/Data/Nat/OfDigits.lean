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
* `Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ`: incrementing limb `0` of a nonempty
  finite function increments `ofDigits B` by `1`.

The weighted-digit identity is the existing `Nat.ofDigits_ofFn_eq_sum` from fixed-length radix
arithmetic; this module supplies its bridge to Mathlib's finite-function enumeration together with
the `Fin.snoc` and `Fin.init`/`Fin.last` splitting lemmas and `ofDigits_ofFn_update_zero_succ`.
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

/-- Incrementing limb `0` of a nonempty little-endian radix-`B` vector increments `ofDigits B`
by `1`. -/
theorem ofDigits_ofFn_update_zero_succ {B k : ℕ} (hk : k ≠ 0) (a : Fin k → ℕ) :
    ofDigits B (List.ofFn (Function.update a ⟨0, Nat.pos_of_ne_zero hk⟩
      (a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1))) = ofDigits B (List.ofFn a) + 1 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k =>
    rw [ofDigits_ofFn_succ B, ofDigits_ofFn_succ B]
    have htail : (fun i : Fin k => Function.update a ⟨0, Nat.succ_pos k⟩
        (a ⟨0, Nat.succ_pos k⟩ + 1) i.succ) = fun i => a i.succ :=
      funext fun i =>
        Function.update_of_ne (show i.succ ≠ ⟨0, Nat.succ_pos k⟩ from Fin.succ_ne_zero i) _ _
    rw [htail]
    change (a 0 + 1) + _ = a 0 + _ + 1
    omega

end Cslib.ForMathlib.Nat
