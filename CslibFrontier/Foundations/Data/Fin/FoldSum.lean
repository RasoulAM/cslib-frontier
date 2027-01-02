/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Additive folds over `Fin n`

Relates left-folding addition over `Fin n` (`Fin.foldl n (fun acc i => acc + f i) init`), and
general folds mapped by an additive step invariant, to finite sums in any `AddCommMonoid`.

## Main results

* `Cslib.ForMathlib.Fin.map_foldl_add`: if `φ (step acc i) = φ acc + g i` for every step, then
  `φ (Fin.foldl n step init) = φ init + ∑ i : Fin n, g i`.
* `Cslib.ForMathlib.Fin.foldl_add`: left-folding `+ f i` over `Fin n` from `init` equals
  `init + ∑ i : Fin n, f i`.
-/

public section

namespace Cslib.ForMathlib.Fin

/-- If `φ : α → M` turns each fold step `step acc i` into `φ acc + g i`, then applying `φ` to
`Fin.foldl n step init` equals `φ init + ∑ i : Fin n, g i`. -/
theorem map_foldl_add {α M : Type*} [AddCommMonoid M] {n : ℕ}
    (φ : α → M) (step : α → Fin n → α) (g : Fin n → M)
    (hstep : ∀ acc i, φ (step acc i) = φ acc + g i) (init : α) :
    φ (Fin.foldl n step init) = φ init + ∑ i : Fin n, g i := by
  induction n with
  | zero => simp only [Fin.foldl_zero, Fin.sum_univ_zero, add_zero]
  | succ k ih =>
    rw [Fin.foldl_succ_last, hstep,
      ih (fun acc i => step acc i.castSucc) (fun i => g i.castSucc)
        (fun acc i => hstep acc i.castSucc),
      Fin.sum_univ_castSucc, add_assoc]

/-- Left-folding `+ f i` over `Fin n` starting from `init` equals `init + ∑ i : Fin n, f i`. -/
theorem foldl_add {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → M) (init : M) :
    Fin.foldl n (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i :=
  map_foldl_add id (fun acc i => acc + f i) f (fun _ _ => rfl) init

end Cslib.ForMathlib.Fin
