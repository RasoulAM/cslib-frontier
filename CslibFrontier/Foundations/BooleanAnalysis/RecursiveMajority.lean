/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.MajorityTree
public import CslibFrontier.Foundations.Data.BitString.IterCompose
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import Mathlib.Algebra.BigOperators.Fin

/-!
# General recursive majority functions

The depth-`d` recursive majority of arity `n`, `Maj_n^{⊗d} : {0, 1}^{n^d} → {0, 1}`
[O'Donnell, Definition 2.6][ODonnell2014], applies `Cslib.majority n` recursively to `n`
disjoint blocks of `n ^ (d - 1)` inputs. At positive depth `d + 1`, `Cslib.recursiveMajority n`
is defined directly through the shared iterated disjoint composition `BitString.iterCompose`
reindexed along `Cslib.iterCoordEquivFin n d` (built from `Cslib.blockSplit`), with `d = 0` as
the single-bit projection and `Maj_n^{⊗1} = Maj_n` (up to `finCongr (pow_one n)`).

For arity `n = 3`, `Cslib.recursiveMajority 3 d` coincides identically with the ternary majority
tree `Cslib.majTree d` from `Foundations.Combinatorics.MajorityTree`
(`Cslib.recursiveMajority_three_eq_majTree`). As noted in [O'Donnell, Example 2.9][ODonnell2014],
every recursive majority is monotone (`Cslib.monotone_recursiveMajority`), unanimous when `n ≥ 1`
(`Cslib.recursiveMajority_const`), and odd when `n` is odd (`Cslib.recursiveMajority_not`).

## Main definitions

* `Cslib.iterCoordEquivFin`: ordered equivalence `IterCoord (Fin n) d ≃ Fin (n ^ (d + 1))`
  flattening iterated disjoint composition coordinates via `Cslib.blockSplit`.
* `Cslib.recursiveMajority`: depth-`d` recursive majority `Maj_n^{⊗d}` of arity `n`, defined via
  `BitString.iterCompose (majority n)` at positive depth.

## Main results

* `Cslib.recursiveMajority_zero`, `Cslib.recursiveMajority_one`, `Cslib.recursiveMajority_succ`:
  base and block-recursion equations for `recursiveMajority`.
* `Cslib.monotone_recursiveMajority`: `Maj_n^{⊗d}` is monotone.
* `Cslib.recursiveMajority_const`: `Maj_n^{⊗d}` is unanimous for `n ≥ 1`.
* `Cslib.recursiveMajority_not`: `Maj_n^{⊗d}` is odd for odd `n`.
* `Cslib.recursiveMajority_three_eq_majTree`: at arity `3`, `recursiveMajority 3 d` agrees with
  `Cslib.majTree d`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §2.1, Definition 2.6 and
  Example 2.9, pp. 44–45.
-/

public section

namespace Cslib

open BitString

/-- Ordered flattening of `(d + 1)`-level iterated coordinates `IterCoord (Fin n) d` onto
`Fin (n ^ (d + 1))`, matching `Cslib.blockSplit n` at every level. -/
@[expose] def iterCoordEquivFin (n : ℕ) : (d : ℕ) → IterCoord (Fin n) d ≃ Fin (n ^ (d + 1))
  | 0 => finCongr (pow_one n).symm
  | d + 1 =>
    (Equiv.prodCongr (Equiv.refl (Fin n)) (iterCoordEquivFin n d)).trans (blockSplit n (d + 1))

/-- **Depth-`d` recursive majority of arity `n`**, denoted `Maj_n^{⊗d}`
[O'Donnell, Definition 2.6][ODonnell2014]: `Maj_n^{⊗0}` is the single-bit dictator, and
`Maj_n^{⊗(d + 1)}` is the `(d + 1)`-fold disjoint iterated composition
`BitString.iterCompose (majority n) d` flattened onto `Fin (n ^ (d + 1))` via
`iterCoordEquivFin n d`. -/
def recursiveMajority (n : ℕ) : (d : ℕ) → BooleanFunction (n ^ d)
  | 0, x => x ⟨0, Nat.one_pos⟩
  | d + 1, x => iterCompose (majority n) d (x ∘ iterCoordEquivFin n d)

/-- Depth-`0` recursive majority reads its unique bit. -/
@[simp] theorem recursiveMajority_zero (n : ℕ) (x : BitString (n ^ 0)) :
    recursiveMajority n 0 x = x ⟨0, Nat.one_pos⟩ := by
  rfl

/-- Positive-depth recursive majority is `BitString.iterCompose (majority n)` along
`iterCoordEquivFin`. -/
theorem recursiveMajority_succ_eq_iterCompose (n d : ℕ) (x : BitString (n ^ (d + 1))) :
    recursiveMajority n (d + 1) x = iterCompose (majority n) d (x ∘ iterCoordEquivFin n d) := by
  rfl

/-- Depth-`1` recursive majority is `Cslib.majority n` up to the index cast `n ^ 1 = n`
[O'Donnell, Definition 2.6][ODonnell2014]. -/
theorem recursiveMajority_one (n : ℕ) (x : BitString (n ^ 1)) :
    recursiveMajority n 1 x = majority n (x ∘ finCongr (pow_one n).symm) := by
  rfl

/-- Block-recursion equation for depth `d + 1` recursive majority: `Maj_n^{⊗(d + 1)}` applies
`Cslib.majority n` to `Maj_n^{⊗d}` on the `n` contiguous blocks of `Cslib.blockSplit n d`. -/
theorem recursiveMajority_succ (n : ℕ) :
    ∀ (d : ℕ) (x : BitString (n ^ (d + 1))),
      recursiveMajority n (d + 1) x =
        majority n fun i => recursiveMajority n d fun k => x (blockSplit n d (i, k))
  | 0, x => by
    rw [recursiveMajority_one]
    congr 1
    funext i
    rw [recursiveMajority_zero]
    exact congrArg x (Fin.ext (by
      simp only [blockSplit, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk, pow_zero, one_mul, zero_add]))
  | d + 1, _ => by rfl

/-- **Recursive majority is monotone** [O'Donnell, Example 2.9][ODonnell2014]. -/
theorem monotone_recursiveMajority (n : ℕ) : ∀ d : ℕ, Monotone (recursiveMajority n d)
  | 0 => by intro _ _ hxy; exact hxy ⟨0, Nat.one_pos⟩
  | d + 1 => by
      intro _ _ hxy
      exact iterCompose_monotone monotone_majority d fun p => hxy (iterCoordEquivFin n d p)

/-- **Recursive majority is unanimous** for `n ≥ 1` [O'Donnell, Example 2.9][ODonnell2014]. -/
theorem recursiveMajority_const {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (b : Bool) :
    recursiveMajority n d (fun _ => b) = b := by
  have hmaj : majority n (fun _ => b) = b := by
    cases b with
    | false =>
      rw [← Bool.not_eq_true, majority_eq_true_iff]
      have hw : weight (fun _ : Fin n => false) = 0 := by simp [weight]
      omega
    | true =>
      rw [majority_eq_true_iff]
      have hw : weight (fun _ : Fin n => true) = n := by simp [weight]
      omega
  cases d with
  | zero => rfl
  | succ d => exact iterCompose_const hmaj d

/-- **Recursive majority is odd** for odd arity `n` [O'Donnell, Example 2.9][ODonnell2014]. -/
theorem recursiveMajority_not {n : ℕ} (hn : Odd n) (d : ℕ) (x : BitString (n ^ d)) :
    recursiveMajority n d (fun j => !x j) = !recursiveMajority n d x := by
  obtain ⟨m, rfl⟩ := hn
  cases d with
  | zero => rfl
  | succ d => exact iterCompose_not (majority_not m) d (x ∘ iterCoordEquivFin (2 * m + 1) d)

/-- **Ternary recursive majority equals `Cslib.majTree`**: for every depth `d`,
`recursiveMajority 3 d` coincides identically with `Cslib.majTree d`. -/
theorem recursiveMajority_three_eq_majTree (d : ℕ) (x : BitString (3 ^ d)) :
    recursiveMajority 3 d x = majTree d x := by
  have hmaj3 (v : BitString 3) : majority 3 v = maj3 (v 0) (v 1) (v 2) := by
    have hw : weight v =
        (if v 0 = true then 1 else 0) + (if v 1 = true then 1 else 0) +
          (if v 2 = true then 1 else 0) := by
      rw [weight, Finset.card_filter, Fin.sum_univ_three]
    rw [majority, threshold_apply, hw, maj3]
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> decide
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [recursiveMajority_succ, hmaj3, majTree]
    simp only [ih]

end Cslib
