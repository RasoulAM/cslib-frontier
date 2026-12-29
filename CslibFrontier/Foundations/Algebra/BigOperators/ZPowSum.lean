/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/GroupWithZero/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Integer powers of finite sums

`Cslib.ForMathlib.Finset.zpow_sum_eq_prod` proves `a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i` for any
nonzero element `a` of a commutative group with zero.
-/

public section

namespace Cslib.ForMathlib.Finset

/-- For a nonzero element `a` of a commutative group with zero and a finite sum of integer
exponents, `a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i`. -/
theorem zpow_sum_eq_prod {ι G₀ : Type*} [CommGroupWithZero G₀]
    (s : Finset ι) (f : ι → ℤ) {a : G₀} (ha : a ≠ 0) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  let φ : Multiplicative ℤ →* G₀ := (Units.coeHom G₀).comp (zpowersHom G₀ˣ (Units.mk0 a ha))
  simpa only [φ, MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, toAdd_ofAdd] using
    (congrArg φ (ofAdd_sum s f)).trans (map_prod φ (fun i => Multiplicative.ofAdd (f i)) s)

end Cslib.ForMathlib.Finset
