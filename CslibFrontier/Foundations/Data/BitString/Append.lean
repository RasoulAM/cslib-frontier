/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Coordinate indexing for appended and blocked tuples

Coordinate lookup lemmas for `Fin.append` by index comparison (`BitString.append_apply_lt`,
`BitString.append_apply_ge`) and for flattened block tuples `BitString.blocksEquiv.symm` via
quotient and remainder (`BitString.blocksEquiv_symm_val`).

## Main results

* `Cslib.BitString.append_apply_lt`: left-half coordinate lookup for `Fin.append`.
* `Cslib.BitString.append_apply_ge`: right-half coordinate lookup for `Fin.append`.
* `Cslib.BitString.blocksEquiv_symm_val`: coordinate evaluation of `BitString.blocksEquiv.symm`
  via quotient and remainder.
-/

public section

namespace Cslib.BitString

/-- Left-half lookup for `Fin.append` at an index `i < A`. -/
theorem append_apply_lt {α : Type*} {A B : ℕ} (x : Fin A → α) (y : Fin B → α) (i : Fin (A + B))
    (hi : i.val < A) : Fin.append x y i = x ⟨i.val, hi⟩ := by
  conv_lhs => rw [show i = Fin.castAdd B ⟨i.val, hi⟩ from Fin.ext rfl]
  exact Fin.append_left x y ⟨i.val, hi⟩

/-- Right-half lookup for `Fin.append` at an index `¬ i < A`. -/
theorem append_apply_ge {α : Type*} {A B : ℕ} (x : Fin A → α) (y : Fin B → α) (i : Fin (A + B))
    (hi : ¬ i.val < A) : Fin.append x y i = y ⟨i.val - A, by have := i.isLt; omega⟩ := by
  conv_lhs => rw [show i = Fin.natAdd A ⟨i.val - A, by have := i.isLt; omega⟩ from
    Fin.ext (by dsimp; omega)]
  exact Fin.append_right x y ⟨i.val - A, by have := i.isLt; omega⟩

/-- Coordinate evaluation of `BitString.blocksEquiv.symm` via quotient and remainder. -/
theorem blocksEquiv_symm_val {α : Type*} {m k : ℕ} (f : Fin m → Fin k → α)
    (i : Fin (m * k)) :
    (blocksEquiv (m := m) (k := k)).symm f i =
      f ⟨i.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ i.isLt)⟩
        ⟨i.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
          have := i.isLt
          simp [h] at this)⟩ := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    have := i.isLt
    simp [h] at this
  have hi : i = finProdFinEquiv
      (⟨i.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ i.isLt)⟩,
        ⟨i.val % k, Nat.mod_lt _ hk⟩) :=
    Fin.ext (by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      exact (Nat.mod_add_div i.val k).symm)
  conv_lhs => rw [hi]
  exact congrFun (congrFun (block_blocksEquiv_symm f) _) _

end Cslib.BitString
