/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.Capacity

/-!
# Reusing sorting storage for edge records

Sorting `m` records needs no more space or processors than sorting the
vertex and entry slots. With `B = 2 ^ logSize n m`, a primary key below
`2 ^ w / B` fits next to its padded slot number. This covers both digits
of an unsigned word and also the canonical pair keys.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Ranked

open WordRAM (Fits)

variable {n m H M P w : ℕ}

theorem edge_padded (n m : ℕ) : Cole.padded m ≤ Cole.padded (n + 2 * m) :=
  Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right _ (show m ≤ n + 2 * m by omega))

theorem edge_workers (hp : workers n m ≤ P) : 7 * Cole.bankSize (Nat.clog 2 m) ≤ P := by
  apply le_trans _ ((sort_workers n m).trans hp)
  have le : 2 ^ Nat.clog 2 m ≤ Cole.padded (n + 2 * m) := edge_padded n m
  rw [Cole.bankSize_eq]
  omega

private theorem sort_space (n m : ℕ) :
    Cole.permutationWords m ≤ Cole.permutationWords (n + 2 * m) := by
  rw [Cole.permutationWords_eq, Cole.permutationWords_eq]
  exact Nat.mul_le_mul_left _ (edge_padded n m)

/-- A prefix of the larger sort workspace. -/
def edgeScratch (T : Tables (size n m H) M) : Block (Cole.permutationWords m) M :=
  ⟨(T.block (.inl .scratch)).base,
    (Nat.add_le_add_left (sort_space n m) _).trans (T.block (.inl .scratch)).bounds⟩

theorem edgeScratch_subset (T : Tables (size n m H) M) :
    Set.range (edgeScratch T).cell ⊆ Set.range (T.block (.inl .scratch)).cell :=
  Block.cells_subset_of_bounds le_rfl (Nat.add_le_add_left (sort_space n m) _)

/-- Split complete words just above the largest slot index. -/
@[expose] def radix (n m : ℕ) := 2 ^ logSize n m

/-- Exclusive bound on a digit or a pair key. -/
@[expose] def base (n m w : ℕ) := 2 ^ (w - logSize n m)

variable (hw : bits n m ≤ w)
include hw

theorem split_width : base n m w * radix n m = 2 ^ w := by
  rw [base, radix, ← Nat.pow_add, Nat.sub_add_cancel (by unfold bits at hw; omega)]

omit hw in
theorem base_le : base n m w ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem radix_fit : Fits w (radix n m) := by
  apply Nat.pow_lt_pow_right Nat.one_lt_two
  unfold bits at hw
  omega

theorem pair_lt : n * n < base n m w := by
  have lt : n < 2 ^ logSize n m := by have := size_le n m; omega
  calc
    _ < 2 ^ logSize n m * 2 ^ logSize n m := Nat.mul_lt_mul_of_lt_of_lt lt lt
    _ ≤ _ := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold bits at hw; omega)

theorem packing : (base n m w - 1) * Cole.padded m + Cole.padded m ≤ 2 ^ w := by
  have le : Cole.padded m ≤ radix n m :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right _ (by omega))
  have pos : 0 < base n m w := Nat.two_pow_pos _
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  exact (Nat.mul_le_mul_left _ le).trans_eq (split_width hw)

end Cslib.PRAM.ComponentLabeling.Ranked
