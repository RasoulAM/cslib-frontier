/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.AlphabetRange
public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.Communication.Lifting.WitnessCounting
import CslibFrontier.Computability.Communication.Lifting.UpperTail
import Mathlib.Tactic.Positivity

/-!
# Removing exceptional rows and tables from one triangle

For the nonbinary lifting argument of [DeRezendeVinyals2025, Section 2],
we need dense pieces at surviving addresses and large upper tails at
surviving tables. We bound all addresses lacking such a piece at once
by applying density restoration to the bad set itself. The pieces are
`AlicePieceWitness` records, and the tables are peeled with `smallTails`,
as in the binary proof.
-/

namespace Cslib.Communication.Lifting.Nonbinary
open Finset
noncomputable section

variable {n m c w r b D : ℕ}

private theorem scale (le : r ≤ m) (small : b * r ^ w < m ^ w)
    {i : ℕ} (size : i ≤ n) (large : m ^ n < b * (m ^ (n - i) * r ^ i)) : i < w := by
  by_contra! h
  have cmp : b * r ^ i ≤ m ^ i := by
    conv_lhs => rw [← Nat.add_sub_of_le h, pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul small.le (Nat.pow_le_pow_left le (i - w))).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le h])
  apply large.not_ge
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ cmp).trans_eq (by rw [← pow_add, Nat.sub_add_cancel size])

/-- Remove at most a 1/b fraction of the full address space. All remaining
addresses are secured by pieces inside the old domain. -/
public theorem peel_addresses (hr : 0 < r) (small : b * r ^ (w + 1) < m ^ (w + 1))
    (X : Finset (Fin n → Fin m)) (a : (Fin n → Fin m) → ℤ) :
    ∃ Z ⊆ X, b * (#X - #Z) ≤ m ^ n ∧ ∀ x ∈ Z, ∃ p, AlicePieceWitness w r a X x p := by
  classical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  have le : r ≤ m := ((Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero w)).mp
    ((Nat.le_mul_of_pos_left _ hb).trans_lt small)).le
  let Z := X.filter fun x => ∃ p, AlicePieceWitness w r a X x p
  have sub : Z ⊆ X := filter_subset _ _
  refine ⟨Z, sub, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  rw [← card_sdiff_of_subset sub]
  let W := X \ Z
  by_contra! large
  have ne : W.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt large))
  obtain ⟨I, α, _, pos, inside, fix, dense, keep⟩ := exists_dense_agreeOn
    (by exact_mod_cast hr : (0 : ℝ) < r) univ ne
  have bound : #W ≤ #(agreeOn W I α) * r ^ #I := by exact_mod_cast keep
  have upper := card_le_pow_of_fixed (J := I) (X := agreeOn W I α)
    (fun x hx y hy i hi => (fix x hx i hi).trans (fix y hy i hi).symm)
  rw [card_compl, Fintype.card_fin] at upper
  have width : #I ≤ w := Nat.le_of_lt_succ (scale le small
    (show #I ≤ n by simpa using card_le_univ I)
    (large.trans_le (Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_right _ upper)))))
  obtain ⟨x, hx, high⟩ := exists_max_image _ a pos
  obtain ⟨mem, bad⟩ := mem_sdiff.mp (inside hx)
  apply bad
  refine mem_filter.mpr ⟨mem, ⟨I, α, agreeOn W I α⟩,
    { subset := inside.trans sdiff_subset
      mem := hx
      card_le := width
      fixed := fix
      dense := by simpa only [compl_eq_univ_sdiff] using dense
      max_weight := high }⟩

/-- At most w prescribed cells, one per pinned row, with both column
indices and prescribed colors in a single finite alphabet. -/
public abbrev Pins (n m c w : ℕ) :=
  ConditioningAssignment (univ : Finset (Fin n)) (m * c) w

/-- The table realizes the cells and colors prescribed by `t`. -/
private abbrev Realizes (t : Pins n m c w) (y : ColorTable n m c) : Prop :=
  ∀ i : t.coordinates,
    let pair := finProdFinEquiv.symm (t.values i)
    y (i.val, pair.1) = pair.2

/-- Remove small conditional upper tails. A fixed table surviving this
step has many heavier tables realizing the very same pins. -/
public theorem peel_tables (budget : b * Fintype.card (Pins n m c w) ≤ 2 ^ D)
    (Y : Finset (ColorTable n m c)) (f : ColorTable n m c → ℤ) :
    ∃ Z ⊆ Y, b * (#Y - #Z) ≤ Fintype.card (ColorTable n m c) ∧
      ∀ y ∈ Z, ∀ (I : Finset (Fin n)) (α : Fin n → Fin m) (p : Fin n → Fin c),
      #I ≤ w → (∀ i ∈ I, y (i, α i) = p i) →
      ∃ Q ⊆ Y, Fintype.card (ColorTable n m c) ≤ 2 ^ D * #Q ∧
        ∀ z ∈ Q, (∀ i ∈ I, z (i, α i) = p i) ∧ f y ≤ f z := by
  let N := Fintype.card (ColorTable n m c)
  let E := smallTails Y (Realizes (w := w)) f (2 ^ D) N
  have sub : E ⊆ Y := smallTails_subset Y (Realizes (w := w)) f (2 ^ D) N
  refine ⟨Y \ E, sdiff_subset, ?_, fun y hy I α p size ok => ?_⟩
  · rw [card_sdiff_of_subset sub, Nat.sub_sub_self (card_le_card sub)]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ D)
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left b (card_smallTails_le Y (Realizes (w := w)) f (2 ^ D) N)).trans
      ((Nat.mul_assoc _ _ _).symm.trans_le (Nat.mul_le_mul_right _ budget))
  let t : Pins n m c w := ⟨I, subset_univ _, size, fun i => finProdFinEquiv (α i, p i)⟩
  have real {z : ColorTable n m c} : Realizes t z ↔ ∀ i ∈ I, z (i, α i) = p i := by
    simp only [Realizes, t, Equiv.symm_apply_apply]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
  refine ⟨{z ∈ Y | Realizes t z ∧ f y ≤ f z}, filter_subset _ _,
    le_mul_card_tail Y (Realizes (w := w)) f (2 ^ D) N (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
      (real.mpr ok),
    fun z hz => ?_⟩
  obtain ⟨-, agree, heavy⟩ := mem_filter.mp hz
  exact ⟨real.mp agree, heavy⟩

end
end Cslib.Communication.Lifting.Nonbinary
