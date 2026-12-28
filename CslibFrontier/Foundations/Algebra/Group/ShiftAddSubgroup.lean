/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Group/Subgroup/Defs.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.OrderOfElement

/-!
# Additive subgroup obtained by translating a Maltsev-closed subset

Given a subset `R` of an additive group `β` closed under the ternary Maltsev operation
`(t, u, v) ↦ t - u + v` and a basepoint `r₀ ∈ R`, the left-translate `{z : β | r₀ + z ∈ R}` forms
an `AddSubgroup β`. Additionally, in any finite additive abelian group `G`, any subset closed under
`m`-ary sums (`2 ≤ m`) is automatically closed under the affine-Maltsev operation `x - y + z`
without assuming idempotency.

## Main definitions

* `Cslib.ForMathlib.AddSubgroup.shiftAddSubgroup`: the `AddSubgroup β` with carrier
  `{z : β | r₀ + z ∈ R}` for a Maltsev-closed subset `R ⊆ β` and basepoint `r₀ ∈ R`.

## Main results

* `Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup`: membership characterization
  `z ∈ shiftAddSubgroup hM hr₀ ↔ r₀ + z ∈ R`.
* `Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum`: in a finite `AddCommGroup`, closure
  under `m`-ary sums (`2 ≤ m`) implies closure under `x - y + z`.
-/

public section

namespace Cslib.ForMathlib.AddSubgroup

/-- Translate a Maltsev-closed subset `R ⊆ β` of an additive group by a basepoint `r₀ ∈ R` to
obtain the additive subgroup `{z : β | r₀ + z ∈ R}`. -/
def shiftAddSubgroup {β : Type*} [AddGroup β] {R : Set β}
    (hM : ∀ t u v : β, t ∈ R → u ∈ R → v ∈ R → t - u + v ∈ R)
    {r₀ : β} (hr₀ : r₀ ∈ R) : AddSubgroup β where
  carrier := {z | r₀ + z ∈ R}
  zero_mem' := show r₀ + 0 ∈ R by rwa [add_zero]
  add_mem' {a b} ha hb := by
    have h := hM (r₀ + a) r₀ (r₀ + b) ha hr₀ hb
    rwa [← add_assoc (r₀ + a - r₀), sub_add_cancel, add_assoc] at h
  neg_mem' {a} ha := by
    have h := hM r₀ (r₀ + a) r₀ hr₀ ha hr₀
    rwa [sub_eq_add_neg, neg_add_rev, ← add_assoc r₀, add_assoc (r₀ + -a), neg_add_cancel,
      add_zero] at h

/-- Membership in `shiftAddSubgroup hM hr₀`: `z` lies in the shifted subgroup iff
`r₀ + z ∈ R`. -/
@[simp]
theorem mem_shiftAddSubgroup {β : Type*} [AddGroup β] {R : Set β}
    {hM : ∀ t u v : β, t ∈ R → u ∈ R → v ∈ R → t - u + v ∈ R}
    {r₀ : β} {hr₀ : r₀ ∈ R} {z : β} :
    z ∈ shiftAddSubgroup hM hr₀ ↔ r₀ + z ∈ R :=
  Iff.rfl

/-- In any finite additive abelian group `G`, any subset `R ⊆ G` closed under `m`-ary sums
(`2 ≤ m`) is closed under the affine-Maltsev operation `(x, y, z) ↦ x - y + z` (via
`(1 + |G| * (m - 1))`-ary sums, requiring no idempotency assumption). -/
theorem affineMaltsev_of_closed_sum {G : Type*} [AddCommGroup G] [Finite G]
    {m : ℕ} (hm : 2 ≤ m) {R : Set G}
    (hsum : ∀ a : Fin m → G, (∀ k : Fin m, a k ∈ R) → (∑ k : Fin m, a k) ∈ R) :
    ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x - y + z ∈ R := by
  intro x hx y hy z hz
  have : Fintype G := Fintype.ofFinite G
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hstep : ∀ u ∈ R, u + (m - 1) • y ∈ R := by
    intro u hu
    have hmem := hsum (fun k => if k = i₀ then u else y) fun k => by split_ifs <;> assumption
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ite_eq_left rfl,
      Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin] at hmem
    exact hmem
  have hiter : ∀ (k : ℕ) (u : G), u ∈ R → u + (k * (m - 1)) • y ∈ R := by
    intro k
    induction k with
    | zero => intro u hu; simpa only [zero_mul, zero_nsmul, add_zero] using hu
    | succ k ih =>
      intro u hu
      simpa only [Nat.add_mul, one_mul, add_nsmul, add_assoc] using hstep _ (ih u hu)
  have hbase : x + (z + (m - 2) • y) ∈ R := by
    have hmem := hsum (fun k => if k = i₀ then x else if k = i₁ then z else y)
      fun k => by split_ifs <;> assumption
    have h10 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ite_eq_left rfl,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i₁⟩),
      ite_eq_right h10, ite_eq_left rfl,
      Finset.sum_congr rfl fun k hk => by
        rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),
          ite_eq_right (Finset.ne_of_mem_erase hk)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hmem
    exact hmem
  let n : ℕ := Fintype.card G
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hny : n • y = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := y))
  have hnat : (m - 2) + (n - 1) * (m - 1) + 1 = n * (m - 1) := by
    rw [Nat.add_right_comm, show m - 2 + 1 = m - 1 by omega, Nat.add_comm, ← Nat.succ_mul,
      show (n - 1).succ = n by omega]
  have hneg : ((m - 2) + (n - 1) * (m - 1)) • y = -y :=
    eq_neg_of_add_eq_zero_left <| by rw [← succ_nsmul, hnat, mul_nsmul, hny, smul_zero]
  have hfin := hiter (n - 1) _ hbase
  rw [add_assoc, add_assoc, ← add_nsmul, hneg, add_comm z (-y), ← add_assoc,
    ← sub_eq_add_neg] at hfin
  exact hfin

end Cslib.ForMathlib.AddSubgroup
