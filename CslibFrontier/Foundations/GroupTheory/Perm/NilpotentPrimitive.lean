/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Order of Preprimitive Nilpotent Permutation Groups

Every preprimitive nilpotent permutation group `Q ≤ Equiv.Perm α` on a nonempty type `α` acts
regularly (`MulAction.stabilizer Q a = ⊥`) and therefore satisfies `Nat.card Q = Nat.card α`
(cf. [DixonMortimer1996], Section 4.2, Theorem 4.2A: the centralizer of a transitive group is
semiregular, applied here to `Subgroup.center Q`). In particular, primitive nilpotent block
quotients in Luks's string-isomorphism recursion have index equal to the number of blocks.

## Main results

* `Cslib.GroupTheory.Perm.card_eq_of_isPreprimitive_of_isNilpotent`: every preprimitive nilpotent
  subgroup `Q ≤ Equiv.Perm α` on a nonempty type `α` satisfies `Nat.card Q = Nat.card α`.

## References

* [DixonMortimer1996]: Section 4.2, Theorem 4.2A (semiregularity of centralizers of transitive
  permutation groups, applied to the transitive center of a preprimitive nilpotent group).
* [Babai2017GraphIsomorphism]: nilpotent primitive quotient bound in Luks's string-isomorphism
  framework (`https://github.com/cslib-community/cslib-frontier/issues/23324`).
* Pure-native Mathlib permutation-group foundation supporting `Luks.Nilpotent` (whose downstream
  reduction modules build on Troy Lee's (@troyjlee) Apache-2.0 Lean 4 formalization
  [Lee2026GraphIso], `https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`; no external code is copied here).
-/

public section

namespace Cslib.GroupTheory.Perm

/-- Every preprimitive nilpotent permutation group `Q ≤ Equiv.Perm α` on a nonempty type `α` acts
regularly and therefore satisfies `Nat.card Q = Nat.card α`. -/
theorem card_eq_of_isPreprimitive_of_isNilpotent {α : Type*} [Nonempty α]
    (Q : Subgroup (Equiv.Perm α)) [Group.IsNilpotent Q]
    (hprim : MulAction.IsPreprimitive Q α) : Nat.card Q = Nat.card α := by
  rcases subsingleton_or_nontrivial α with hsub | hnt
  · have : Unique α := uniqueOfSubsingleton (Classical.arbitrary α)
    have : Unique (Equiv.Perm α) := ⟨⟨1⟩, fun _ => Equiv.ext fun _ => Subsingleton.elim _ _⟩
    have : Unique Q := ⟨⟨1⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    rw [Nat.card_unique, Nat.card_unique]
  · obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have : Nontrivial Q := by
      obtain ⟨q, hqa⟩ := MulAction.exists_smul_eq Q a b
      exact ⟨⟨q, 1, fun h => hab ((one_smul Q a).symm.trans (h ▸ hqa))⟩⟩
    have hZ_nfix : MulAction.fixedPoints (Subgroup.center Q) α ≠ Set.univ := fun huniv => by
      obtain ⟨⟨z, hz⟩, hz1⟩ :=
        Subgroup.ne_bot_iff_exists_ne_one.1 (Group.IsNilpotent.center_ne_bot Q)
      exact hz1 (Subtype.ext (Subtype.ext (Equiv.ext fun x =>
        MulAction.mem_fixedPoints.1 (huniv.symm ▸ Set.mem_univ x) ⟨z, hz⟩)))
    have : MulAction.IsPretransitive (Subgroup.center Q) α :=
      hprim.isQuasiPreprimitive.isPretransitive_of_normal hZ_nfix
    have hstab : MulAction.stabilizer Q a = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      refine Subtype.ext (Equiv.ext fun x => ?_)
      obtain ⟨⟨z, hz⟩, hza⟩ := MulAction.exists_smul_eq (Subgroup.center Q) a x
      have h1 : g • (z • a) = z • (g • a) := by
        rw [← mul_smul, Subgroup.mem_center_iff.1 hz g, mul_smul]
      rw [← hza]
      change g • (z • a) = z • a
      rw [h1, MulAction.mem_stabilizer_iff.1 hg]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer Q a)
    rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Q a),
      MulAction.orbit_eq_univ Q a, Nat.card_coe_set_eq, Set.ncard_univ,
      hstab, show Nat.card (⊥ : Subgroup Q) = 1 from Nat.card_unique, mul_one] at hmul
    exact hmul

end Cslib.GroupTheory.Perm
