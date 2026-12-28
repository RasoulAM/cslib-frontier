/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.Pyber.CompA
public import CslibFrontier.Foundations.GroupTheory.Perm.WielandtSuborbit
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Index

import CslibFrontier.Foundations.Data.Nat.Totient
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Odd-Order Suborbit and Minimal-Normal Bounds

This module is an intermediate prerequisite step toward Babai's quasipolynomial graph isomorphism
algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It develops the elementary (CFSG-free and Feit-Thompson-free) finite
permutation-group lemmas entering Pyber's Theorem 7:

1. **Suborbit parity bounds** reusing `Cslib.GroupTheory.Perm.pairedSuborbit`,
   `card_pairedSuborbit_eq_card_suborbit`, and `wielandt_suborbit_prime_dvd_card` from
   `WielandtSuborbit.lean`: odd-order groups have no self-paired nontrivial orbitals, giving
   `2 * |Δ(x)| + 1 ≤ |α|`, while even-order core-free actions admit nontrivial self-paired
   orbitals.
2. **Odd-order distinct-prime-factor bound:** a finite group `G` of odd order with a core-free
   subgroup `H` of index `n` satisfies `ω(|G|) ≤ λ(n) * (λ(n) + 1) / 2`, where `λ(n) = Nat.log 2 n`.
   This is an `ω(|G|)` consequence of the prime-product/exponent bound in Pyber's Lemma 2
   (`arXiv:1605.08266v2`), rather than the prime-power exponent statement of Lemma 2 itself.
3. **Minimal-normal dichotomy (without socles):** a finite faithful quasi-preprimitive group
   satisfies either `|G| ≤ |Ω| ^ (Nat.log 2 |Ω| + 1)` (abelian minimal normal subgroup) or
   `compA G ⊆ compA G_x` (nonabelian minimal normal subgroup), feeding the primitive reduction in
   `Theorem7.lean`.

## Main results

* `Cslib.GroupTheory.Perm.Pyber.two_mul_card_suborbit_add_one_le_of_odd`: odd-order suborbit size
  bound `2 * Nat.card (suborbit G x y) + 1 ≤ Nat.card α`.
* `Cslib.GroupTheory.Perm.Pyber.exists_selfPaired_suborbit_of_even`: even-order core-free actions
  admit nontrivial self-paired orbitals.
* `Cslib.GroupTheory.Perm.Pyber.card_primeFactors_le_of_odd`,
  `card_primeFactors_le_of_odd_action`: odd-order `ω(|G|)` bound (consequence of Pyber's Lemma 2).
* `Cslib.GroupTheory.Perm.Pyber.isPretransitive_of_normal`: nontrivial normal subgroups of faithful
  quasi-preprimitive groups act transitively (used by `Pyber/Lemma12` for `#23324`).
* `Cslib.GroupTheory.Perm.Pyber.card_le_or_compA_subset`: minimal-normal dichotomy for finite
  faithful quasi-preprimitive groups feeding the primitive reduction in `Theorem7.lean`.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  specifically
  [lean/GraphIso/Pyber/Families.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Families.lean),
  [lean/GraphIso/Pyber/Orbital.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Orbital.lean),
  [lean/GraphIso/Pyber/OddOrder.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/OddOrder.lean),
  [lean/GraphIso/Pyber/Generators.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Generators.lean),
  [lean/GraphIso/Pyber/MinNormal.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/MinNormal.lean),
  and
  [lean/GraphIso/Pyber/Theorem7.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Theorem7.lean).
  Modified per Apache-2.0 Section 4(b): eliminated duplicate connectivity and Jordan's Lemma proofs
  by reusing `WielandtSuborbit.lean`, reused `Nat.card_primeFactors_le_log` from
  `CslibFrontier.Foundations.Data.Nat.Totient`, switched to Mathlib's `FaithfulSMul` and
  `IsQuasiPreprimitive`, replaced the solvability argument for characteristically simple groups with
  pairwise commutation of minimal normal images, dropped redundant finiteness and nontriviality
  hypotheses, privatized file-local helpers, and generalized statements to arbitrary universes.
* László Pyber (2017), *A CFSG-free analysis of Babai's quasipolynomial GI-algorithm*,
  `arXiv:1605.08266v2`: `card_primeFactors_le_of_odd` proves an odd-order `ω(|G|)` consequence of
  Lemma 2's prime-product/exponent bound (Pyber's Lemma 1 is formalized separately in
  `WielandtSuborbit.lean`, and `card_le_or_compA_subset` supplies the minimal-normal dichotomy
  feeding the primitive reduction in `Theorem7.lean` rather than Lemma 10).
* [Babai2017GraphIsomorphism]; [DixonMortimer1996].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm.Pyber

open Subgroup MulAction

universe u v

/-! ### 1. Elementary triangular and logarithmic arithmetic -/

/-- Twice the `L`-th triangular number equals `L * (L + 1)`. -/
@[scoped grind =]
theorem two_mul_tri (L : ℕ) : 2 * (L * (L + 1) / 2) = L * (L + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self L).two_dvd

private theorem tri_add_le (a c : ℕ) :
    a * (a + 1) / 2 + c * (c + 1) / 2 ≤ (a + c) * (a + c + 1) / 2 := by
  have ha := two_mul_tri a
  have hc := two_mul_tri c
  have hac := two_mul_tri (a + c)
  have he : (a + c) * (a + c + 1) = a * (a + 1) + c * (c + 1) + 2 * (a * c) := by ring
  omega

private theorem tri_mono {a c : ℕ} (h : a ≤ c) : a * (a + 1) / 2 ≤ c * (c + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private theorem add_tri_le {a L : ℕ} (h : a + 1 ≤ L) : L + a * (a + 1) / 2 ≤ L * (L + 1) / 2 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have h1 := tri_mono (show a ≤ L' by omega)
  have hL := two_mul_tri L'
  have hL1 := two_mul_tri (L' + 1)
  have he : (L' + 1) * (L' + 1 + 1) = L' * (L' + 1) + 2 * (L' + 1) := by ring
  omega

/-- Superadditivity of `Nat.log 2` on positive naturals. -/
theorem log_add_log_le {t b : ℕ} (ht : t ≠ 0) (hb : b ≠ 0) :
    Nat.log 2 t + Nat.log 2 b ≤ Nat.log 2 (t * b) := by
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 ht) (Nat.pow_log_le_self 2 hb)

private theorem log_add_one_le {d n : ℕ} (hd : d ≠ 0) (h : 2 * d < n) :
    Nat.log 2 d + 1 ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 hd
  omega

private theorem card_primeFactors_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactors.card ≤ a.primeFactors.card + b.primeFactors.card := by
  rw [Nat.primeFactors_mul ha hb]
  exact Finset.card_union_le _ _

/-! ### 2. Suborbit parity and cardinality bounds -/

section Suborbits

variable {α : Type u}

/-- A nontrivial suborbit avoids the base point `x`, so `Nat.card (suborbit G x y) < Nat.card α`. -/
theorem card_suborbit_lt [Finite α] (G : Subgroup (Equiv.Perm α)) {x y : α} (hxy : x ≠ y) :
    Nat.card (suborbit G x y) < Nat.card α := by
  have hsub : suborbit G x y ⊆ ({x} : Set α)ᶜ := by
    intro b hb hbx
    obtain ⟨g, hgx, hgy⟩ := (mem_suborbit_iff G x y b).mp hb
    exact hxy (smul_left_cancel g (hgx.trans (hgy.trans hbx).symm))
  have h1 := Set.ncard_le_ncard hsub
  have h2 := Set.ncard_add_ncard_compl ({x} : Set α)
  rw [Set.ncard_singleton] at h2
  rw [Nat.card_coe_set_eq]
  omega

private theorem not_swap_of_odd {G : Type u} {Ω : Type v} [Group G] [MulAction G Ω]
    (hodd : Odd (Nat.card G)) {x z : Ω} (hxz : x ≠ z) (g : G) (h1 : g • x = z) (h2 : g • z = x) :
    False := by
  have hpow : ∀ m : ℕ, g ^ (2 * m) • x = x := by
    intro m
    induction m with
    | zero => rw [mul_zero, pow_zero, one_smul]
    | succ m ih => rw [mul_add, mul_one, pow_add, mul_smul, sq, mul_smul, h1, h2, ih]
  obtain ⟨m, hm⟩ := hodd.of_dvd_nat (orderOf_dvd_natCard g)
  apply hxz
  calc x = g ^ orderOf g • x := by rw [pow_orderOf_eq_one, one_smul]
    _ = z := by rw [hm, pow_succ', mul_smul, hpow, h1]

/-- In a finite transitive permutation group of odd order, a nontrivial suborbit and its paired
suborbit are disjoint, giving `2 * Nat.card (suborbit G x y) + 1 ≤ Nat.card α`. -/
theorem two_mul_card_suborbit_add_one_le_of_odd [Finite α] (G : Subgroup (Equiv.Perm α))
    [IsPretransitive G α] (hodd : Odd (Nat.card G)) {x y : α} (hxy : x ≠ y) :
    2 * Nat.card (suborbit G x y) + 1 ≤ Nat.card α := by
  have hdisj : Disjoint (suborbit G x y) (pairedSuborbit G x y) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨h, hhx, hhy⟩ := (mem_suborbit_iff G x y z).mp hz1
    obtain ⟨g, hgz, hgx⟩ := (mem_pairedSuborbit_iff G x y z).mp hz2
    have hxz : x ≠ z := fun hEq => hxy (smul_left_cancel h (hhx.trans (hEq ▸ hhy).symm))
    exact not_swap_of_odd hodd hxz (h * g)
      (by rw [mul_smul, hgx, hhy]) (by rw [mul_smul, hgz, hhx])
  have hsub : suborbit G x y ∪ pairedSuborbit G x y ⊆ ({x} : Set α)ᶜ := by
    rintro z (hz | hz) hzx
    · obtain ⟨h, hhx, hhy⟩ := (mem_suborbit_iff G x y z).mp hz
      exact hxy (smul_left_cancel h (hhx.trans (hhy.trans hzx).symm))
    · obtain ⟨g, hgx, hgy⟩ := (mem_pairedSuborbit_iff G x y z).mp hz
      rw [Set.mem_singleton_iff] at hzx
      exact hxy ((hzx ▸ hgx).symm.trans hgy)
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hdisj, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    card_pairedSuborbit_eq_card_suborbit G x y] at h1
  have h2 := Set.ncard_add_ncard_compl ({x} : Set α)
  rw [Set.ncard_singleton] at h2
  omega

private theorem mem_pairedSuborbit_of_mul_self (G : Subgroup (Equiv.Perm α)) {g : G}
    (hg : g * g = 1) (x : α) : g • x ∈ pairedSuborbit G x (g • x) :=
  (mem_pairedSuborbit_iff G x (g • x) (g • x)).mpr
    ⟨g, by rw [← mul_smul, hg, one_smul], rfl⟩

/-- An even-order finite group with a core-free subgroup `H` admits a nontrivial self-paired
orbital on `G ⧸ H`. -/
theorem exists_selfPaired_suborbit_of_even {G : Type u} [Group G] [Finite G] {H : Subgroup G}
    (hc : H.normalCore = ⊥) (heven : Even (Nat.card G)) :
    let G' := (toPermHom G (G ⧸ H)).range
    let x : G ⧸ H := ((1 : G) : G ⧸ H)
    ∃ y : G ⧸ H, x ≠ y ∧ y ∈ pairedSuborbit G' x y := by
  intro G' x
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 heven.two_dvd
  have hgg : g * g = 1 := by rw [← sq, ← hg, pow_orderOf_eq_one]
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  have hfaith := faithfulSMul_quotient hc
  obtain ⟨x', hx'⟩ : ∃ x' : G ⧸ H, g • x' ≠ x' := by
    by_contra hall
    push Not at hall
    exact hg1 (eq_of_smul_eq_smul fun q => by rw [one_smul]; exact hall q)
  obtain ⟨k, hk⟩ := exists_smul_eq G x' x
  let g' : G' := permQuotientEquiv hc (k * g * k⁻¹)
  have hg'2 : g' * g' = 1 := by
    rw [← map_mul]
    have hmul : (k * g * k⁻¹) * (k * g * k⁻¹) = 1 := by
      calc (k * g * k⁻¹) * (k * g * k⁻¹) = k * (g * g) * k⁻¹ := by
            simp only [mul_assoc, inv_mul_cancel_left]
        _ = 1 := by rw [hgg, mul_one, mul_inv_cancel]
    rw [hmul, map_one]
  refine ⟨g' • x, ?_, mem_pairedSuborbit_of_mul_self G' hg'2 x⟩
  intro hEq
  have hsmul : g' • x = k • g • x' := by
    rw [show g' • x = (k * g * k⁻¹) • x from permQuotientEquiv_smul hc (k * g * k⁻¹) x,
      mul_smul, mul_smul, ← hk, inv_smul_smul]
  rw [hsmul, ← hk] at hEq
  exact hx' (smul_left_cancel k hEq).symm

end Suborbits

/-! ### 3. Odd-order distinct-prime-factor bound -/

section OddOrder

private theorem card_primeFactors_le_add_suborbit {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [IsPreprimitive G α] {x y : α} (hxy : x ≠ y) :
    (Nat.card G).primeFactors.card ≤
      Nat.log 2 (Nat.card α) + (Nat.card (suborbitActionHom G x y).range).primeFactors.card := by
  have : Nonempty α := ⟨x⟩
  have hcard : Nat.card G = Nat.card α * Nat.card (stabilizer G x) := by
    rw [← card_mul_index (stabilizer G x), index_stabilizer_of_transitive G x, mul_comm]
  have hsub : (Nat.card G).primeFactors ⊆
      (Nat.card α).primeFactors ∪ (Nat.card (suborbitActionHom G x y).range).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors, hcard] at hp
    obtain ⟨hpp, hdvd, -⟩ := hp
    rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors]
    rcases hpp.dvd_mul.mp hdvd with h | h
    · exact Or.inl ⟨hpp, h, Nat.card_pos.ne'⟩
    · exact Or.inr ⟨hpp, wielandt_suborbit_prime_dvd_card G hxy.symm hpp h, Nat.card_pos.ne'⟩
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_right (Nat.card_primeFactors_le_log _) _)

private theorem card_primeFactors_le_of_odd_primitive {G : Type u} [Group G] [Finite G]
    {H : Subgroup G} (hc : H.normalCore = ⊥) (hmax : IsCoatom H) (hodd : Odd (Nat.card G))
    (ih : ∀ m < H.index, ∀ (G' : Type u) [Group G'] [Finite G'] (H' : Subgroup G'),
      H'.normalCore = ⊥ → Odd (Nat.card G') → H'.index = m →
      (Nat.card G').primeFactors.card ≤ Nat.log 2 m * (Nat.log 2 m + 1) / 2) :
    (Nat.card G).primeFactors.card ≤ Nat.log 2 H.index * (Nat.log 2 H.index + 1) / 2 := by
  have := nontrivial_quotient hmax.left
  have := isPreprimitive_quotient hmax
  set G' := (toPermHom G (G ⧸ H)).range
  have : IsPreprimitive G' (G ⧸ H) := isPreprimitive_toPermHom_range
  have hGcard : Nat.card G = Nat.card G' := Nat.card_congr (permQuotientEquiv hc).toEquiv
  have hG'odd : Odd (Nat.card G') := hGcard ▸ hodd
  set x : G ⧸ H := ((1 : G) : G ⧸ H)
  obtain ⟨y, hy⟩ := exists_ne x
  set Δ := suborbit G' x y
  set P := (suborbitActionHom G' x y).range
  have : IsPretransitive P Δ := isPretransitive_suborbitActionHom_range G' x y
  set y' : Δ := ⟨y, mem_orbit_self y⟩
  have : Nonempty Δ := ⟨y'⟩
  have hd : 2 * Nat.card Δ + 1 ≤ H.index := by
    simpa only [show Nat.card (G ⧸ H) = H.index from rfl] using
      two_mul_card_suborbit_add_one_le_of_odd G' hG'odd hy.symm
  have hP := ih (Nat.card Δ) (by omega) P (stabilizer P y') (normalCore_stabilizer_eq_bot y')
    (hG'odd.of_dvd_nat ((card_range_dvd _).trans (card_subgroup_dvd_card _)))
    (index_stabilizer_of_transitive P y')
  have hstep : (Nat.card G').primeFactors.card ≤
      Nat.log 2 H.index + (Nat.card P).primeFactors.card :=
    card_primeFactors_le_add_suborbit G' hy.symm
  rw [hGcard]
  exact (hstep.trans (Nat.add_le_add_left hP _)).trans
    (add_tri_le (log_add_one_le Nat.card_pos.ne' (by omega)))

private theorem card_primeFactors_le_of_odd_imprimitive {G : Type u} [Group G] [Finite G]
    {H : Subgroup G} (hc : H.normalCore = ⊥) (htop : H ≠ ⊤) (hmax : ¬IsCoatom H)
    (hodd : Odd (Nat.card G))
    (ih : ∀ m < H.index, ∀ (G' : Type u) [Group G'] [Finite G'] (H' : Subgroup G'),
      H'.normalCore = ⊥ → Odd (Nat.card G') → H'.index = m →
      (Nat.card G').primeFactors.card ≤ Nat.log 2 m * (Nat.log 2 m + 1) / 2) :
    (Nat.card G).primeFactors.card ≤ Nat.log 2 H.index * (Nat.log 2 H.index + 1) / 2 := by
  obtain ⟨M, hcov, hM⟩ := exists_covBy_ne_top htop hmax
  set K := M.normalCore
  have hbt : H.relIndex M * M.index = H.index := relIndex_mul_index hcov.le
  have hb2 : 2 ≤ H.relIndex M :=
    one_lt_index_of_ne_top (H := H.subgroupOf M) fun h => hcov.lt.not_ge (subgroupOf_eq_top.mp h)
  have ht2 : 2 ≤ M.index := one_lt_index_of_ne_top hM
  have hQ1 := ih M.index (by nlinarith) (G ⧸ K) (M.map (QuotientGroup.mk' K))
    (normalCore_map_mk M) (hodd.of_dvd_nat (card_quotient_dvd_card K)) (index_map_mk M)
  set L := H.subgroupOf K
  have hb' : L.index ≤ H.relIndex M :=
    relIndex_le_of_le_right M.normalCore_le (index_ne_zero_of_finite (H := H.subgroupOf M))
  have hQ2 := ih L.index (by nlinarith) (K ⧸ L.normalCore) (L.map (QuotientGroup.mk' _))
    (normalCore_map_mk L)
    (hodd.of_dvd_nat ((card_quotient_dvd_card _).trans (card_subgroup_dvd_card _))) (index_map_mk L)
  have hK := (Finset.card_le_card (primeFactors_card_subset (K := K) hc)).trans
    (hQ2.trans (tri_mono (Nat.log_mono_right hb')))
  have hmul : (Nat.card G).primeFactors.card ≤
      (Nat.card (G ⧸ K)).primeFactors.card + (Nat.card K).primeFactors.card :=
    card_eq_card_quotient_mul_card_subgroup K ▸
      card_primeFactors_mul_le Nat.card_pos.ne' Nat.card_pos.ne'
  exact (hmul.trans (Nat.add_le_add hQ1 hK)).trans ((tri_add_le _ _).trans
    (tri_mono (hbt ▸ mul_comm (H.relIndex M) M.index ▸ log_add_log_le (by omega) (by omega))))

/-- Odd-order distinct-prime-factor bound (an `ω(|G|)` consequence of Pyber's Lemma 2 in
`arXiv:1605.08266v2`): if `G` is a finite group of odd order and `H` is core-free of index `n`,
then `ω(|G|) ≤ Nat.log 2 n * (Nat.log 2 n + 1) / 2`. -/
theorem card_primeFactors_le_of_odd {G : Type u} [Group G] [Finite G] {H : Subgroup G}
    (hc : H.normalCore = ⊥) (hodd : Odd (Nat.card G)) :
    (Nat.card G).primeFactors.card ≤ Nat.log 2 H.index * (Nat.log 2 H.index + 1) / 2 := by
  induction hn : H.index using Nat.strong_induction_on generalizing G H with
  | _ n ih =>
    subst hn
    by_cases htop : H = ⊤
    · subst htop
      rw [normalCore_eq_self] at hc
      have h1 : Nat.card G = 1 := by rw [← card_top (G := G), hc, card_bot]
      simp [h1]
    by_cases hmax : IsCoatom H
    · exact card_primeFactors_le_of_odd_primitive hc hmax hodd fun _ hm _ _ _ _ => ih _ hm
    · exact card_primeFactors_le_of_odd_imprimitive hc htop hmax hodd fun _ hm _ _ _ _ => ih _ hm

/-- Concrete action form of the odd-order distinct-prime-factor bound (an `ω(|G|)` consequence of
Pyber's Lemma 2 in `arXiv:1605.08266v2`): for a faithful transitive action of a finite odd-order
group `G` on `Ω`, `ω(|G|) ≤ Nat.log 2 (Nat.card Ω) * (Nat.log 2 (Nat.card Ω) + 1) / 2`. -/
theorem card_primeFactors_le_of_odd_action {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [IsPretransitive G Ω] [FaithfulSMul G Ω] (hodd : Odd (Nat.card G)) :
    (Nat.card G).primeFactors.card ≤
      Nat.log 2 (Nat.card Ω) * (Nat.log 2 (Nat.card Ω) + 1) / 2 := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x⟩⟩
  · have : Subsingleton G := ⟨fun a b => eq_of_smul_eq_smul fun c : Ω => isEmptyElim c⟩
    rw [Nat.card_unique, Nat.primeFactors_one, Finset.card_empty]
    exact Nat.zero_le _
  · have h := card_primeFactors_le_of_odd (normalCore_stabilizer_eq_bot (G := G) x) hodd
    rwa [index_stabilizer_of_transitive] at h

end OddOrder

/-! ### 4. Characteristically simple groups and minimal normal subgroups -/

section CharSimple

variable {G : Type u} [Group G]

private def CharSimple (N : Type u) [Group N] : Prop :=
  ∀ C : Subgroup N, C.Characteristic → C = ⊥ ∨ C = ⊤

private structure IsMinNormal (M : Subgroup G) : Prop where
  normal : M.Normal
  ne_bot : M ≠ ⊥
  min : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ M → K = M

private theorem exists_isMinNormal [Finite G] [Nontrivial G] : ∃ M : Subgroup G, IsMinNormal M := by
  classical
  have hex : ∃ n, ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ Nat.card M = n :=
    ⟨_, ⊤, inferInstance, top_ne_bot, rfl⟩
  obtain ⟨M, hMn, hMb, hMc⟩ := Nat.find_spec hex
  refine ⟨M, ⟨hMn, hMb, fun K hKn hKb hKM => ?_⟩⟩
  exact eq_of_le_of_card_ge hKM (hMc ▸ Nat.find_min' hex ⟨K, hKn, hKb, rfl⟩)

private theorem IsMinNormal.charSimple {M : Subgroup G} (hM : IsMinNormal M) : CharSimple M := by
  intro C hC
  have := hM.normal
  have hCn : (C.map M.subtype).Normal := inferInstance
  by_cases hb : C.map M.subtype = ⊥
  · exact Or.inl ((map_eq_bot_iff_of_injective C M.subtype_injective).mp hb)
  · right
    have h := hM.min _ hCn hb (map_subtype_le C)
    apply map_injective M.subtype_injective
    rw [h, ← MonoidHom.range_eq_map, range_subtype]

private theorem IsMinNormal.map {M : Subgroup G} (hM : IsMinNormal M) (σ : MulAut G) :
    IsMinNormal (M.map σ.toMonoidHom) where
  normal := hM.normal.map _ σ.surjective
  ne_bot := fun h => hM.ne_bot ((map_eq_bot_iff_of_injective _ σ.injective).mp h)
  min K hKn hKb hK := by
    have hmc : (K.comap σ.toMonoidHom).map σ.toMonoidHom = K :=
      map_comap_eq_self_of_surjective (f := σ.toMonoidHom) σ.surjective K
    have hEq := hM.min (K.comap σ.toMonoidHom) (hKn.comap _)
      (fun h => hKb (by rw [← hmc, h, Subgroup.map_bot]))
      (fun x hx => by obtain ⟨y, hy, hyx⟩ := hK hx; rwa [← σ.injective hyx])
    rw [← hmc, hEq]

private theorem iSup_map_mulAut_eq_top (hc : CharSimple G) {M : Subgroup G} (hM : M ≠ ⊥) :
    ⨆ σ : MulAut G, M.map σ.toMonoidHom = ⊤ := by
  set L := ⨆ σ : MulAut G, M.map σ.toMonoidHom
  have hchar : L.Characteristic := by
    rw [characteristic_iff_map_eq]
    intro τ
    rw [Subgroup.map_iSup]
    simp_rw [map_map]
    exact (Equiv.mulLeft τ).iSup_comp (g := fun σ : MulAut G => M.map σ.toMonoidHom)
  rcases hc L hchar with h | h
  · exfalso
    apply hM
    rw [eq_bot_iff, ← h]
    have h1 : M.map (1 : MulAut G).toMonoidHom = M := by ext x; simp
    exact h1.symm.le.trans (le_iSup (fun σ : MulAut G => M.map σ.toMonoidHom) 1)
  · exact h

private theorem comm_of_charSimple_comm_normal (hc : CharSimple G)
    {M : Subgroup G} (hM : IsMinNormal M) (hab : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) :
    ∀ a b : G, a * b = b * a := by
  have hcent : (⊤ : Subgroup G) ≤ centralizer (M : Set G) := by
    rw [← iSup_map_mulAut_eq_top hc hM.ne_bot]
    refine iSup_le fun τ b hb a ha => ?_
    set M' := M.map τ.toMonoidHom
    have hτ := hM.map τ
    have := hM.normal
    have := hτ.normal
    by_cases hinf : M ⊓ M' = ⊥
    · have hcomm : a * b * a⁻¹ * b⁻¹ ∈ M ⊓ M' :=
        ⟨by simpa [mul_assoc] using M.mul_mem ha (hM.normal.conj_mem _ (M.inv_mem ha) b),
          M'.mul_mem (hτ.normal.conj_mem _ hb a) (M'.inv_mem hb)⟩
      rw [hinf, mem_bot, mul_assoc (a * b), ← mul_inv_rev, mul_inv_eq_one] at hcomm
      exact hcomm
    · have hEq := (hM.min _ inferInstance hinf inf_le_left).symm.trans
        (hτ.min _ inferInstance hinf inf_le_right)
      exact hab a ha b (hEq ▸ hb)
  have hMle : M ≤ center G := fun a ha => mem_center_iff.mpr fun b => (hcent (mem_top b) a ha).symm
  have hctop : center G = ⊤ := (hc (center G) inferInstance).resolve_left fun h =>
    hM.ne_bot (le_bot_iff.mp (h ▸ hMle))
  exact fun a b => mem_center_iff.mp (hctop.symm ▸ mem_top b) a

private theorem compA_eq_empty_of_charSimple {N : Type u} [Group N] [Finite N]
    (hc : CharSimple N) (hnc : ∃ a b : N, a * b ≠ b * a) : compA N = ∅ := by
  induction hn : Nat.card N using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    have : Nontrivial N := let ⟨a, b, h⟩ := hnc; ⟨⟨a, b, fun e => h (e ▸ rfl)⟩⟩
    obtain ⟨M, hM⟩ := exists_isMinNormal (G := N)
    have hnorm : ∀ σ : MulAut N, (M.map σ.toMonoidHom).Normal := fun σ => (hM.map σ).normal
    by_cases hab : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a
    · exact let ⟨a, b, hab'⟩ := hnc; absurd (comm_of_charSimple_comm_normal hc hM hab a b) hab'
    · push Not at hab
      obtain ⟨a, ha, b, hb, hab⟩ := hab
      by_cases hMt : M = ⊤
      · have : IsSimpleGroup N := ⟨fun K hK =>
          by_cases Or.inl fun hKb => Or.inr (hMt ▸ hM.min K hK hKb (hMt ▸ le_top))⟩
        exact compA_eq_empty_of_isSimpleGroup ⟨a, b, hab⟩
      · have hcard : Nat.card M < n :=
          hn ▸ (card_lt_of_lt (lt_top_iff_ne_top.mpr hMt)).trans_eq card_top
        have hM0 : compA M = ∅ := ih _ hcard hM.charSimple
          ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩ rfl
        have h := compA_subset_iUnion_of_iSup (fun σ : MulAut N => M.map σ.toMonoidHom)
          (iSup_map_mulAut_eq_top hc hM.ne_bot)
        refine Set.eq_empty_of_subset_empty (h.trans (Set.iUnion_subset fun σ => ?_))
        rw [← compA_eq_of_mulEquiv (M.equivMapOfInjective σ.toMonoidHom σ.injective), hM0]

end CharSimple

/-! ### 5. Short generating lists and minimal normal subgroups of quasi-preprimitive groups -/

section GeneratorsAndMinNormal

variable {G : Type u} {Ω : Type v} [Group G]

private theorem exists_list_closure_sup_eq_top [Finite G] (K : Subgroup G) :
    ∃ l : List G, closure ((K : Set G) ∪ {x | x ∈ l}) = ⊤ ∧
      2 ^ l.length * Nat.card K ≤ Nat.card G := by
  induction h : Nat.card G - Nat.card K using Nat.strong_induction_on generalizing K with
  | _ m ih =>
    by_cases hK : K = ⊤
    · exact ⟨[], by simp [hK], by simp [hK]⟩
    · obtain ⟨g, hg⟩ : ∃ g, g ∉ K := by
        by_contra hall
        push Not at hall
        exact hK (eq_top_iff.mpr fun x _ => hall x)
      set K' := closure ((K : Set G) ∪ {g})
      have hKK' : K < K' := lt_of_le_of_ne (fun _ hx => subset_closure (Or.inl hx)) fun he =>
        hg (he ▸ subset_closure (Or.inr rfl))
      have hlt := card_lt_of_lt hKK'
      have hle' : Nat.card K' ≤ Nat.card G := card_le_card_group K'
      obtain ⟨l', hl', hc'⟩ := ih (Nat.card G - Nat.card K') (by omega) K' rfl
      have hgen : closure ((K : Set G) ∪ {x | x ∈ g :: l'}) = ⊤ := by
        have hset : ({x | x ∈ g :: l'} : Set G) = {g} ∪ {x | x ∈ l'} :=
          Set.ext fun _ => List.mem_cons
        rw [hset, ← Set.union_assoc, closure_union]
        rw [show closure ((K : Set G) ∪ {g}) = closure (K' : Set G) from (closure_eq K').symm,
          ← closure_union, hl']
      obtain ⟨c, hc⟩ := card_dvd_of_le hKK'.le
      have hc2 : 2 ≤ c := by nlinarith
      refine ⟨g :: l', hgen, ?_⟩
      calc 2 ^ (g :: l').length * Nat.card K = 2 ^ l'.length * (2 * Nat.card K) := by
            rw [List.length_cons, pow_succ]; ring
        _ ≤ 2 ^ l'.length * Nat.card K' := Nat.mul_le_mul_left _ (by rw [hc]; nlinarith)
        _ ≤ Nat.card G := hc'

private theorem exists_list_closure_eq_top [Finite G] :
    ∃ l : List G, closure {x | x ∈ l} = ⊤ ∧ l.length ≤ Nat.log 2 (Nat.card G) := by
  obtain ⟨l, hl, hc⟩ := exists_list_closure_sup_eq_top (⊥ : Subgroup G)
  refine ⟨l, ?_, ?_⟩
  · rw [← hl, coe_bot, closure_union, closure_singleton_one, bot_sup_eq]
  · rw [card_bot, mul_one] at hc
    exact Nat.le_log_of_pow_le Nat.one_lt_two hc

/-- A nontrivial normal subgroup of a faithful quasi-preprimitive group acts transitively.
Used downstream by `Pyber/Lemma12` for tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`. -/
theorem isPretransitive_of_normal [MulAction G Ω] [IsQuasiPreprimitive G Ω] [FaithfulSMul G Ω]
    {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) : IsPretransitive N Ω := by
  apply IsQuasiPreprimitive.isPretransitive_of_normal
  intro h
  apply hN
  rw [eq_bot_iff]
  intro n hn
  rw [mem_bot]
  refine eq_of_smul_eq_smul (α := Ω) fun a => ?_
  have ha : a ∈ fixedPoints N Ω := h ▸ Set.mem_univ a
  rw [one_smul]
  exact ha ⟨n, hn⟩

private theorem stabilizer_eq_bot_of_comm [MulAction G Ω] [FaithfulSMul G Ω] {N : Subgroup G}
    [IsPretransitive N Ω] (hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (x : Ω) :
    stabilizer N x = ⊥ := by
  rw [eq_bot_iff]
  intro n hn
  rw [mem_bot]
  apply Subtype.ext
  refine eq_of_smul_eq_smul (α := Ω) fun a => ?_
  obtain ⟨m, rfl⟩ := exists_smul_eq N x a
  change (n : G) • (m : G) • x = (1 : G) • (m : G) • x
  rw [one_smul, ← mul_smul, hc n n.property m m.property, mul_smul]
  exact congrArg _ hn

private theorem conj_injective [MulAction G Ω] [FaithfulSMul G Ω] {N : Subgroup G}
    [IsPretransitive N Ω] (x : Ω) {l : List G} (hl : closure {a | a ∈ l} = N)
    {g g' : G} (hg : g ∈ stabilizer G x) (hg' : g' ∈ stabilizer G x)
    (h : ∀ a ∈ l, g * a * g⁻¹ = g' * a * g'⁻¹) : g = g' := by
  set k := g'⁻¹ * g
  have hk : N ≤ centralizer ({k} : Set G) := by
    rw [← hl, closure_le]
    rintro a ha _ rfl
    calc k * a = g'⁻¹ * (g * a * g⁻¹) * g := by simp only [k]; group
      _ = g'⁻¹ * (g' * a * g'⁻¹) * g := by rw [h a ha]
      _ = a * k := by simp only [k]; group
  have hkx : k • x = x := by rw [show k = g'⁻¹ * g from rfl, mul_smul, hg, inv_smul_eq_iff, hg']
  have hk1 : k = 1 := eq_of_smul_eq_smul (α := Ω) fun a => by
    obtain ⟨n, rfl⟩ := exists_smul_eq N x a
    change k • (n : G) • x = (1 : G) • (n : G) • x
    rw [one_smul, ← mul_smul, hk n.property k rfl, mul_smul, hkx]
  exact (inv_mul_eq_one.mp hk1).symm

private theorem card_le_of_comm [Finite G] [MulAction G Ω] [IsQuasiPreprimitive G Ω]
    [FaithfulSMul G Ω] {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥)
    (hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    Nat.card G ≤ Nat.card Ω ^ (Nat.log 2 (Nat.card Ω) + 1) := by
  have ⟨x⟩ : Nonempty Ω := not_isEmpty_iff.mp fun _ =>
    have : Subsingleton G := ⟨fun _ _ => eq_of_smul_eq_smul fun c : Ω => isEmptyElim c⟩
    hN (Subsingleton.elim _ _)
  have : Nonempty Ω := ⟨x⟩
  have : Finite Ω := Finite.of_surjective (fun g : G => g • x) (MulAction.exists_smul_eq G x)
  have := isPretransitive_of_normal (G := G) (Ω := Ω) hN
  have hcard : Nat.card N = Nat.card Ω := by
    have h := card_mul_index (stabilizer N x)
    rwa [index_stabilizer_of_transitive, stabilizer_eq_bot_of_comm hc x, card_bot, one_mul,
      eq_comm] at h
  obtain ⟨l, hl, hlen⟩ := exists_list_closure_eq_top (G := N)
  have hl' : closure {a | a ∈ l.map N.subtype} = N := by
    have hmap := congrArg (map N.subtype) hl
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, range_subtype] at hmap
    exact (congrArg closure (by ext a; simp)).trans hmap
  set F : stabilizer G x → (Fin l.length → N) := fun g i => MulAut.conjNormal (g : G) (l.get i)
  have hF : Function.Injective F := fun g g' he => Subtype.ext <|
    conj_injective x hl' g.property g'.property fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, rfl⟩ := List.get_of_mem hb
      simpa [F] using congrArg Subtype.val (congrFun he i)
  have h1 : Nat.card (stabilizer G x) ≤ Nat.card Ω ^ l.length := by
    simpa [Nat.card_fun, Nat.card_eq_fintype_card, hcard] using Nat.card_le_card_of_injective F hF
  have h2 : Nat.card (stabilizer G x) ≤ Nat.card Ω ^ Nat.log 2 (Nat.card Ω) :=
    h1.trans (Nat.pow_le_pow_right Nat.card_pos (hcard ▸ hlen))
  rw [← card_mul_index (stabilizer G x), index_stabilizer_of_transitive, pow_succ]
  exact Nat.mul_le_mul_right _ h2

private theorem compA_subset_of_noncomm [Finite G] [MulAction G Ω] [IsQuasiPreprimitive G Ω]
    [FaithfulSMul G Ω] {N : Subgroup G} (hN : IsMinNormal N) (hnc : ∃ a b : N, a * b ≠ b * a)
    (x : Ω) : compA G ⊆ compA (stabilizer G x) := by
  have := hN.normal
  have := isPretransitive_of_normal (G := G) (Ω := Ω) hN.ne_bot
  rw [compA_eq_union_of_normal N, compA_eq_empty_of_charSimple hN.charSimple hnc, Set.empty_union]
  refine compA_subset_of_surjective ((QuotientGroup.mk' N).comp (stabilizer G x).subtype)
    fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨n, hn⟩ := exists_smul_eq N x (g • x)
  refine ⟨⟨(n : G)⁻¹ * g, ?_⟩, ?_⟩
  · rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact hn.symm
  rw [MonoidHom.comp_apply, coe_subtype, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq]
  simpa [show ((n : G)⁻¹ * g)⁻¹ * g = g⁻¹ * n * g⁻¹⁻¹ by group] using
    hN.normal.conj_mem _ n.property g⁻¹

/-- Minimal-normal dichotomy feeding the primitive reduction in `Theorem7.lean`: for a finite
faithful quasi-preprimitive group `G` on `Ω`, either `|G| ≤ |Ω| ^ (Nat.log 2 |Ω| + 1)` or
`compA G ⊆ compA (stabilizer G x)`. -/
theorem card_le_or_compA_subset [Finite G] [MulAction G Ω] [IsQuasiPreprimitive G Ω]
    [FaithfulSMul G Ω] (x : Ω) :
    Nat.card G ≤ Nat.card Ω ^ (Nat.log 2 (Nat.card Ω) + 1) ∨
      compA G ⊆ compA (stabilizer G x) := by
  rcases subsingleton_or_nontrivial G with _ | _
  · exact Or.inr (by simp)
  obtain ⟨N, hN⟩ := exists_isMinNormal (G := G)
  have := hN.normal
  by_cases hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a
  · exact Or.inl (card_le_of_comm hN.ne_bot hc)
  · push Not at hc
    obtain ⟨a, ha, b, hb, hab⟩ := hc
    exact Or.inr
      (compA_subset_of_noncomm hN ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩ x)

end GeneratorsAndMinNormal

end Cslib.GroupTheory.Perm.Pyber
