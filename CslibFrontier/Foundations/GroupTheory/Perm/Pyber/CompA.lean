/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.CompositionFactors
public import CslibFrontier.Foundations.GroupTheory.Perm.WielandtSuborbit
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IsSubnormal

import CslibFrontier.Foundations.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.CompleteLattice.Finset

/-!
# Abelian Composition Factors and Suborbit Reductions for Pyber's Theorem 7

This module is an intermediate prerequisite step toward Babai's quasipolynomial graph isomorphism
algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It defines the set `compA G` of prime orders of abelian composition
factors of a group `G` directly atop `Cslib.GroupTheory.IsCompFactor` (`CompositionFactors.lean`)
and develops the closure properties, normal-subgroup family bounds, core-free quotient action
bridges, and self-paired Wielandt suborbit reduction (reusing
`Cslib.GroupTheory.Perm.wielandt_suborbit_compFactors_stabilizer` from `WielandtSuborbit.lean`)
needed for Pyber's CFSG-free Theorem 7.

## Main definitions

* `Cslib.GroupTheory.Perm.Pyber.compA`: the set of primes `p` such that
  `Multiplicative (ZMod p)` is a composition factor of `G`.
* `Cslib.GroupTheory.Perm.Pyber.permQuotientEquiv`: isomorphism from `G` onto the permutation group
  induced on `G ⧸ H` when `H` is core-free.

## Main results

* `Cslib.GroupTheory.Perm.Pyber.compA_eq_union_of_normal`: exact extension split
  `compA G = compA N ∪ compA (G ⧸ N)` for normal `N ≤ G`.
* `Cslib.GroupTheory.Perm.Pyber.mem_compA_iff_exists_subnormal_relIndex`: equivalence between
  `compA G` and prime-index subnormal sections of `G`.
* `Cslib.GroupTheory.Perm.Pyber.compA_sdiff_subset`: prime-divisor strengthening of Pyber's
  Proposition 3, `compA G \ compA H ⊆ (H.index).primeFactors` (implying
  `|(compA G \ compA H)| ≤ Nat.log 2 H.index`).
* `Cslib.GroupTheory.Perm.Pyber.compA_subset_iUnion_of_iInf`, `compA_subset_iUnion_of_iSup`:
  subdirect-product (Pyber's Proposition 6) and normal-join bounds on `compA` for arbitrary
  indexed families of normal subgroups.
* `Cslib.GroupTheory.Perm.Pyber.compA_stabilizer_subset_of_selfPaired`: Wielandt's self-paired
  suborbit corollary `compA G_x ⊆ compA P ∪ compA P_y` derived directly from `WielandtSuborbit`.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  specifically
  [lean/GraphIso/Pyber/CompA.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/CompA.lean),
  [lean/GraphIso/Pyber/Families.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Families.lean),
  [lean/GraphIso/Pyber/Bridge.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Bridge.lean),
  and
  [lean/GraphIso/Pyber/Wielandt.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Wielandt.lean).
  Modified per Apache-2.0 Section 4(b): redefined `compA` directly atop
  `Cslib.GroupTheory.IsCompFactor`, proved its equivalence with subnormal prime-index sections,
  reused `Nat.card_primeFactors_le_log` from `CslibFrontier.Foundations.Data.Nat.Totient`,
  replaced custom faithfulness with Mathlib's `FaithfulSMul`, replaced the bespoke residual and
  Wielandt development with `Cslib.GroupTheory.Perm.wielandt_suborbit_compFactors_stabilizer`,
  dropped redundant finiteness hypotheses, generalized statements to arbitrary universes, and
  added scoped `simp`/`grind` APIs.
* László Pyber (2017), *A CFSG-free analysis of Babai's quasipolynomial GI-algorithm*,
  `arXiv:1605.08266v2`, Proposition 3 (strengthened here from the `< log₂ [G : H]` count bound to
  the prime-divisor inclusion `compA G \ compA H ⊆ (H.index).primeFactors`) and Proposition 6.
* [Babai2017GraphIsomorphism]; [DixonMortimer1996].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm.Pyber

open Subgroup MulAction Cslib.GroupTheory
open Cslib.GroupTheory.JordanHolderAndSchurZassenhaus

universe u v

/-! ### 1. Definition and basic closure properties of `compA` -/

/-- The set of primes occurring as orders of abelian composition factors of `G`, defined via
`Cslib.GroupTheory.IsCompFactor (Multiplicative (ZMod p)) G`. -/
@[expose] def compA (G : Type u) [Group G] : Set ℕ :=
  {p | p.Prime ∧ IsCompFactor (Multiplicative (ZMod p)) G}

/-- Membership characterization for `compA G`. -/
@[simp, scoped grind =]
theorem mem_compA {G : Type u} [Group G] {p : ℕ} :
    p ∈ compA G ↔ p.Prime ∧ IsCompFactor (Multiplicative (ZMod p)) G :=
  Iff.rfl

section Basic

variable {G : Type u} {G' : Type v} [Group G] [Group G']

/-- Every prime in `compA G` divides `Nat.card G`. -/
theorem compA_subset_primeFactors [Finite G] : compA G ⊆ ↑(Nat.card G).primeFactors := by
  rintro p ⟨hp, hS⟩
  have hne : NeZero p := ⟨hp.ne_zero⟩
  rw [Finset.mem_coe, Nat.mem_primeFactors]
  have hdvd : p ∣ Nat.card G := by
    have h := hS.card_dvd
    simpa only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using h
  exact ⟨hp, hdvd, Nat.card_pos.ne'⟩

/-- `compA G` is finite for every group `G` (by Jordan-Holder uniqueness of composition series). -/
theorem compA_finite : (compA G).Finite := by
  rcases Set.eq_empty_or_nonempty (compA G) with h | ⟨p₀, -, s₀, -, hs₀, -⟩
  · exact h ▸ Set.finite_empty
  · refine (Set.finite_range fun j : Fin s₀.series.length => Nat.card (s₀.factor j)).subset ?_
    rintro p ⟨hp, s, i, hs, ⟨e⟩⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨σ, hσ⟩ := jordan_holder_uniqueness s s₀ hs hs₀
    refine ⟨σ i, ?_⟩
    dsimp only
    rw [← Nat.card_congr (e.trans (hσ i).some).toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]

/-- The number of abelian composition-factor primes of `G` is at most `ω(|G|)`. -/
theorem ncard_compA_le_card_primeFactors [Finite G] :
    (compA G).ncard ≤ (Nat.card G).primeFactors.card :=
  (Set.ncard_le_ncard compA_subset_primeFactors (Finset.finite_toSet _)).trans
    (Set.ncard_coe_finset _).le

/-- The number of abelian composition-factor primes of `G` is at most `Nat.log 2 (Nat.card G)`. -/
theorem ncard_compA_le [Finite G] : (compA G).ncard ≤ Nat.log 2 (Nat.card G) :=
  ncard_compA_le_card_primeFactors.trans (Nat.card_primeFactors_le_log _)

scoped grind_pattern ncard_compA_le => (compA G).ncard

/-- A subsingleton group has no abelian composition factors. -/
@[simp, scoped grind =]
theorem compA_eq_empty_of_subsingleton [Subsingleton G] : compA G = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hS⟩ => hS.not_subsingleton

/-- `compA` is invariant under group isomorphisms. -/
theorem compA_eq_of_mulEquiv (e : G ≃* G') : compA G = compA G' := by
  ext p
  simp only [mem_compA, isCompFactor_of_mulEquiv e]

/-- The top subgroup has the same abelian composition factors as `G`. -/
@[simp, scoped grind =]
theorem compA_top : compA (⊤ : Subgroup G) = compA G :=
  compA_eq_of_mulEquiv (Subgroup.topEquiv (G := G))

/-- Exact extension split: for a normal subgroup `N` of a finite group `G`,
`compA G = compA N ∪ compA (G ⧸ N)`. -/
theorem compA_eq_union_of_normal [Finite G] (N : Subgroup G) [N.Normal] :
    compA G = compA N ∪ compA (G ⧸ N) := by
  ext p
  simp only [mem_compA, Set.mem_union, isCompFactor_of_normal_or_quotient N, and_or_left]

/-- Every abelian composition factor of a normal subgroup `N` belongs to `compA G`. -/
theorem compA_subset_of_normal [Finite G] (N : Subgroup G) [N.Normal] :
    compA N ⊆ compA G := by
  rw [compA_eq_union_of_normal N]
  exact Set.subset_union_left

/-- Every abelian composition factor of a quotient `G ⧸ N` belongs to `compA G`. -/
theorem compA_quotient_subset [Finite G] (N : Subgroup G) [N.Normal] :
    compA (G ⧸ N) ⊆ compA G := by
  rw [compA_eq_union_of_normal N]
  exact Set.subset_union_right

/-- Surjective homomorphisms only shrink `compA`. -/
theorem compA_subset_of_surjective [Finite G] (f : G →* G') (hf : Function.Surjective f) :
    compA G' ⊆ compA G := fun _ ⟨hp, hS⟩ =>
  ⟨hp, (isCompFactor_of_surjective_iff hf).mpr (Or.inr hS)⟩

/-- Every abelian composition factor of a subnormal subgroup belongs to `compA G`. -/
theorem compA_subset_of_isSubnormal [Finite G] {A : Subgroup G} (hA : A.IsSubnormal) :
    compA A ⊆ compA G := by
  induction hA with
  | top => rw [compA_top]
  | step A K hAK _ hN ih =>
    have hsub : compA A = compA (A.subgroupOf K) :=
      compA_eq_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hAK).symm
    rw [hsub]
    exact (compA_subset_of_normal (A.subgroupOf K)).trans ih

private theorem isSubnormal_map_of_range (f : G →* G') (hr : f.range.IsSubnormal) {A : Subgroup G}
    (hA : A.IsSubnormal) : (A.map f).IsSubnormal := by
  have h := (hA.map f.rangeRestrict_surjective).trans' hr
  rwa [map_map, MonoidHom.subtype_comp_rangeRestrict] at h

private theorem compA_subset_union_of_hom [Finite G] [Finite G'] (f : G →* G')
    (hr : f.range.IsSubnormal) : compA G ⊆ compA f.ker ∪ compA G' := by
  rw [compA_eq_union_of_normal f.ker]
  refine Set.union_subset_union_right _ ?_
  rw [compA_eq_of_mulEquiv (QuotientGroup.quotientKerEquivRange f)]
  exact compA_subset_of_isSubnormal hr

/-- A group of prime order `p` has `p ∈ compA G`. -/
theorem mem_compA_of_prime_card {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) : p ∈ compA G := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsSimpleGroup G := isSimpleGroup_of_prime_card hcard
  obtain ⟨s, hs, hlen, hfac⟩ := exists_composition_subnormalChain_of_isSimpleGroup G
  let i : Fin s.series.length := ⟨0, by omega⟩
  have hZ : Nat.card (Multiplicative (ZMod p)) = p := by
    simpa only [Nat.card_congr Multiplicative.toAdd] using Nat.card_zmod p
  let e : Multiplicative (ZMod p) ≃* G := mulEquivOfPrimeCardEq hZ hcard
  exact ⟨hp, s, i, hs, ⟨e.trans (hfac i).some.symm⟩⟩

/-- A normal subgroup of prime index `p` puts `p` in `compA G`. -/
theorem mem_compA_of_index [Finite G] {N : Subgroup G} [N.Normal] {p : ℕ} (hp : p.Prime)
    (h : N.index = p) : p ∈ compA G :=
  compA_quotient_subset N (mem_compA_of_prime_card hp h)

/-- A nonabelian simple group has no abelian composition factors. -/
theorem compA_eq_empty_of_isSimpleGroup [IsSimpleGroup G]
    (hnc : ∃ a b : G, a * b ≠ b * a) : compA G = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p ⟨_, s₀, i₀, hs₀, ⟨e₀⟩⟩ => ?_
  obtain ⟨s, hs, -, hfac⟩ := exists_composition_subnormalChain_of_isSimpleGroup G
  obtain ⟨σ, hσ⟩ := jordan_holder_uniqueness s₀ s hs₀ hs
  let eG : Multiplicative (ZMod p) ≃* G := (e₀.trans (hσ i₀).some).trans (hfac (σ i₀)).some
  obtain ⟨a, b, hab⟩ := hnc
  refine hab ?_
  calc a * b = eG (eG.symm a * eG.symm b) := by
          rw [map_mul, eG.apply_symm_apply, eG.apply_symm_apply]
    _ = eG (eG.symm b * eG.symm a) := by rw [mul_comm]
    _ = b * a := by rw [map_mul, eG.apply_symm_apply, eG.apply_symm_apply]

end Basic

/-! ### 2. Subnormal-section characterization and Pyber's Proposition 3 -/

section Index

variable {G : Type u} [Group G]

private theorem subnormalChain_isSubnormal (s : SubnormalChain G) (k : Fin (s.series.length + 1)) :
    (s.series k).IsSubnormal := by
  suffices ∀ d (j : Fin (s.series.length + 1)), s.series.length - j.val = d →
      (s.series j).IsSubnormal from this (s.series.length - k.val) k rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have hlast : j = Fin.last s.series.length := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hlast, show s.series (Fin.last s.series.length) = ⊤ from s.last_eq_top]
    exact IsSubnormal.top
  | succ d ih =>
    intro j hj
    let j' : Fin s.series.length := ⟨j.val, by omega⟩
    have hsucc : (s.series j'.succ).IsSubnormal := ih j'.succ (by dsimp [j']; omega)
    have ⟨hle, hnorm⟩ := s.series.step j'
    have hj_eq : j'.castSucc = j := Fin.ext rfl
    exact hj_eq ▸ IsSubnormal.step _ _ hle hsucc hnorm

/-- Equivalence between `compA G` (via `IsCompFactor`) and the existence of a subnormal section of
prime index `p`. -/
theorem mem_compA_iff_exists_subnormal_relIndex [Finite G] {p : ℕ} :
    p ∈ compA G ↔ p.Prime ∧ ∃ A B : Subgroup G, A.IsSubnormal ∧ B ≤ A ∧
      (B.subgroupOf A).Normal ∧ B.relIndex A = p := by
  constructor
  · rintro ⟨hp, s, i, -, ⟨e⟩⟩
    have ⟨hle, hnorm⟩ := s.series.step i
    refine ⟨hp, s.series i.succ, s.series i.castSucc,
      subnormalChain_isSubnormal s i.succ, hle, hnorm, ?_⟩
    have hne : NeZero p := ⟨hp.ne_zero⟩
    change (s.series i.castSucc).relIndex (s.series i.succ) = p
    rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr e.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rintro ⟨hp, A, B, hA, -, hN, hidx⟩
    exact compA_subset_of_isSubnormal hA (mem_compA_of_index hp hidx)

private theorem normal_comap_pair {G' : Type v} [Group G'] (f : G →* G') {A B : Subgroup G'}
    (hBA : B ≤ A) (hN : (B.subgroupOf A).Normal) : ((B.comap f).subgroupOf (A.comap f)).Normal := by
  rw [normal_subgroupOf_iff_le_normalizer (comap_mono hBA)]
  rw [normal_subgroupOf_iff_le_normalizer hBA] at hN
  exact (comap_mono hN).trans (le_normalizer_comap f)

/-- When `K` is normal and `K ⊔ H = M`, `[K : H ∩ K] = [M : H]`. -/
theorem relIndex_eq_of_sup_eq {H M K : Subgroup G} [K.Normal] (h : K ⊔ H = M) :
    H.relIndex K = H.relIndex M := by
  subst h
  let f : K ⧸ H.subgroupOf K → ↥(K ⊔ H) ⧸ H.subgroupOf (K ⊔ H) :=
    Quotient.lift (fun k : K => QuotientGroup.mk (⟨k.val, mem_sup_left k.property⟩ : ↥(K ⊔ H)))
      fun a b hab => QuotientGroup.eq.mpr (by
        simpa [QuotientGroup.leftRel_apply, mem_subgroupOf] using hab)
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact QuotientGroup.eq.mpr (by simpa [f, QuotientGroup.eq, mem_subgroupOf] using hab)
  · rintro ⟨⟨m, hm⟩⟩
    obtain ⟨k, hk, h', hh', rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hm
    refine ⟨QuotientGroup.mk ⟨k, hk⟩, QuotientGroup.eq.mpr ?_⟩
    change (k⁻¹ * (k * h') : G) ∈ H
    simpa [mul_assoc] using hh'

private theorem relIndex_dvd_index_of_isSubnormal (H : Subgroup G) {A : Subgroup G}
    (hA : A.IsSubnormal) : H.relIndex A ∣ H.index := by
  induction hA with
  | top => rw [relIndex_top_right]
  | step A K hAK _ hN ih =>
    have h : (H.subgroupOf K).relIndex (A.subgroupOf K) ∣ (H.subgroupOf K).index :=
      relIndex_eq_of_sup_eq (H := H.subgroupOf K) (K := A.subgroupOf K) rfl ▸
        relIndex_dvd_index_of_le le_sup_right
    rw [relIndex_subgroupOf hAK] at h
    exact h.trans ih

/-- Prime-divisor strengthening of Pyber's Proposition 3 (`arXiv:1605.08266v2`): for every subgroup
`H` of a finite group `G`, `compA G \ compA H ⊆ (H.index).primeFactors` (implying
`|(compA G \ compA H)| ≤ Nat.log 2 H.index`, strengthening the `< log₂ [G : H]` count bound). -/
theorem compA_sdiff_subset [Finite G] (H : Subgroup G) :
    compA G \ compA H ⊆ ↑H.index.primeFactors := by
  rintro p ⟨hpG, hnot⟩
  obtain ⟨hp, A, B, hA, hBA, hN, hidx⟩ := mem_compA_iff_exists_subnormal_relIndex.mp hpG
  rw [Finset.mem_coe, Nat.mem_primeFactors]
  refine ⟨hp, ?_, index_ne_zero_of_finite⟩
  by_contra hpd
  apply hnot
  rw [mem_compA_iff_exists_subnormal_relIndex]
  refine ⟨hp, A.subgroupOf H, B.subgroupOf H, hA.subgroupOf, comap_mono hBA,
    normal_comap_pair H.subtype hBA hN, ?_⟩
  rw [show (B.subgroupOf H).relIndex (A.subgroupOf H) = B.relIndex ((A.subgroupOf H).map H.subtype)
    from relIndex_comap B H.subtype (A.subgroupOf H), subgroupOf_map_subtype]
  have hx : B.relIndex (A ⊓ H) ∣ p := by
    have := hN
    have h := relIndex_dvd_index_of_normal (H := B.subgroupOf A) ((A ⊓ H).subgroupOf A)
    rwa [relIndex_subgroupOf inf_le_left, ← relIndex, hidx] at h
  have hpx : p ∣ B.relIndex (A ⊓ H) * H.relIndex A := by
    have h1 := relIndex_inf_mul_relIndex B H A
    have h2 := relIndex_mul_relIndex (B ⊓ H) B A inf_le_left hBA
    rw [← h2, hidx, inf_comm H A] at h1
    rw [h1]
    exact dvd_mul_left p _
  have hcop : ¬ p ∣ H.relIndex A := fun h =>
    hpd (h.trans (relIndex_dvd_index_of_isSubnormal H hA))
  exact Nat.dvd_antisymm hx ((hp.dvd_mul.mp hpx).resolve_right hcop)

end Index

/-! ### 3. Families of normal subgroups and characteristically simple groups -/

section Families

variable {G : Type u} [Group G]

private theorem compA_subset_biUnion_of_ker {ι : Type*} {Q : ι → Type v} [∀ i, Group (Q i)]
    [∀ i, Finite (Q i)] (s : Finset ι) {G : Type u} [Group G] [Finite G] (f : ∀ i, G →* Q i)
    (hr : ∀ i ∈ s, (f i).range.IsSubnormal) (hk : ⨅ i ∈ s, (f i).ker = ⊥) :
    compA G ⊆ ⋃ i ∈ s, compA (Q i) := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top] at hk
    have : Subsingleton G := ⟨fun a b => by
      have ha : a ∈ (⊥ : Subgroup G) := hk ▸ mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := hk ▸ mem_top b
      rw [mem_bot] at ha hb
      rw [ha, hb]⟩
    simp
  | insert j s _ ih =>
    rw [Finset.iInf_insert] at hk
    rw [Finset.set_biUnion_insert]
    refine (compA_subset_union_of_hom (f j) (hr j (Finset.mem_insert_self j s))).trans ?_
    refine Set.union_subset (Set.subset_union_of_subset_right ?_ _) Set.subset_union_left
    set K := (f j).ker
    refine ih (fun i => (f i).comp K.subtype) (fun i hi => ?_) ?_
    · rw [MonoidHom.range_comp, range_subtype]
      exact isSubnormal_map_of_range (f i) (hr i (Finset.mem_insert_of_mem hi))
        (Normal.isSubnormal inferInstance)
    · have hk' : (⨅ i ∈ s, (f i).ker).subgroupOf K = ⊥ := by
        rw [subgroupOf_eq_bot, disjoint_iff, inf_comm, hk]
      rw [← hk', subgroupOf, comap_iInf]
      congr 1
      ext i
      rw [comap_iInf]
      rfl

private theorem exists_finset_range_eq [Finite G] {ι : Type*} (N : ι → Subgroup G) :
    ∃ s : Finset ι, ∀ i, ∃ j ∈ s, N j = N i := by
  classical
  have hfin : (Set.range N).Finite := Set.toFinite (Set.range N)
  refine ⟨hfin.toFinset.attach.image fun K => (hfin.mem_toFinset.mp K.property).choose, fun i => ?_⟩
  have hi : N i ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨i, rfl⟩
  exact ⟨(hfin.mem_toFinset.mp hi).choose,
    Finset.mem_image.mpr ⟨⟨N i, hi⟩, Finset.mem_attach _ _, rfl⟩,
    (hfin.mem_toFinset.mp hi).choose_spec⟩

/-- Pyber's Proposition 6 (subdirect products): if `⨅ i, N i = ⊥` for any indexed family of normal
subgroups of a finite group `G`, then `compA G ⊆ ⋃ i, compA (G ⧸ N i)`. -/
theorem compA_subset_iUnion_of_iInf [Finite G] {ι : Type*} (N : ι → Subgroup G)
    [∀ i, (N i).Normal] (h : ⨅ i, N i = ⊥) : compA G ⊆ ⋃ i, compA (G ⧸ N i) := by
  obtain ⟨s, hs⟩ := exists_finset_range_eq N
  have hinf : (⨅ j ∈ s, (QuotientGroup.mk' (N j)).ker) = ⊥ := by
    simp only [QuotientGroup.ker_mk']
    refine le_antisymm ?_ bot_le
    rw [← h]
    exact le_iInf fun i => let ⟨j, hj, hEq⟩ := hs i; hEq ▸ biInf_le N hj
  have h' := compA_subset_biUnion_of_ker (Q := fun i => G ⧸ N i) s
    (fun i => QuotientGroup.mk' (N i))
    (fun i _ => by rw [QuotientGroup.range_mk']; exact IsSubnormal.top) hinf
  exact h'.trans (Set.iUnion₂_subset fun i _ => Set.subset_iUnion (fun i => compA (G ⧸ N i)) i)

/-- Join bound with one normal summand: `compA (H ⊔ L) ⊆ compA L ∪ compA H`. -/
theorem compA_sup_subset [Finite G] (H L : Subgroup G) [L.Normal] :
    compA ↥(H ⊔ L) ⊆ compA L ∪ compA H := by
  rw [compA_eq_union_of_normal (L.subgroupOf (H ⊔ L))]
  refine Set.union_subset_union ?_ ?_
  · rw [compA_eq_of_mulEquiv (subgroupOfEquivOfLe le_sup_right)]
  · rw [← compA_eq_of_mulEquiv (QuotientGroup.quotientInfEquivProdNormalQuotient H L)]
    exact compA_quotient_subset _

private theorem compA_biSup_subset [Finite G] {ι : Type*} (s : Finset ι) (N : ι → Subgroup G)
    [∀ i, (N i).Normal] : compA ↥(⨆ i ∈ s, N i) ⊆ ⋃ i ∈ s, compA (N i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (⨆ i ∈ (∅ : Finset ι), N i) = ⊥ := by simp
    rw [e, compA_eq_empty_of_subsingleton]
    exact Set.empty_subset _
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert]
    have hL : (⨆ i ∈ s, N i).Normal := biSup_normal _ N fun i _ => inferInstance
    rw [Finset.iSup_insert j s N]
    exact (compA_sup_subset (N j) _).trans
      (Set.union_subset (ih.trans Set.subset_union_right) Set.subset_union_left)

/-- If any indexed family of normal subgroups of a finite group `G` joins to `⊤`, then
`compA G ⊆ ⋃ i, compA (N i)`. -/
theorem compA_subset_iUnion_of_iSup [Finite G] {ι : Type*} (N : ι → Subgroup G)
    [∀ i, (N i).Normal] (h : ⨆ i, N i = ⊤) : compA G ⊆ ⋃ i, compA (N i) := by
  obtain ⟨s, hs⟩ := exists_finset_range_eq N
  have e : (⨆ j ∈ s, N j) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← h]
    exact iSup_le fun i => let ⟨j, hj, hEq⟩ := hs i; hEq ▸ le_biSup N hj
  have h' := compA_biSup_subset s N
  rw [e, compA_top] at h'
  exact h'.trans (Set.iUnion₂_subset fun i _ => Set.subset_iUnion (fun i => compA (N i)) i)

end Families

/-! ### 4. Core-free subgroups, permutation bridges, and Wielandt's suborbit corollary -/

section CoreFree

variable {G : Type u} {Ω : Type v} [Group G]

/-- A point stabilizer of a faithful transitive action is core-free. -/
theorem normalCore_stabilizer_eq_bot [MulAction G Ω] [IsPretransitive G Ω] [FaithfulSMul G Ω]
    (x : Ω) : (stabilizer G x).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_bot]
  apply eq_of_smul_eq_smul (α := Ω)
  intro a
  obtain ⟨h, rfl⟩ := exists_smul_eq G x a
  have h1 : h⁻¹ * g * h⁻¹⁻¹ ∈ stabilizer G x := hg h⁻¹
  rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_inv, inv_smul_eq_iff] at h1
  rwa [one_smul]

/-- The action of `G` on `G ⧸ H` is faithful whenever `H` is core-free. -/
theorem faithfulSMul_quotient {H : Subgroup G} (hc : H.normalCore = ⊥) :
    FaithfulSMul G (G ⧸ H) := by
  refine ⟨fun {g₁ g₂} h => ?_⟩
  have hk : g₂⁻¹ * g₁ ∈ (MulAction.toPermHom G (G ⧸ H)).ker := by
    rw [MonoidHom.mem_ker]
    refine Equiv.Perm.ext fun q => ?_
    change (g₂⁻¹ * g₁) • q = q
    rw [mul_smul, inv_smul_eq_iff]
    exact h q
  rw [← normalCore_eq_ker, hc, mem_bot] at hk
  exact (inv_mul_eq_one.mp hk).symm

/-- `G ⧸ H` is nontrivial whenever `H ≠ ⊤`. -/
theorem nontrivial_quotient {H : Subgroup G} (hH : H ≠ ⊤) : Nontrivial (G ⧸ H) := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hH (eq_top_iff.mpr fun x _ => hall x)
  exact ⟨⟨(g : G ⧸ H), ((1 : G) : G ⧸ H), by rwa [Ne, QuotientGroup.eq, mul_one, inv_mem_iff]⟩⟩

/-- The action of `G` on `G ⧸ H` is preprimitive whenever `H` is maximal (`IsCoatom H`). -/
theorem isPreprimitive_quotient {H : Subgroup G} (hH : IsCoatom H) :
    IsPreprimitive G (G ⧸ H) := by
  have := nontrivial_quotient hH.left
  rw [← isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ H), stabilizer_quotient]
  exact hH

/-- The image of `L` in `G ⧸ L.normalCore` is core-free. -/
theorem normalCore_map_mk (L : Subgroup G) :
    (L.map (QuotientGroup.mk' L.normalCore)).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective L.normalCore c
  rw [mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  intro h
  obtain ⟨l, hl, he⟩ := mem_map.mp (hc (QuotientGroup.mk' L.normalCore h))
  rw [← map_inv, ← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq] at he
  have h1 := mul_mem hl (L.normalCore_le he)
  rwa [← mul_assoc, mul_inv_cancel, one_mul] at h1

/-- The image of `L` in `G ⧸ L.normalCore` has index equal to `L.index`. -/
theorem index_map_mk (L : Subgroup G) :
    (L.map (QuotientGroup.mk' L.normalCore)).index = L.index :=
  index_map_eq _ (QuotientGroup.mk'_surjective _) (by
    rw [QuotientGroup.ker_mk']
    exact L.normalCore_le)

/-- For core-free `H` and normal `K`, every prime dividing `|K|` divides `|K ⧸ core_K(H ∩ K)|`. -/
theorem primeFactors_card_subset [Finite G] {H K : Subgroup G} [K.Normal]
    (hc : H.normalCore = ⊥) :
    (Nat.card K).primeFactors ⊆ (Nat.card (K ⧸ (H.subgroupOf K).normalCore)).primeFactors := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  obtain ⟨hpp, hd, -⟩ := hp
  have := Fact.mk hpp
  obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' p hd
  have hk1 : (k : G) ∉ H.normalCore := by
    rw [hc, mem_bot]
    intro h
    rw [show k = 1 from Subtype.ext h, orderOf_one] at hk
    exact hpp.one_lt.ne hk
  obtain ⟨g, hg⟩ : ∃ g : G, g * k * g⁻¹ ∉ H := by
    by_contra hall
    push Not at hall
    exact hk1 hall
  set k' := MulAut.conjNormal g k
  have hk' : orderOf k' = p :=
    (orderOf_injective (MulAut.conjNormal g).toMonoidHom (MulAut.conjNormal g).injective k).trans hk
  set q := QuotientGroup.mk' (H.subgroupOf K).normalCore
  have hq : orderOf (q k') = p := by
    rcases hpp.eq_one_or_self_of_dvd _ (hk' ▸ orderOf_map_dvd q k') with h1 | h1
    · rw [orderOf_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
      exact absurd (mem_subgroupOf.mp ((H.subgroupOf K).normalCore_le h1)) hg
    · exact h1
  exact ⟨hpp, hq ▸ orderOf_dvd_natCard (q k'), Nat.card_pos.ne'⟩

/-- For core-free `H` and normal `K`, `compA K ⊆ compA (K ⧸ core_K(H ∩ K))`. -/
theorem compA_subset_compA_quot [Finite G] {H K : Subgroup G} [K.Normal]
    (hc : H.normalCore = ⊥) : compA K ⊆ compA (K ⧸ (H.subgroupOf K).normalCore) := by
  set J := (H.subgroupOf K).normalCore
  set N : G → Subgroup K := fun g => J.map (MulAut.conjNormal g).toMonoidHom
  have hN : ∀ g, (N g).Normal := fun g =>
    Normal.map inferInstance _ (MulAut.conjNormal g).surjective
  have hi : ⨅ g, N g = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_bot]
    have hx' : (x : G) ∈ H.normalCore := by
      intro g
      have h1 := mem_iInf.mp hx g⁻¹
      rw [mem_map_equiv] at h1
      have h2 := mem_subgroupOf.mp ((H.subgroupOf K).normalCore_le h1)
      rwa [MulAut.conjNormal_symm_apply, inv_inv] at h2
    rw [hc, mem_bot] at hx'
    exact Subtype.ext hx'
  refine (compA_subset_iUnion_of_iInf N hi).trans (Set.iUnion_subset fun g => ?_)
  rw [compA_eq_of_mulEquiv (QuotientGroup.congr J (N g) (MulAut.conjNormal g) rfl).symm]

/-- If `M` covers a core-free subgroup `H` and `K ≤ M` is normal and nontrivial, then
`K ⊔ H = M`. -/
theorem sup_eq_of_covBy {H M K : Subgroup G} [K.Normal] (hcov : H ⋖ M) (hKM : K ≤ M)
    (hc : H.normalCore = ⊥) (hK : K ≠ ⊥) : K ⊔ H = M := by
  rcases hcov.eq_or_eq le_sup_right (sup_le hKM hcov.le) with h | h
  · refine absurd ?_ hK
    rw [eq_bot_iff, ← hc, normal_le_normalCore]
    exact h ▸ le_sup_left
  · exact h

/-- Every finite proper non-maximal subgroup `H` is covered by some proper subgroup `M`. -/
theorem exists_covBy_ne_top [Finite G] {H : Subgroup G} (htop : H ≠ ⊤) (hmax : ¬IsCoatom H) :
    ∃ M : Subgroup G, H ⋖ M ∧ M ≠ ⊤ := by
  classical
  have hex : ∃ n, ∃ M : Subgroup G, H < M ∧ M ≠ ⊤ ∧ Nat.card M = n := by
    obtain ⟨M, hHM, hM⟩ : ∃ M, H < M ∧ M ≠ ⊤ := by
      by_contra hall
      push Not at hall
      exact hmax ⟨htop, hall⟩
    exact ⟨_, M, hHM, hM, rfl⟩
  obtain ⟨M, hHM, hM, hcard⟩ := Nat.find_spec hex
  refine ⟨M, ⟨hHM, fun c hHc hcM => ?_⟩, hM⟩
  exact Nat.find_min hex (hcard ▸ card_lt_of_lt hcM) ⟨c, hHc, ne_top_of_lt hcM, rfl⟩

private theorem isPretransitive_toPermHom_range [MulAction G Ω] [IsPretransitive G Ω] :
    IsPretransitive (toPermHom G Ω).range Ω :=
  ⟨fun a b => by
    obtain ⟨g, hg⟩ := exists_smul_eq G a b
    exact ⟨⟨toPermHom G Ω g, ⟨g, rfl⟩⟩, hg⟩⟩

/-- The image of a preprimitive action in `Equiv.Perm Ω` acts preprimitively on `Ω`. -/
theorem isPreprimitive_toPermHom_range [MulAction G Ω] [IsPreprimitive G Ω] :
    IsPreprimitive (toPermHom G Ω).range Ω := by
  have := isPretransitive_toPermHom_range (G := G) (Ω := Ω)
  refine ⟨fun {B} hB => IsPreprimitive.isTrivialBlock_of_isBlock (G := G) ?_⟩
  intro g₁ g₂ hne
  let a₁ : (toPermHom G Ω).range := ⟨toPermHom G Ω g₁, ⟨g₁, rfl⟩⟩
  let a₂ : (toPermHom G Ω).range := ⟨toPermHom G Ω g₂, ⟨g₂, rfl⟩⟩
  exact hB (g₁ := a₁) (g₂ := a₂) hne

/-- The induced action of `G_x` on `suborbit G x y` is transitive. -/
theorem isPretransitive_suborbitActionHom_range {α : Type u} (G : Subgroup (Equiv.Perm α))
    (x y : α) : IsPretransitive (suborbitActionHom G x y).range (suborbit G x y) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨g₁, hg₁x, hg₁y⟩ := (mem_suborbit_iff G x y a.val).mp a.property
  obtain ⟨g₂, hg₂x, hg₂y⟩ := (mem_suborbit_iff G x y b.val).mp b.property
  let h : stabilizer G x := ⟨g₂ * g₁⁻¹, by
    change (g₂ * g₁⁻¹) • x = x
    rw [mul_smul, inv_smul_eq_iff.mpr hg₁x.symm, hg₂x]⟩
  let σ : (suborbitActionHom G x y).range := ⟨suborbitActionHom G x y h, ⟨h, rfl⟩⟩
  refine ⟨σ, Subtype.ext ?_⟩
  have happly : (σ • a).val = h.val • a.val := suborbitActionHom_apply G x y h a
  rw [happly]
  change (g₂ * g₁⁻¹) • a.val = b.val
  rw [mul_smul, inv_smul_eq_iff.mpr hg₁y.symm, hg₂y]

/-- For a core-free subgroup `H ≤ G`, `G` is isomorphic to the permutation group it induces on
`G ⧸ H`. -/
noncomputable def permQuotientEquiv {H : Subgroup G} (hc : H.normalCore = ⊥) :
    G ≃* (toPermHom G (G ⧸ H)).range :=
  MulEquiv.ofBijective (toPermHom G (G ⧸ H)).rangeRestrict
    ⟨fun _ _ h => by
      have hinj : Function.Injective (toPermHom G (G ⧸ H)) :=
        (MonoidHom.ker_eq_bot_iff _).mp (by rw [← normalCore_eq_ker, hc])
      exact hinj (congrArg Subtype.val h),
     (toPermHom G (G ⧸ H)).rangeRestrict_surjective⟩

/-- Evaluation formula for `permQuotientEquiv`. -/
@[simp, scoped grind =]
theorem permQuotientEquiv_smul {H : Subgroup G} (hc : H.normalCore = ⊥) (g : G) (q : G ⧸ H) :
    permQuotientEquiv hc g • q = g • q := by
  dsimp [permQuotientEquiv]
  rfl

/-- For core-free `H ≤ G`, `H` is isomorphic to the base-coset stabilizer of the induced
permutation group on `G ⧸ H`. -/
theorem stabilizer_permQuotient_equiv {H : Subgroup G} (hc : H.normalCore = ⊥) :
    Nonempty (H ≃* stabilizer (toPermHom G (G ⧸ H)).range ((1 : G) : G ⧸ H)) := by
  let e := permQuotientEquiv hc
  have hmap : H.map e.toMonoidHom = stabilizer (toPermHom G (G ⧸ H)).range ((1 : G) : G ⧸ H) := by
    ext σ
    rw [mem_map_equiv, mem_stabilizer_iff]
    have hsmul : σ • ((1 : G) : G ⧸ H) = e.symm σ • ((1 : G) : G ⧸ H) := by
      have := permQuotientEquiv_smul hc (e.symm σ) ((1 : G) : G ⧸ H)
      rwa [e.apply_symm_apply] at this
    rw [hsmul, ← mem_stabilizer_iff, stabilizer_quotient]
  exact ⟨(H.equivMapOfInjective e.toMonoidHom e.injective).trans (MulEquiv.subgroupCongr hmap)⟩

/-- Self-paired form of Wielandt's suborbit corollary for `compA`: for a finite preprimitive
permutation group `G ≤ Equiv.Perm α`, distinct `x, y : α`, and a self-paired orbital
`y ∈ pairedSuborbit G x y`, `compA G_x ⊆ compA P ∪ compA P_y`, where `P` is the image of `G_x`
on `suborbit G x y` and `P_y` is the stabilizer of `y` in `P`. -/
theorem compA_stabilizer_subset_of_selfPaired {α : Type u} [Finite α]
    (G : Subgroup (Equiv.Perm α)) [IsPreprimitive G α]
    {x y : α} (hxy : x ≠ y) (hsp : y ∈ pairedSuborbit G x y) :
    compA (stabilizer G x) ⊆
      compA (suborbitActionHom G x y).range ∪
        compA (stabilizer (suborbitActionHom G x y).range
          (⟨y, mem_orbit_self y⟩ : suborbit G x y)) := by
  set P := (suborbitActionHom G x y).range
  set y' : suborbit G x y := ⟨y, mem_orbit_self y⟩
  have hrange : (twoPointSuborbitActionHom G x y).range = (stabilizer P y').map P.subtype := by
    ext σ
    simp only [MonoidHom.mem_range, Subgroup.mem_map, mem_stabilizer_iff, coe_subtype]
    constructor
    · rintro ⟨⟨g, hgx, hgy⟩, rfl⟩
      refine ⟨⟨suborbitActionHom G x y ⟨g, hgx⟩, ⟨⟨g, hgx⟩, rfl⟩⟩, ?_, ?_⟩
      · exact Subtype.ext (by
          simpa only [Subgroup.smul_def, Equiv.Perm.smul_def, suborbitActionHom_apply] using
            (mem_stabilizer_iff.mp hgy))
      · exact Equiv.ext fun z =>
          Subtype.ext (by simp [suborbitActionHom_apply, twoPointSuborbitActionHom_apply])
    · rintro ⟨⟨σ', ⟨⟨g, hgx⟩, rfl⟩⟩, hσy, rfl⟩
      have hgy : g • y = y := by
        simpa only [Subgroup.smul_def, Equiv.Perm.smul_def, suborbitActionHom_apply] using
          congrArg Subtype.val hσy
      refine ⟨⟨g, hgx, hgy⟩, Equiv.ext fun z => ?_⟩
      exact Subtype.ext (by simp [suborbitActionHom_apply, twoPointSuborbitActionHom_apply])
  have heq_sub : Nonempty ((twoPointSuborbitActionHom G x y).range ≃* stabilizer P y') :=
    ⟨(MulEquiv.subgroupCongr hrange).trans
      ((stabilizer P y').equivMapOfInjective P.subtype Subtype.coe_injective).symm⟩
  obtain ⟨g₀, hg₀y, hg₀x⟩ := (mem_pairedSuborbit_iff G x y y).mp hsp
  have hpair_eq : pairedSuborbit G x y = suborbit G x y := by
    rw [pairedSuborbit_eq_orbit G hg₀x, inv_smul_eq_iff.mpr hg₀y.symm, suborbit]
  have hker_eq :
      (twoPointPairedSuborbitActionHom G x y y).ker = (twoPointSuborbitActionHom G x y).ker := by
    rw [ker_twoPointPairedSuborbitActionHom, ker_twoPointSuborbitActionHom,
      pairedSuborbitKernel, suborbitKernel, hpair_eq]
  have heq_pair :
      Nonempty ((twoPointPairedSuborbitActionHom G x y y).range ≃* stabilizer P y') :=
    ⟨(QuotientGroup.quotientKerEquivRange _).symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq hker_eq).trans <|
        (QuotientGroup.quotientKerEquivRange _).trans heq_sub.some⟩
  rintro p ⟨hp, hS⟩
  rcases wielandt_suborbit_compFactors_stabilizer G hxy.symm hsp hS with h1 | h2 | h3
  · exact Or.inl ⟨hp, h1⟩
  · exact Or.inr ⟨hp, (isCompFactor_of_mulEquiv heq_sub.some).mp h2⟩
  · exact Or.inr ⟨hp, (isCompFactor_of_mulEquiv heq_pair.some).mp h3⟩

end CoreFree

end Cslib.GroupTheory.Perm.Pyber
