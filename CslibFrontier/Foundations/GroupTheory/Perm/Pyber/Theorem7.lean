/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.Pyber.CompA
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Index

import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.GroupTheory.Perm.Pyber.OddOrder
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Linarith

/-!
# Pyber's Theorem 7: CFSG-Free Abelian Composition-Factor Bound

This module is an **unregistered intermediate prerequisite step** toward Babai's quasipolynomial
graph isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]); it formalizes pure finite permutation-group abelian
composition-factor bounds without making any standalone graph-isomorphism algorithmic or
complexity claim (and without adding a registered result entry under `CslibFrontierResults/`).

It proves Pyber's Lemma 8 (imprimitive reduction) and a uniform natural-logarithm form of Pyber's
Theorem 7: for every finite group `G` and core-free subgroup `H ≤ G` of index `n`,

`|(compA H)| ≤ 2 * (Nat.log 2 n) ^ 2 + 1`,

using zero CFSG and zero Feit-Thompson axioms, built directly atop
`Cslib.GroupTheory.IsCompFactor` (`CompositionFactors.lean`) and
`Cslib.GroupTheory.Perm.wielandt_suborbit_compFactors_stabilizer` (`WielandtSuborbit.lean`).

## Relation to Pyber (`arXiv:1605.08266v2`, Theorem 7)

Pyber (2017, `arXiv:1605.08266v2`, Theorem 7) states the strict real-logarithm inequality
`|(compA H)| < 2 * (log₂ n)^2` (for `n > 1`). Because this formalization uses `Nat.log 2 n` and
a non-strict `+ 1` bound, `|(compA H)| ≤ 2 * (Nat.log 2 n) ^ 2 + 1` deviates from Pyber's
statement by being looser by `2` at powers of two `n = 2 ^ k` with `k ≥ 1` (for example `≤ 9`
versus `< 8` at `n = 4`), while holding uniformly at `n = 1` (where `< 2 * 0 ^ 2 = 0` fails) and
remaining sufficient for Pyber's Lemma 12 (`AltQuotientIso`).

## Main results

* `Cslib.GroupTheory.Perm.Pyber.exists_ncard_compA_le`: Pyber's Lemma 8 (imprimitive reduction)
  bounding `(compA H).ncard` via a covering subgroup `H ⋖ M < ⊤`.
* `Cslib.GroupTheory.Perm.Pyber.ncard_compA_le_of_coreFree`: uniform `Nat.log 2` form of Pyber's
  Theorem 7 in abstract core-free subgroup form,
  `(compA H).ncard ≤ 2 * Nat.log 2 H.index ^ 2 + 1`.
* `Cslib.GroupTheory.Perm.Pyber.ncard_compA_stabilizer_le`: point-stabilizer specialization for
  faithful transitive actions.
* `Cslib.GroupTheory.Perm.Pyber.ncard_compA_le_of_transitive`: transitive-group corollary
  `(compA G).ncard ≤ 2 * Nat.log 2 (Nat.card Ω) ^ 2 + Nat.log 2 (Nat.card Ω) + 1`.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  specifically
  [lean/GraphIso/Pyber/Imprimitive.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Imprimitive.lean)
  and
  [lean/GraphIso/Pyber/Theorem7.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Pyber/Theorem7.lean).
  Modified per Apache-2.0 Section 4(b): routed through `Cslib.GroupTheory.IsCompFactor`,
  `WielandtSuborbit`, `Nat.card_primeFactors_le_log` (`Totient.lean`), and `FaithfulSMul`,
  generalized to arbitrary universes, dropped redundant nonemptiness hypotheses, privatized
  file-local helpers, added scoped `grind_pattern` hooks, and added inline boundary witnesses.
* László Pyber (2017), *A CFSG-free analysis of Babai's quasipolynomial GI-algorithm*,
  `arXiv:1605.08266v2`, Theorem 7 (proved here in the uniform `Nat.log 2` form
  `≤ 2 * (Nat.log 2 n) ^ 2 + 1` rather than `< 2 * (log₂ n) ^ 2`) and Lemma 8.
* [Babai2017GraphIsomorphism]; [DixonMortimer1996].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm.Pyber

open Subgroup MulAction

universe u v

/-! ### 1. Pyber's Lemma 8: imprimitive reduction -/

section Imprimitive

private theorem compA_quotient_subgroupOf {G : Type u} [Group G] (H N : Subgroup G) [N.Normal] :
    compA (H ⧸ N.subgroupOf H) = compA (H.map (QuotientGroup.mk' N)) := by
  ext p
  simp only [mem_compA, Cslib.GroupTheory.isCompFactor_map_quotient_equiv]

private theorem compA_subset_union_core {A : Type u} [Group A] [Finite A] (L : Subgroup A) :
    compA L ⊆ compA A ∪ compA (L.map (QuotientGroup.mk' L.normalCore)) := by
  have : (L.normalCore.subgroupOf L).Normal := Normal.subgroupOf inferInstance L
  rw [compA_eq_union_of_normal (L.normalCore.subgroupOf L), compA_quotient_subgroupOf,
    compA_eq_of_mulEquiv (subgroupOfEquivOfLe L.normalCore_le)]
  exact Set.union_subset_union_left _ (compA_subset_of_normal L.normalCore)

private theorem compA_subgroupOf_comm {G : Type u} [Group G] (H K : Subgroup G) :
    compA (K.subgroupOf H) = compA (H.subgroupOf K) := by
  rw [← inf_subgroupOf_right K H, ← inf_subgroupOf_right H K,
    compA_eq_of_mulEquiv (subgroupOfEquivOfLe (inf_le_right : K ⊓ H ≤ H)),
    compA_eq_of_mulEquiv (subgroupOfEquivOfLe (inf_le_right : H ⊓ K ≤ K)), inf_comm]

private theorem compA_subset_of_covBy_core_ne_bot {G : Type u} [Group G] [Finite G]
    {H M : Subgroup G} (hcov : H ⋖ M) (hc : H.normalCore = ⊥) (hK : M.normalCore ≠ ⊥) :
    let K := M.normalCore
    let L := H.subgroupOf K
    let L' := L.map (QuotientGroup.mk' L.normalCore)
    compA H ⊆ (compA L' ∪ ↑(H.relIndex M).primeFactors) ∪
      compA (M.map (QuotientGroup.mk' K)) := by
  intro K L L'
  have hKH : K ⊔ H = M := sup_eq_of_covBy hcov M.normalCore_le hc hK
  have h1 : compA H = compA L ∪ compA (M.map (QuotientGroup.mk' K)) := by
    rw [compA_eq_union_of_normal (K.subgroupOf H), compA_subgroupOf_comm,
      compA_eq_of_mulEquiv (QuotientGroup.quotientInfEquivProdNormalQuotient H K),
      compA_quotient_subgroupOf, sup_comm H K, hKH]
  have h4 : compA (K ⧸ L.normalCore) \ compA L' ⊆ ↑(H.relIndex M).primeFactors := by
    have h := compA_sdiff_subset L'
    rwa [index_map_mk, show L.index = H.relIndex M from relIndex_eq_of_sup_eq hKH] at h
  have hK' : compA K ⊆ compA L' ∪ ↑(H.relIndex M).primeFactors :=
    Set.sdiff_subset_iff.mp ((Set.sdiff_subset_sdiff_left (compA_subset_compA_quot hc)).trans h4)
  rw [h1]
  exact Set.union_subset_union_left _
    ((compA_subset_union_core L).trans (Set.union_subset hK' Set.subset_union_left))

/-- Pyber's Lemma 8 (abstract form): if every core-free subgroup of index `m < n` has
`|(compA H')| ≤ F m`, then a core-free `H` of index `n` that is neither `⊤` nor maximal satisfies
`|(compA H)| ≤ F t + F b + Nat.log 2 b` for some `t, b ≥ 2` with `t * b = n`. -/
theorem exists_ncard_compA_le (F : ℕ → ℕ) {n : ℕ}
    (ih : ∀ m < n, ∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G), H.normalCore = ⊥ →
      H.index = m → (compA H).ncard ≤ F m)
    {G : Type u} [Group G] [Finite G] {H : Subgroup G} (hc : H.normalCore = ⊥) (hn : H.index = n)
    (htop : H ≠ ⊤) (hmax : ¬IsCoatom H) :
    ∃ t b, 2 ≤ t ∧ 2 ≤ b ∧ t * b = n ∧ (compA H).ncard ≤ F t + F b + Nat.log 2 b := by
  obtain ⟨M, hcov, hM⟩ := exists_covBy_ne_top htop hmax
  set t := M.index
  set b := H.relIndex M
  have hbt : b * t = n := hn ▸ relIndex_mul_index hcov.le
  have hb2 : 2 ≤ b :=
    one_lt_index_of_ne_top (H := H.subgroupOf M) fun h => hcov.lt.not_ge (subgroupOf_eq_top.mp h)
  have ht2 : 2 ≤ t := one_lt_index_of_ne_top hM
  have htn : t < n := by rw [← hbt]; nlinarith
  have hbn : b < n := by rw [← hbt]; nlinarith
  refine ⟨t, b, ht2, hb2, mul_comm b t ▸ hbt, ?_⟩
  set K := M.normalCore
  by_cases hK : K = ⊥
  · have hMt := ih t htn G M hK rfl
    set L := H.subgroupOf M
    have hLb := ih b hbn _ (L.map (QuotientGroup.mk' L.normalCore)) (normalCore_map_mk L)
      (by rw [index_map_mk]; rfl)
    have h1 := compA_subset_union_core L
    rw [compA_eq_of_mulEquiv (subgroupOfEquivOfLe hcov.le)] at h1
    have h2 := (Set.ncard_le_ncard h1 (compA_finite.union compA_finite)).trans
      (Set.ncard_union_le _ _)
    omega
  · have hMt := ih t htn (G ⧸ K) (M.map (QuotientGroup.mk' K)) (normalCore_map_mk M)
      (index_map_mk M)
    set L := H.subgroupOf K
    set L' := L.map (QuotientGroup.mk' L.normalCore)
    have hLidx : L.index = b := relIndex_eq_of_sup_eq (sup_eq_of_covBy hcov M.normalCore_le hc hK)
    have hLb := ih b hbn _ L' (normalCore_map_mk L) (by rw [index_map_mk]; exact hLidx)
    have hsub : compA H ⊆ (compA L' ∪ ↑b.primeFactors) ∪ compA (M.map (QuotientGroup.mk' K)) :=
      compA_subset_of_covBy_core_ne_bot hcov hc hK
    have h5 := (Set.ncard_le_ncard hsub
      ((compA_finite.union (Finset.finite_toSet _)).union compA_finite)).trans
      (Set.ncard_union_le _ _)
    have h6 := Set.ncard_union_le (compA L') (↑b.primeFactors : Set ℕ)
    rw [Set.ncard_coe_finset] at h6
    have h7 := Nat.card_primeFactors_le_log b
    omega

end Imprimitive

/-! ### 2. Arithmetic bounds for `F(L) = 2 * L ^ 2 + 1` -/

section Arithmetic

private theorem tri_le_F (L : ℕ) : L * (L + 1) / 2 ≤ 2 * L ^ 2 + 1 := by
  have := two_mul_tri L
  nlinarith

private theorem F_mono {a c : ℕ} (h : a ≤ c) : 2 * a ^ 2 + 1 ≤ 2 * c ^ 2 + 1 := by
  have := Nat.pow_le_pow_left h 2
  omega

private theorem F_mul_add_le {t b m n : ℕ} (ht : 2 ≤ t) (hb : 2 ≤ b) (htb : t * b = m)
    (hmn : m ≤ n) :
    (2 * Nat.log 2 t ^ 2 + 1) + (2 * Nat.log 2 b ^ 2 + 1) + Nat.log 2 b + Nat.log 2 m ≤
      2 * Nat.log 2 n ^ 2 + 1 := by
  have ha : 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have hc : 1 ≤ Nat.log 2 b := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have hs : Nat.log 2 t + Nat.log 2 b ≤ Nat.log 2 m :=
    htb ▸ log_add_log_le (by omega) (by omega)
  have h1 : Nat.log 2 m ^ 2 ≤ Nat.log 2 n ^ 2 :=
    Nat.pow_le_pow_left (Nat.log_mono_right hmn) 2
  have h2 : (Nat.log 2 t + Nat.log 2 b) * (Nat.log 2 t + Nat.log 2 b) ≤
      Nat.log 2 m * Nat.log 2 m := Nat.mul_le_mul hs hs
  nlinarith

private theorem log_pow_lt (m k : ℕ) (hk : k ≠ 0) :
    Nat.log 2 (m ^ k) + 1 ≤ k * (Nat.log 2 m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zero_pow hk, Nat.log_zero_right]
    omega
  · apply Nat.succ_le_of_lt
    apply Nat.log_lt_of_lt_pow (pow_ne_zero _ hm.ne')
    rw [pow_mul']
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two m) hk

private theorem log_pow_le_F {d L : ℕ} (h : Nat.log 2 d ≤ L) :
    Nat.log 2 (d ^ (Nat.log 2 d + 1)) ≤ 2 * L ^ 2 + 1 := by
  have h1 := log_pow_lt d (Nat.log 2 d + 1) (Nat.succ_ne_zero _)
  have h2 : Nat.log 2 d * Nat.log 2 d ≤ L * L := Nat.mul_le_mul h h
  nlinarith

end Arithmetic

/-! ### 3. Pyber's Theorem 7 and its specializations -/

section Theorem7

private theorem compA_subgroup_subset_primeFactors {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : compA H ⊆ ↑(Nat.card G).primeFactors :=
  compA_subset_primeFactors.trans (by
    exact_mod_cast Nat.primeFactors_mono (card_subgroup_dvd_card H) Nat.card_pos.ne')

private theorem ncard_compA_union_stabilizer_le {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [IsPretransitive G Ω] (x : Ω) :
    (compA G ∪ compA (stabilizer G x)).ncard ≤
      (compA (stabilizer G x)).ncard + Nat.log 2 (Nat.card Ω) := by
  have hs : compA G ∪ compA (stabilizer G x) ⊆
      compA (stabilizer G x) ∪ ↑(Nat.card Ω).primeFactors := by
    refine Set.union_subset (Set.sdiff_subset_iff.mp ?_) Set.subset_union_left
    simpa only [index_stabilizer_of_transitive] using compA_sdiff_subset (stabilizer G x)
  have h1 := (Set.ncard_le_ncard hs (compA_finite.union (Finset.finite_toSet _))).trans
    (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at h1
  exact h1.trans (Nat.add_le_add_left (Nat.card_primeFactors_le_log _) _)

private theorem ncard_compA_le_of_imprimitive_suborbit {Δ : Type u} [Finite Δ] {n : ℕ}
    (P : Subgroup (Equiv.Perm Δ)) [IsPretransitive P Δ] (y' : Δ)
    (hprim : ¬IsPreprimitive P Δ) (hdn : Nat.card Δ < n)
    (ih : ∀ m < n, ∀ (G' : Type u) [Group G'] [Finite G'] (H' : Subgroup G'),
      H'.normalCore = ⊥ → H'.index = m → (compA H').ncard ≤ 2 * Nat.log 2 m ^ 2 + 1) :
    (compA P ∪ compA (stabilizer P y')).ncard ≤ 2 * Nat.log 2 n ^ 2 + 1 := by
  have : Nontrivial Δ :=
    not_subsingleton_iff_nontrivial.mp fun _ => hprim IsPreprimitive.of_subsingleton
  have hmaxP : ¬IsCoatom (stabilizer P y') := by rwa [isCoatom_stabilizer_iff_preprimitive]
  have htopP : stabilizer P y' ≠ ⊤ := fun h => by
    obtain ⟨b, hb⟩ := exists_ne y'
    obtain ⟨σ, hσ⟩ := exists_smul_eq P y' b
    exact hb (hσ.symm.trans (mem_stabilizer_iff.mp (h ▸ mem_top σ)))
  obtain ⟨t, b, ht, hb, htb, hle⟩ := exists_ncard_compA_le (fun m => 2 * Nat.log 2 m ^ 2 + 1)
    (fun m hm => ih m (hm.trans hdn))
    (normalCore_stabilizer_eq_bot y') (index_stabilizer_of_transitive P y') htopP hmaxP
  exact (ncard_compA_union_stabilizer_le (G := P) y').trans
    ((Nat.add_le_add_right hle _).trans (F_mul_add_le ht hb htb hdn.le))

private theorem ncard_compA_le_of_primitive_even {G : Type u} [Group G] [Finite G] {H : Subgroup G}
    (hc : H.normalCore = ⊥) (hmax : IsCoatom H) (heven : Even (Nat.card G))
    (ih : ∀ m < H.index, ∀ (G' : Type u) [Group G'] [Finite G'] (H' : Subgroup G'),
      H'.normalCore = ⊥ → H'.index = m → (compA H').ncard ≤ 2 * Nat.log 2 m ^ 2 + 1) :
    (compA H).ncard ≤ 2 * Nat.log 2 H.index ^ 2 + 1 := by
  have := isPreprimitive_quotient hmax
  set G' := (toPermHom G (G ⧸ H)).range
  have : IsPreprimitive G' (G ⧸ H) := isPreprimitive_toPermHom_range
  set x : G ⧸ H := ((1 : G) : G ⧸ H)
  obtain ⟨y, hxy, hsp⟩ := exists_selfPaired_suborbit_of_even hc heven
  have hW := compA_stabilizer_subset_of_selfPaired G' hxy hsp
  rw [compA_eq_of_mulEquiv (stabilizer_permQuotient_equiv hc).some]
  set Δ := suborbit G' x y
  set P := (suborbitActionHom G' x y).range
  set y' : Δ := ⟨y, mem_orbit_self y⟩
  have : IsPretransitive P Δ := isPretransitive_suborbitActionHom_range G' x y
  have hdn : Nat.card Δ < H.index := card_suborbit_lt G' hxy
  have hL : Nat.log 2 (Nat.card Δ) ≤ Nat.log 2 H.index := Nat.log_mono_right hdn.le
  by_cases hprim : IsPreprimitive P Δ
  · rcases card_le_or_compA_subset (G := P) y' with hcard | hsub
    · have hs := Set.union_subset (compA_subset_primeFactors (G := P))
        (compA_subgroup_subset_primeFactors (stabilizer P y'))
      calc (compA (stabilizer G' x)).ncard ≤ (Nat.card P).primeFactors.card :=
            (Set.ncard_le_ncard (hW.trans hs) (Finset.finite_toSet _)).trans
              (Set.ncard_coe_finset _).le
        _ ≤ Nat.log 2 (Nat.card P) := Nat.card_primeFactors_le_log _
        _ ≤ Nat.log 2 (Nat.card Δ ^ (Nat.log 2 (Nat.card Δ) + 1)) := Nat.log_mono_right hcard
        _ ≤ 2 * Nat.log 2 H.index ^ 2 + 1 := log_pow_le_F hL
    · have hPy := ih (Nat.card Δ) hdn P (stabilizer P y') (normalCore_stabilizer_eq_bot y')
        (index_stabilizer_of_transitive P y')
      exact (Set.ncard_le_ncard (hW.trans (Set.union_subset hsub subset_rfl)) compA_finite).trans
        (hPy.trans (F_mono hL))
  · exact (Set.ncard_le_ncard hW (compA_finite.union compA_finite)).trans
      (ncard_compA_le_of_imprimitive_suborbit P y' hprim hdn ih)

/-- Uniform `Nat.log 2` form of **Pyber's Theorem 7** (`arXiv:1605.08266v2`, Theorem 7) in abstract
core-free form: for any finite group `G` and core-free subgroup `H ≤ G`,
`|(compA H)| ≤ 2 * (Nat.log 2 H.index) ^ 2 + 1`. Compared to Pyber's strict bound `< 2 (log₂ n)^2`
(which fails at `n = 1`), this bound is looser by `2` at powers of two `n = 2 ^ k` (`k ≥ 1`, e.g.,
`≤ 9` versus `< 8` at `n = 4`) while holding uniformly for all `n ≥ 1`. -/
theorem ncard_compA_le_of_coreFree {G : Type u} [Group G] [Finite G] {H : Subgroup G}
    (hc : H.normalCore = ⊥) :
    (compA H).ncard ≤ 2 * Nat.log 2 H.index ^ 2 + 1 := by
  induction hn : H.index using Nat.strong_induction_on generalizing G H with
  | _ n ih =>
    subst hn
    by_cases htop : H = ⊤
    · subst htop
      rw [normalCore_eq_self] at hc
      rw [compA_eq_of_mulEquiv (MulEquiv.subgroupCongr hc), compA_eq_empty_of_subsingleton,
        Set.ncard_empty]
      exact Nat.zero_le _
    by_cases hmax : IsCoatom H
    · by_cases hodd : Odd (Nat.card G)
      · have h2 := (Set.ncard_le_ncard (compA_subgroup_subset_primeFactors H)
          (Finset.finite_toSet _)).trans (Set.ncard_coe_finset _).le
        exact h2.trans ((card_primeFactors_le_of_odd hc hodd).trans (tri_le_F _))
      · exact ncard_compA_le_of_primitive_even hc hmax (Nat.not_odd_iff_even.mp hodd)
          fun _ hm _ _ _ _ => ih _ hm
    · obtain ⟨t, b, ht, hb, htb, hle⟩ :=
        exists_ncard_compA_le (fun m => 2 * Nat.log 2 m ^ 2 + 1)
          (fun _ hm _ _ _ _ => ih _ hm) hc rfl htop hmax
      exact hle.trans (le_trans (Nat.le_add_right _ _) (F_mul_add_le ht hb htb le_rfl))

scoped grind_pattern ncard_compA_le_of_coreFree => H.normalCore, H.index

/-- Point-stabilizer form of the uniform `Nat.log 2` **Pyber's Theorem 7** bound
(`ncard_compA_le_of_coreFree`): for any faithful transitive action of a finite group `G` on `Ω`,
`|(compA (stabilizer G x))| ≤ 2 * (Nat.log 2 (Nat.card Ω)) ^ 2 + 1`. -/
theorem ncard_compA_stabilizer_le {G : Type u} {Ω : Type v} [Group G] [Finite G] [MulAction G Ω]
    [IsPretransitive G Ω] [FaithfulSMul G Ω] (x : Ω) :
    (compA (stabilizer G x)).ncard ≤ 2 * Nat.log 2 (Nat.card Ω) ^ 2 + 1 := by
  have h := ncard_compA_le_of_coreFree (normalCore_stabilizer_eq_bot (G := G) x)
  rwa [index_stabilizer_of_transitive] at h

/-- **Transitive-group corollary of `ncard_compA_le_of_coreFree`:** for any faithful transitive
action of a finite group `G` on `Ω`,
`|(compA G)| ≤ 2 * (Nat.log 2 (Nat.card Ω)) ^ 2 + Nat.log 2 (Nat.card Ω) + 1`. -/
theorem ncard_compA_le_of_transitive {G : Type u} {Ω : Type v} [Group G] [Finite G] [MulAction G Ω]
    [IsPretransitive G Ω] [FaithfulSMul G Ω] :
    (compA G).ncard ≤ 2 * Nat.log 2 (Nat.card Ω) ^ 2 + Nat.log 2 (Nat.card Ω) + 1 := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x⟩⟩
  · have : Subsingleton G := ⟨fun a b => eq_of_smul_eq_smul fun c : Ω => isEmptyElim c⟩
    simp
  · have h1 := (Set.ncard_le_ncard Set.subset_union_left (compA_finite.union compA_finite)).trans
      (ncard_compA_union_stabilizer_le (G := G) x)
    have h2 := ncard_compA_stabilizer_le (G := G) x
    omega

end Theorem7

/-! ### 4. Boundary witnesses (`n = 1`, trivial group, `S_2`, `S_3`, `S_4`) -/

section Witnesses

/-- Non-vacuity witness: `2 ∈ compA (Equiv.Perm (Fin 2))`. -/
private example : 2 ∈ compA (Equiv.Perm (Fin 2)) :=
  mem_compA_of_prime_card Nat.prime_two (by simp [Nat.card_eq_fintype_card, Fintype.card_perm])

/-- Boundary witness: trivial group (`n = 1`). -/
private example :
    (compA (⊤ : Subgroup (Equiv.Perm Empty))).ncard ≤
      2 * Nat.log 2 (⊤ : Subgroup (Equiv.Perm Empty)).index ^ 2 + 1 :=
  ncard_compA_le_of_coreFree (Subsingleton.elim _ _)

/-- Boundary witness: transitive permutation group on `Fin 1` (`n = 1`). -/
private example :
    (compA (stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 1))) (0 : Fin 1))).ncard ≤ 1 := by
  have h := ncard_compA_stabilizer_le (G := (⊤ : Subgroup (Equiv.Perm (Fin 1)))) (0 : Fin 1)
  rw [Nat.card_fin] at h
  exact h.trans (by decide)

/-- Boundary witness: point stabilizer of `S_3` (`Fin 3`, bound `2 * (log₂ 3)^2 + 1 = 3`). -/
private example :
    (compA (stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) (0 : Fin 3))).ncard ≤ 3 := by
  have : IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) :=
    ⟨fun a b => ⟨⟨Equiv.swap a b, mem_top _⟩, Equiv.swap_apply_left a b⟩⟩
  have h := ncard_compA_stabilizer_le (G := (⊤ : Subgroup (Equiv.Perm (Fin 3)))) (0 : Fin 3)
  rw [Nat.card_fin] at h
  exact h.trans (by decide)

/-- Boundary witness: point stabilizer of `S_4` (`Fin 4`, bound `2 * (log₂ 4)^2 + 1 = 9`). -/
private example :
    (compA (stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 4))) (0 : Fin 4))).ncard ≤ 9 := by
  have : IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) :=
    ⟨fun a b => ⟨⟨Equiv.swap a b, mem_top _⟩, Equiv.swap_apply_left a b⟩⟩
  have h := ncard_compA_stabilizer_le (G := (⊤ : Subgroup (Equiv.Perm (Fin 4)))) (0 : Fin 4)
  rw [Nat.card_fin] at h
  exact h.trans (by decide)

end Witnesses

end Cslib.GroupTheory.Perm.Pyber
