/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Small-Support Powers and Minimal-Degree Containment in `3`-Transitive Groups

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It establishes the two elementary permutation-group ingredients
underlying the CFSG-free quadratic-in-`log` transitivity bound:

* **Small-support powers (Babai–Seress, 1987):** `exists_pow_support_lt` shows that if a
  permutation `σ : Equiv.Perm α` on `n = Fintype.card α` points satisfies
  `n ^ n < orderOf σ ^ s`, then some nontrivial power `σ ^ m ≠ 1` moves fewer than `s` points.
* **Commutators with overlapping supports:** for `x, y : Equiv.Perm α` with overlap
  `I = x.supportFinset ∩ y.supportFinset`, the commutator `⁅x, y⁆` moves only points in
  `I ∪ I.image x ∪ I.image y` (`supportFinset_commutatorElement_subset`), so
  `#⁅x, y⁆.supportFinset ≤ 3 * #I` (`card_supportFinset_commutatorElement_le`). In particular, if
  `#I = 1`, then `⁅x, y⁆` is a `3`-cycle (`isThreeCycle_commutatorElement`).
* **Minimal-degree containment in `3`-transitive groups:** via double counting on the coset of
  elements fixing `a` and sending `x a` to `b ∉ x.supportFinset` (`exists_mem_card_inter_le`),
  any `3`-transitive subgroup `G ≤ Equiv.Perm α` containing a nontrivial element `x ≠ 1` with
  `6 * #x.supportFinset ≤ Fintype.card α` contains a `3`-cycle (`exists_isThreeCycle_mem`), and
  hence contains `alternatingGroup α` by Jordan's theorem (`alternatingGroup_le_of_support_le`).

## Main results

* `Cslib.GroupTheory.Perm.Transitivity.exists_pow_support_lt`: Babai–Seress small-support power
  lemma from large element order.
* `Cslib.GroupTheory.Perm.Transitivity.supportFinset_commutatorElement_subset`,
  `card_supportFinset_commutatorElement_le`, `sign_commutatorElement`,
  `isThreeCycle_commutatorElement`: support, parity, and `3`-cycle bounds for permutation
  commutators.
* `Cslib.GroupTheory.Perm.Transitivity.exists_mem_map3`, `exists_mem_card_inter_le`,
  `exists_isThreeCycle_mem`, `alternatingGroup_le_of_support_le`: `3`-transitive averaging and
  elementary minimal-degree containment of `alternatingGroup α`.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically the source files
  lean/GraphIso/Wielandt/Power.lean, lean/GraphIso/Wielandt/Commutator.lean, and
  lean/GraphIso/Wielandt/Support.lean.
  Modifications (Apache-2.0 Section 4(b)): consolidated into
  `Cslib.GroupTheory.Perm.Transitivity` on Lean 4.38 (`Equiv.Perm.supportFinset`), replaced the
  custom coprime-product lemma with Mathlib's `Finset.prod_dvd_of_isRelPrime`, dropped the
  redundant `⁅x, y⁆ ≠ 1` hypothesis from `isThreeCycle_commutatorElement` and the auxiliary size
  parameter from `exists_isThreeCycle_mem`, shortened the `3`-transitive averaging proof
  (including direct witnessing of coset nonemptiness via `(a, a', b) ↦ (a, b, a')`), minimized
  `@[expose]` and public imports, and added scoped `grind` rules and boundary witnesses.
* László Babai and Ákos Seress (1987), *On the degree of transitivity of permutation groups: a
  short proof*, J. Combin. Theory Ser. A 45, 310–315.
* [Babai2017GraphIsomorphism]: CFSG-free transitivity bound context (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: multiply transitive groups, minimal degree, and Jordan's theorem.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm.Transitivity

open Equiv Equiv.Perm Finset MulAction
open scoped commutatorElement

/-! ### 1. Small-support powers (Babai–Seress) -/

private theorem ordProj_dvd_of_not_dvd_div {d M p : ℕ} (hp : p.Prime) (hpM : p ∣ M) (hM : M ≠ 0)
    (hd : d ∣ M) (hnd : ¬ d ∣ M / p) : p ^ M.factorization p ∣ d := by
  have hd0 : d ≠ 0 := fun h => hM (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  rw [hp.pow_dvd_iff_le_factorization hd0]
  by_contra hlt
  have hMp : M / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hpM) hp.pos).ne'
  refine hnd ((Nat.factorization_le_iff_dvd hd0 hMp).1 fun r => ?_)
  have hdr := (Nat.factorization_le_iff_dvd hd0 hM).2 hd r
  rw [Nat.factorization_div hpM, Finsupp.coe_tsub, Pi.sub_apply, hp.factorization]
  by_cases hr : r = p
  · subst hr
    simp only [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_apply, ite_eq_right (fun h => (hr h).elim), Nat.sub_zero]
    exact hdr

/-- **Babai–Seress small-support power lemma:** if `σ : Equiv.Perm α` satisfies
`(Fintype.card α) ^ (Fintype.card α) < (orderOf σ) ^ s`, then some nontrivial power `σ ^ m ≠ 1`
moves fewer than `s` points. -/
theorem exists_pow_support_lt {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) {s : ℕ}
    (h : Fintype.card α ^ Fintype.card α < orderOf σ ^ s) :
    ∃ m, σ ^ m ≠ 1 ∧ #(σ ^ m).supportFinset < s := by
  classical
  set n := Fintype.card α
  set M := orderOf σ
  have hM : M ≠ 0 := (orderOf_pos σ).ne'
  set P := M.primeFactors
  let q : ℕ → ℕ := fun p => p ^ M.factorization p
  let ℓ : α → ℕ := fun w => period σ w
  let B : ℕ → Finset α := fun p => univ.filter fun w => q p ∣ ℓ w
  have hpt : ∀ w, ∏ p ∈ P.filter (fun p => q p ∣ ℓ w), q p ≤ n := fun w => by
    have hdvd : ∏ p ∈ P.filter (fun p => q p ∣ ℓ w), q p ∣ ℓ w := by
      refine Finset.prod_dvd_of_isRelPrime (fun p hp r hr hpr => ?_) fun p hp => (mem_filter.1 hp).2
      exact Nat.coprime_iff_isRelPrime.1 (Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1)
        (Nat.prime_of_mem_primeFactors (mem_filter.1 hr).1) hpr)
    have hℓn : ℓ w ≤ n := by
      simp only [ℓ, period_eq_minimalPeriod]
      exact Function.minimalPeriod_le_card
    exact (Nat.le_of_dvd (period_pos_of_orderOf_pos (orderOf_pos σ) w) hdvd).trans hℓn
  have hswap : ∏ p ∈ P, q p ^ #(B p) = ∏ w, ∏ p ∈ P.filter (fun p => q p ∣ ℓ w), q p := by
    have e1 : ∀ p ∈ P, q p ^ #(B p) = ∏ w, if q p ∣ ℓ w then q p else 1 := fun p _ => by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
    rw [prod_congr rfl e1, prod_comm]
    exact prod_congr rfl fun w _ => (prod_filter _ _).symm
  have hprod : ∏ p ∈ P, q p ^ #(B p) ≤ n ^ n := by
    rw [hswap]
    exact (prod_le_prod fun w _ => hpt w).trans_eq (by rw [prod_const, card_univ])
  have hMprod : ∏ p ∈ P, q p = M := Nat.prod_factorization_pow_eq_self hM
  obtain ⟨p, hpP, hps⟩ : ∃ p ∈ P, #(B p) < s := by
    by_contra hcon
    push Not at hcon
    have hle : M ^ s ≤ ∏ p ∈ P, q p ^ #(B p) := by
      rw [← hMprod, ← prod_pow]
      exact prod_le_prod fun p hp =>
        Nat.pow_le_pow_right (Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos) (hcon p hp)
    omega
  have hp := Nat.prime_of_mem_primeFactors hpP
  have hpM := Nat.dvd_of_mem_primeFactors hpP
  refine ⟨M / p, pow_ne_one_of_lt_orderOf
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hpM) hp.pos).ne'
      (Nat.div_lt_self (Nat.pos_of_ne_zero hM) hp.one_lt),
    lt_of_le_of_lt (card_le_card fun w hw => ?_) hps⟩
  rw [mem_supportFinset_iff] at hw
  simp only [B, mem_filter, mem_univ, true_and]
  refine ordProj_dvd_of_not_dvd_div hp hpM hM (period_dvd_orderOf σ w) fun hd => hw ?_
  simpa only [Perm.smul_def] using (pow_smul_eq_iff_period_dvd (m := σ) (a := w) (n := M / p)).2 hd

/-! ### 2. Commutators of permutations with overlapping supports -/

section Commutator

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Support of a commutator:** `⁅x, y⁆.supportFinset ⊆ I ∪ I.image x ∪ I.image y`, where
`I = x.supportFinset ∩ y.supportFinset`. -/
theorem supportFinset_commutatorElement_subset (x y : Perm α) :
    ⁅x, y⁆.supportFinset ⊆ (x.supportFinset ∩ y.supportFinset) ∪
      (x.supportFinset ∩ y.supportFinset).image x ∪
      (x.supportFinset ∩ y.supportFinset).image y := by
  intro w hw
  rw [mem_supportFinset_iff, commutatorElement_def] at hw
  simp only [Perm.coe_mul, Perm.coe_inv, Function.comp_apply] at hw
  simp only [mem_union, mem_image, mem_inter, mem_supportFinset_iff]
  by_cases hxw : x w = w <;> by_cases hyw : y w = w
  · exfalso
    have hyi : y.symm w = w := y.symm_apply_eq.2 hyw.symm
    have hxi : x.symm w = w := x.symm_apply_eq.2 hxw.symm
    rw [hyi, hxi, hyw, hxw] at hw
    exact hw rfl
  · by_cases h2 : x (y.symm w) = y.symm w
    · exfalso
      have h3 : x.symm (y.symm w) = y.symm w := x.symm_apply_eq.2 h2.symm
      rw [h3, Equiv.apply_symm_apply, hxw] at hw
      exact hw rfl
    · refine Or.inr ⟨y.symm w, ⟨h2, fun h => hyw ?_⟩, Equiv.apply_symm_apply _ _⟩
      rw [Equiv.apply_symm_apply] at h
      exact (y.symm_apply_eq.1 h.symm).symm
  · have hyi : y.symm w = w := y.symm_apply_eq.2 hyw.symm
    by_cases h2 : y (x.symm w) = x.symm w
    · exfalso
      rw [hyi, h2, Equiv.apply_symm_apply] at hw
      exact hw rfl
    · refine Or.inl (Or.inr ⟨x.symm w, ⟨fun h => hxw ?_, h2⟩, Equiv.apply_symm_apply _ _⟩)
      rw [Equiv.apply_symm_apply] at h
      exact (x.symm_apply_eq.1 h.symm).symm
  · exact Or.inl (Or.inl ⟨hxw, hyw⟩)

/-- A commutator moves at most three times the size of the support overlap:
`#⁅x, y⁆.supportFinset ≤ 3 * #(x.supportFinset ∩ y.supportFinset)`. -/
theorem card_supportFinset_commutatorElement_le (x y : Perm α) :
    #⁅x, y⁆.supportFinset ≤ 3 * #(x.supportFinset ∩ y.supportFinset) := by
  set I := x.supportFinset ∩ y.supportFinset
  have hsub : #⁅x, y⁆.supportFinset ≤ #(I ∪ I.image x ∪ I.image y) :=
    card_le_card (supportFinset_commutatorElement_subset x y)
  have hu1 := card_union_le (I ∪ I.image x) (I.image y)
  have hu2 := card_union_le I (I.image x)
  have hi1 := card_image_le (s := I) (f := x)
  have hi2 := card_image_le (s := I) (f := y)
  omega

scoped grind_pattern card_supportFinset_commutatorElement_le => ⁅x, y⁆.supportFinset

/-- Every commutator of permutations is even. -/
@[scoped grind =] theorem sign_commutatorElement (x y : Perm α) : sign ⁅x, y⁆ = 1 := by
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)

/-- **A `3`-cycle from a single-point overlap:** if `#(x.supportFinset ∩ y.supportFinset) = 1`,
then `⁅x, y⁆` is a `3`-cycle. -/
theorem isThreeCycle_commutatorElement {x y : Perm α}
    (h1 : #(x.supportFinset ∩ y.supportFinset) = 1) :
    ⁅x, y⁆.IsThreeCycle := by
  obtain ⟨a, ha⟩ := card_eq_one.1 h1
  have hmem : ∀ w, w ∈ x.supportFinset ∧ w ∈ y.supportFinset ↔ w = a := fun w => by
    rw [← mem_inter, ha, mem_singleton]
  have ⟨hax, hay⟩ : a ∈ x.supportFinset ∧ a ∈ y.supportFinset := (hmem a).2 rfl
  have hxa_ny : x a ∉ y.supportFinset := fun h =>
    mem_supportFinset_iff.1 hax ((hmem (x a)).1 ⟨apply_mem_supportFinset.2 hax, h⟩)
  have hya_nx : y a ∉ x.supportFinset := fun h =>
    mem_supportFinset_iff.1 hay ((hmem (y a)).1 ⟨h, apply_mem_supportFinset.2 hay⟩)
  have hne : ⁅x, y⁆ ≠ 1 := fun h => by
    have hcomm := congrArg (fun σ : Perm α => σ a) (commutatorElement_eq_one_iff_mul_comm.1 h)
    simp only [Perm.mul_apply, notMem_supportFinset_iff.1 hxa_ny,
      notMem_supportFinset_iff.1 hya_nx] at hcomm
    exact hxa_ny (hcomm ▸ apply_mem_supportFinset.2 hay)
  have hle := card_supportFinset_commutatorElement_le x y
  have h2 := two_le_card_supportFinset_of_ne_one hne
  rw [← card_supportFinset_eq_three_iff]
  rcases (show #⁅x, y⁆.supportFinset = 2 ∨ #⁅x, y⁆.supportFinset = 3 by omega) with h | h
  · have hs := (card_supportFinset_eq_two.1 h).sign_eq
    rw [sign_commutatorElement] at hs
    exact absurd hs (by decide)
  · exact h

end Commutator

/-! ### 3. Small supports in `3`-transitive groups -/

private def emb3 {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ α :=
  ⟨![a, b, c], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- **`3`-transitivity on triples of points:** any ordered triple of distinct points can be mapped
to any other ordered triple of distinct points by an element of a `3`-transitive subgroup. -/
theorem exists_mem_map3 {α : Type*} (G : Subgroup (Perm α)) [IsMultiplyPretransitive G α 3]
    {a b c a' b' c' : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ g ∈ G, g a = a' ∧ g b = b' ∧ g c = c' := by
  obtain ⟨g, hg⟩ := exists_smul_eq G (emb3 a b c hab hac hbc) (emb3 a' b' c' hab' hac' hbc')
  have he : ∀ i : Fin 3, (g : Perm α) (![a, b, c] i) = ![a', b', c'] i := fun i =>
    congrArg (fun f : Fin 3 ↪ α => f i) hg
  exact ⟨g, g.property, he 0, he 1, he 2⟩

private theorem card_inter_map_eq {α : Type*} [DecidableEq α] (S : Finset α) (h : Perm α) :
    #(S ∩ S.map h.toEmbedding) = #(S.filter fun w => h w ∈ S) := by
  symm
  rw [← card_map h.toEmbedding]
  congr 1
  ext v
  simp only [mem_inter, mem_map, mem_filter, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨w, ⟨hw, hhw⟩, hvw⟩ => ⟨hvw ▸ hhw, w, hw, hvw⟩,
    fun ⟨hv, w, hw, hvw⟩ => ⟨w, ⟨hw, hvw.symm ▸ hv⟩, hvw⟩⟩

section Support

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Averaging lemma in `3`-transitive groups:** for distinct `a, a' ∈ S` and `b ∉ S`, some
`h ∈ G` fixing `a` and sending `a'` to `b` satisfies
`(n - 2) * #{w ∈ S | h w ∈ S} ≤ (n - 2) + (#S - 1) * (#S - 2)`. -/
theorem exists_mem_card_inter_le (G : Subgroup (Perm α)) [IsMultiplyPretransitive G α 3]
    {S : Finset α} {a a' b : α} (ha : a ∈ S) (ha' : a' ∈ S) (hb : b ∉ S) (haa : a ≠ a') :
    ∃ h ∈ G, h a = a ∧ h a' = b ∧
      (Fintype.card α - 2) * #(S.filter fun w => h w ∈ S) ≤
        (Fintype.card α - 2) + (#S - 1) * (#S - 2) := by
  classical
  set n := Fintype.card α
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have ha'b : a' ≠ b := fun h => hb (h ▸ ha')
  set C := (univ : Finset (Perm α)).filter fun h => h ∈ G ∧ h a = a ∧ h a' = b
  have hmemC : ∀ h, h ∈ C ↔ h ∈ G ∧ h a = a ∧ h a' = b := fun h => by
    simp only [C, mem_filter, mem_univ, true_and]
  have hfib (w : α) (hwa : w ≠ a) (hwa' : w ≠ a') (v : α) (hva : v ≠ a) (hvb : v ≠ b) :
      (n - 2) * #(C.filter fun h => h w = v) = #C := by
    have hle (v₁ v₂ : α) (h1a : v₁ ≠ a) (h1b : v₁ ≠ b) (h2a : v₂ ≠ a) (h2b : v₂ ≠ b) :
        #(C.filter fun h => h w = v₁) ≤ #(C.filter fun h => h w = v₂) := by
      obtain ⟨g, hgG, hga, hgb, hgv⟩ :=
        exists_mem_map3 G hab h1a.symm h1b.symm hab h2a.symm h2b.symm
      refine card_le_card_of_injOn (fun h => g * h) (fun h hh => ?_) fun _ _ _ _ => mul_left_cancel
      simp only [mem_coe, mem_filter, hmemC] at hh ⊢
      exact ⟨⟨G.mul_mem hgG hh.1.1, by rw [Perm.mul_apply, hh.1.2.1, hga],
        by rw [Perm.mul_apply, hh.1.2.2, hgb]⟩, by rw [Perm.mul_apply, hh.2, hgv]⟩
    symm
    rw [card_eq_sum_card_fiberwise (f := fun h : Perm α => h w) (t := (univ.erase a).erase b)
        fun h hh => mem_erase.2 ⟨fun e => hwa' (h.injective (e.trans ((hmemC h).1 hh).2.2.symm)),
          mem_erase.2 ⟨fun e => hwa (h.injective (e.trans ((hmemC h).1 hh).2.1.symm)), mem_univ _⟩⟩,
      sum_congr rfl fun v' hv' => by
        simp only [mem_erase, mem_univ, and_true] at hv'
        exact le_antisymm (hle v' v hv'.2 hv'.1 hva hvb) (hle v v' hva hvb hv'.2 hv'.1),
      sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Nat.sub_sub]
  have hcw (w : α) (hw : w ∈ (S.erase a).erase a') :
      (n - 2) * #(C.filter fun h => h w ∈ S) = (#S - 1) * #C := by
    simp only [mem_erase] at hw
    have hbi : C.filter (fun h => h w ∈ S) =
        (S.erase a).biUnion fun v => C.filter fun h => h w = v := by
      ext h
      simp only [mem_filter, mem_biUnion, mem_erase]
      refine ⟨fun ⟨hh, hhw⟩ => ⟨h w, ⟨fun e => hw.2.1 ?_, hhw⟩, hh, rfl⟩,
        fun ⟨_, ⟨_, hv⟩, hh, e⟩ => ⟨hh, e.symm ▸ hv⟩⟩
      exact h.injective (e.trans ((hmemC h).1 hh).2.1.symm)
    rw [hbi, card_biUnion fun v₁ _ v₂ _ hne => disjoint_left.2 fun h h1 h2 =>
        hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2), mul_sum,
      sum_congr rfl fun v hv => hfib w hw.2.1 hw.1 v (mem_erase.1 hv).1
        (fun e => hb (e ▸ (mem_erase.1 hv).2)),
      sum_const, smul_eq_mul, card_erase_of_mem ha]
  have ha'e : a' ∈ S.erase a := mem_erase.2 ⟨haa.symm, ha'⟩
  have htot : (n - 2) * ∑ h ∈ C, #(S.filter fun w => h w ∈ S) =
      #C * ((n - 2) + (#S - 1) * (#S - 2)) := by
    have hswap := sum_comm (s := C) (t := S) (f := fun h w => if h w ∈ S then 1 else 0)
    simp_rw [← card_filter] at hswap
    rw [hswap, ← add_sum_erase S _ ha, ← add_sum_erase (S.erase a) _ ha'e,
      filter_true_of_mem fun h hh => ((hmemC h).1 hh).2.1.symm ▸ ha,
      filter_false_of_mem fun h hh => ((hmemC h).1 hh).2.2.symm ▸ hb,
      card_empty, zero_add, mul_add, mul_sum, sum_congr rfl hcw, sum_const, smul_eq_mul,
      card_erase_of_mem ha'e, card_erase_of_mem ha, Nat.sub_sub]
    ring
  obtain ⟨g₀, hg₀G, hg₀a, hg₀a', -⟩ := exists_mem_map3 G haa hab ha'b hab haa ha'b.symm
  by_contra! hcon
  have hsumlt := sum_lt_sum_of_nonempty (⟨g₀, (hmemC g₀).2 ⟨hg₀G, hg₀a, hg₀a'⟩⟩ : C.Nonempty)
    fun h hh => hcon h ((hmemC h).1 hh).1 ((hmemC h).1 hh).2.1 ((hmemC h).1 hh).2.2
  rw [sum_const, smul_eq_mul, ← mul_sum, htot] at hsumlt
  exact lt_irrefl _ hsumlt

private theorem three_mul_lt {n s k : ℕ} (hs : 2 ≤ s) (h6 : 6 * s ≤ n) (hk : 2 ≤ k)
    (h : (n - 2) * k ≤ (n - 2) + (s - 1) * (s - 2)) : 3 * k < s := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hN : 6 * u + 10 ≤ N := by omega
  have h' : N * j ≤ (u + 1) * u := by
    simp only [Nat.add_sub_cancel, show u + 2 - 1 = u + 1 by omega] at h
    nlinarith
  by_contra hc
  have hj : u ≤ 3 * j + 1 := by omega
  nlinarith

/-- **Small supports yield `3`-cycles:** a `3`-transitive subgroup `G ≤ Equiv.Perm α` containing a
nontrivial permutation `x ≠ 1` with `6 * #x.supportFinset ≤ Fintype.card α` contains a `3`-cycle. -/
theorem exists_isThreeCycle_mem (G : Subgroup (Perm α)) [IsMultiplyPretransitive G α 3]
    {x : Perm α} (hx : x ∈ G) (hx1 : x ≠ 1) (h6 : 6 * #x.supportFinset ≤ Fintype.card α) :
    ∃ g ∈ G, g.IsThreeCycle := by
  induction hs : #x.supportFinset using Nat.strong_induction_on generalizing x with
  | _ s ih =>
    set S := x.supportFinset
    have hs2 : 2 ≤ s := hs ▸ two_le_card_supportFinset_of_ne_one hx1
    obtain ⟨a, ha⟩ : S.Nonempty := card_pos.1 (by omega)
    set a' := x a
    have ha' : a' ∈ S := apply_mem_supportFinset.2 ha
    have haa : a ≠ a' := fun e => (mem_supportFinset_iff.1 ha) e.symm
    obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
      by_contra hcon
      push Not at hcon
      have := card_le_card (show (univ : Finset α) ⊆ S from fun b _ => hcon b)
      rw [card_univ] at this
      omega
    obtain ⟨h, hG, hha, hha', hle⟩ := exists_mem_card_inter_le G ha ha' hb haa
    set y := h * x * h⁻¹
    have hyG : y ∈ G := G.mul_mem (G.mul_mem hG hx) (G.inv_mem hG)
    have hya : y a = b := by
      have hi : h⁻¹ a = a := (Perm.inv_eq_iff_eq).2 hha.symm
      simp only [y, Perm.mul_apply, hi, a', hha']
    have hne : ⁅x, y⁆ ≠ 1 := by
      rw [Ne, commutatorElement_eq_one_iff_mul_comm]
      intro e
      have hact := congrArg (fun σ : Perm α => σ a) e
      simp only [Perm.mul_apply, hya, notMem_supportFinset_iff.1 hb] at hact
      exact haa (y.injective (hact.symm.trans hya.symm)).symm
    have hcG : ⁅x, y⁆ ∈ G := by
      rw [commutatorElement_def]
      exact G.mul_mem (G.mul_mem (G.mul_mem hx hyG) (G.inv_mem hx)) (G.inv_mem hyG)
    set k := #(x.supportFinset ∩ y.supportFinset)
    have hk' : k = #(S.filter fun w => h w ∈ S) := by
      have hsy : y.supportFinset = S.map h.toEmbedding := supportFinset_conj
      rw [show k = #(S ∩ y.supportFinset) from rfl, hsy, card_inter_map_eq]
    have hk1 : 1 ≤ k := card_pos.2
      ⟨a, mem_inter.2 ⟨ha, mem_supportFinset_iff.2 (hya.symm ▸ fun e => hb (e ▸ ha))⟩⟩
    rcases (show k = 1 ∨ 2 ≤ k by omega) with h1 | h2
    · exact ⟨⁅x, y⁆, hcG, isThreeCycle_commutatorElement h1⟩
    · have h3 : 3 * k < s := three_mul_lt hs2 (hs ▸ h6) (hk' ▸ h2) (hs ▸ hk' ▸ hle)
      have hc := card_supportFinset_commutatorElement_le x y
      exact ih #⁅x, y⁆.supportFinset (by omega) hcG hne (by omega) rfl

/-- **Elementary minimal-degree containment:** a `3`-transitive subgroup `G ≤ Equiv.Perm α`
containing a nontrivial permutation `x ≠ 1` with `6 * #x.supportFinset ≤ Fintype.card α` contains
`alternatingGroup α`. -/
theorem alternatingGroup_le_of_support_le (G : Subgroup (Perm α)) [IsMultiplyPretransitive G α 3]
    {x : Perm α} (hx : x ∈ G) (hx1 : x ≠ 1) (h6 : 6 * #x.supportFinset ≤ Fintype.card α) :
    alternatingGroup α ≤ G := by
  obtain ⟨g, hgG, hg⟩ := exists_isThreeCycle_mem G hx hx1 h6
  have h3 : 3 ≤ Nat.card α := by
    rw [Nat.card_eq_fintype_card]
    have hgs := hg.card_supportFinset
    have hgu := card_le_univ g.supportFinset
    omega
  have : IsMultiplyPretransitive G α 2 := isMultiplyPretransitive_of_le (by omega) h3
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (isPreprimitive_of_is_two_pretransitive this) hg hgG

end Support

/-! ### 4. Inline boundary witnesses -/

-- Two transpositions on `Fin 3` sharing one point have a `3`-cycle commutator.
private example : ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆.IsThreeCycle :=
  isThreeCycle_commutatorElement (by decide)

-- Babai–Seress power lemma fires on a transposition in `Perm (Fin 2)` with `s = 3` (`2^2 < 2^3`).
private example :
    ∃ m, (Equiv.swap (0 : Fin 2) 1) ^ m ≠ 1 ∧
      #((Equiv.swap (0 : Fin 2) 1) ^ m).supportFinset < 3 := by
  apply exists_pow_support_lt (Equiv.swap (0 : Fin 2) 1)
  have hord : orderOf (Equiv.swap (0 : Fin 2) 1) = 2 :=
    (Perm.swap_isSwap_iff.2 (by decide)).orderOf
  rw [Fintype.card_fin, hord]
  decide

-- Commutator support bound and parity close via `scoped grind` with `commutatorElement_def`.
private example (x y : Perm (Fin 4)) :
    sign ⁅x, y⁆ = 1 ∧ #⁅x, y⁆.supportFinset ≤ 3 * #(x.supportFinset ∩ y.supportFinset) := by
  grind [commutatorElement_def]

end Cslib.GroupTheory.Perm.Transitivity
