/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Interfaces
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Simple

import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Giant Representations, Subdirect Alternating Quotients, and Subset Colorings

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It formalizes the core alternating-group, subdirect-product, and
colored `t`-subset counting foundations used by Babai's alternating-quotient and local-certificate
machinery:

* **Giant representations and index bounds** ([Babai2017GraphIsomorphism], Section 8.3): a
  homomorphism `φ : G →* Equiv.Perm Λ` is a giant representation (`IsGiant φ`) if
  `alternatingGroup Λ ≤ φ.range`. For `|Λ| ≥ 4`, `alternatingGroup Λ` is nonabelian; for `|Λ| ≥ 5`,
  every proper subgroup of `alternatingGroup Λ` has index at least `|Λ|`, and every subgroup of
  `Equiv.Perm Λ` not containing `alternatingGroup Λ` has index at least `|Λ|` (the minimal-index
  bound used in Corollary 8.3.7).
* **Simple quotients of subdirect products** ([Babai2017GraphIsomorphism], Lemma 8.1.1, proof by
  P. P. Pálfy): if `M : ι → Subgroup G` is a finite family of normal subgroups whose intersection
  lies inside `ker φ` for an epimorphism `φ : G →* S` onto a nonabelian simple group `S`, then
  some `M i` lies in `ker φ` (`exists_le_ker_of_simple_of_le`).
* **Effect of a vertex coloring on `t`-subsets** ([Babai2017GraphIsomorphism], Section 5.2,
  Lemmas 5.2.1-5.2.4): counting bounds on `t`-subsets sharing intersection counts with every color
  class (`SameCounts`, `choose_mul_choose_le`, `card_sameCounts_le`, `card_sameCounts_le_of_le`).

## Main definitions

* `Cslib.GroupTheory.Perm.AltQuotient.IsGiant`: giant representation predicate
  `alternatingGroup Λ ≤ φ.range`.
* `Cslib.GroupTheory.Perm.AltQuotient.SameCounts`: predicate asserting that two subsets have
  identical intersection sizes with every color class of a coloring on `Γ`.

## Main results

* `Cslib.GroupTheory.Perm.AltQuotient.alternatingGroup_nonabelian`, `card_le_index_of_ne_top`,
  `card_le_index_of_not_le`: nonabelianity (`|Λ| ≥ 4`) and minimal-index bounds (`|Λ| ≥ 5`) for
  `alternatingGroup Λ`.
* `Cslib.GroupTheory.Perm.AltQuotient.commutator_top_eq_top_of_simple`,
  `exists_le_ker_of_simple_of_le`: Pálfy's subdirect-product lemma for nonabelian simple
  quotients (Babai Lemma 8.1.1).
* `Cslib.GroupTheory.Perm.AltQuotient.choose_mul_choose_le_four`, `choose_mul_choose_le`,
  `card_sameCounts_le`, `card_sameCounts_le_of_le`: Babai's `t`-subset coloring bounds
  (Section 5.2).
* `Cslib.GroupTheory.Perm.AltQuotient.large_orbit_unique`, `exists_degree`,
  `fixing_transitive_not_two`: uniqueness of large orbits, exact transitivity degree bounded by
  `TransitivityBound`, and fixing `d - 1` points to obtain a transitive non-2-transitive action.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically the source files
  lean/GraphIso/AltQuot/Alternating.lean, lean/GraphIso/AltQuot/Subdirect.lean,
  lean/GraphIso/AltQuot/Subsets.lean, `IsGiant`/`alternatingGroup_nonabelian`/
  `exists_le_ker_of_simple_of_le` from lean/GraphIso/AltQuot/Affected.lean, and the
  transitivity-degree lemmas from lean/GraphIso/Certificates/Cases.lean.
  Modifications (Apache-2.0 Section 4(b)): consolidated into `Cslib.GroupTheory.Perm.AltQuotient`
  on Lean 4.38, generalized `IsGiant` to arbitrary groups `G`, proved
  `exists_le_ker_of_simple_of_le` directly without a quotient reduction, dropped derived
  hypotheses, eliminated `@[expose]`, tightened proof lengths under 60 lines without bare
  non-terminal `simp`, added scoped `simp`/`grind` lemmas, and added boundary witnesses.
* [Babai2017GraphIsomorphism]: Sections 5.2, 8.1, and 8.3 (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: alternating groups and subdirect permutation products.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm.AltQuotient

open Equiv Finset

/-! ### 1. Giant representations and alternating-group index bounds -/

section GiantAndAlt

/-- A group homomorphism `φ : G →* Equiv.Perm Λ` is a **giant representation** if its image
contains `alternatingGroup Λ`. -/
def IsGiant {G : Type*} [Group G] {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (φ : G →* Perm Λ) : Prop :=
  alternatingGroup Λ ≤ φ.range

/-- Characterization of `IsGiant φ`. -/
@[simp, scoped grind =] theorem isGiant_iff {G : Type*} [Group G] {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] (φ : G →* Perm Λ) :
    IsGiant φ ↔ alternatingGroup Λ ≤ φ.range :=
  Iff.rfl

/-- Every surjective homomorphism onto `Equiv.Perm Λ` is a giant representation. -/
theorem IsGiant.of_surjective {G : Type*} [Group G] {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {φ : G →* Perm Λ} (hφ : Function.Surjective φ) : IsGiant φ := by
  rw [isGiant_iff, MonoidHom.range_eq_top.2 hφ]
  exact le_top

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **`Alt(Λ)` is nonabelian** for `|Λ| ≥ 4`. -/
theorem alternatingGroup_nonabelian (h : 4 ≤ Fintype.card Λ) :
    ∃ a b : alternatingGroup Λ, a * b ≠ b * a := by
  let e : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  let a : Λ := e ⟨0, by omega⟩
  let b : Λ := e ⟨1, by omega⟩
  let c : Λ := e ⟨2, by omega⟩
  let d : Λ := e ⟨3, by omega⟩
  have hne : ∀ {i j : ℕ} {hi hj}, i ≠ j → e ⟨i, hi⟩ ≠ e ⟨j, hj⟩ :=
    fun hij h' => hij (congrArg Fin.val (e.injective h'))
  have hab : a ≠ b := hne (by decide)
  have hac : a ≠ c := hne (by decide)
  have had : a ≠ d := hne (by decide)
  have hbc : b ≠ c := hne (by decide)
  have hbd : b ≠ d := hne (by decide)
  have hcd : c ≠ d := hne (by decide)
  have hσ : swap a b * swap b c ∈ alternatingGroup Λ := by
    rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hbc]
    decide
  have hτ : swap a b * swap b d ∈ alternatingGroup Λ := by
    rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hbd]
    decide
  refine ⟨⟨_, hσ⟩, ⟨_, hτ⟩, fun heq => hab ?_⟩
  have hc := congrArg (fun p : alternatingGroup Λ => (p : Perm Λ) c) heq
  simpa only [Subgroup.coe_mul, Perm.mul_apply, swap_apply_of_ne_of_ne hbc.symm hcd,
    swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_right, swap_apply_left,
    swap_apply_of_ne_of_ne hab had] using hc

/-- **Proper subgroups of `Alt(Λ)` have index at least `|Λ|`** for `|Λ| ≥ 5`. -/
theorem card_le_index_of_ne_top (h : 5 ≤ Fintype.card Λ) {H : Subgroup (alternatingGroup Λ)}
    (hH : H ≠ ⊤) : Fintype.card Λ ≤ H.index := by
  have := alternatingGroup.isSimpleGroup (α := Λ) (by rwa [Nat.card_eq_fintype_card])
  have : Nontrivial Λ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  by_contra hlt
  push Not at hlt
  let ψ := MulAction.toPermHom (alternatingGroup Λ) (alternatingGroup Λ ⧸ H)
  have hker : ψ.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker with h' | h'
    · exact h'
    · exfalso
      apply hH
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ ψ.ker := h' ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker] at hg
      have hfix : g • (QuotientGroup.mk 1 : alternatingGroup Λ ⧸ H) = QuotientGroup.mk 1 := by
        have := congrArg (fun p : Perm (alternatingGroup Λ ⧸ H) => p (QuotientGroup.mk 1)) hg
        simpa only [ψ, MulAction.toPermHom_apply, MulAction.toPerm_apply, Perm.coe_one, id_eq]
          using this
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one] at hfix
      exact H.inv_mem_iff.1 hfix
  have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).1 hker
  have hcard := Nat.card_le_card_of_injective ψ hinj
  rw [Nat.card_perm, ← Subgroup.index_eq_card, nat_card_alternatingGroup,
    Nat.card_eq_fintype_card] at hcard
  set k := Fintype.card Λ
  have hfac : H.index.factorial ≤ (k - 1).factorial := Nat.factorial_le (by omega)
  have hk : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
  have hev : 2 ∣ k.factorial := Nat.dvd_factorial two_pos (by omega)
  have h2 : 2 * (k.factorial / 2) = k.factorial := Nat.mul_div_cancel' hev
  have hpos : 0 < (k - 1).factorial := Nat.factorial_pos _
  nlinarith

/-- **Subgroups of `Sym(Λ)` not containing `Alt(Λ)` have index at least `|Λ|`** for
`|Λ| ≥ 5` (minimal-index bound used in Babai Corollary 8.3.7). -/
theorem card_le_index_of_not_le (h : 5 ≤ Fintype.card Λ) {H : Subgroup (Perm Λ)}
    (hH : ¬ alternatingGroup Λ ≤ H) : Fintype.card Λ ≤ H.index := by
  have hne : H.subgroupOf (alternatingGroup Λ) ≠ ⊤ := fun e =>
    hH (Subgroup.subgroupOf_eq_top.1 e)
  have h1 := card_le_index_of_ne_top h hne
  have h2 : H.relIndex (alternatingGroup Λ) ≤ H.relIndex ⊤ :=
    Subgroup.relIndex_le_of_le_right le_top (by
      rw [Subgroup.relIndex_top_right]
      exact Subgroup.index_ne_zero_of_finite)
  rw [Subgroup.relIndex_top_right] at h2
  exact h1.trans h2

/-- In a finite group, a larger subgroup has smaller or equal index. -/
theorem index_le_of_le {G : Type*} [Group G] [Finite G] {H M : Subgroup G} (h : H ≤ M) :
    M.index ≤ H.index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le h)

scoped grind_pattern index_le_of_le => M.index, H.index

end GiantAndAlt

/-! ### 2. Simple quotients of subdirect products (Babai Lemma 8.1.1) -/

section Subdirect

/-- Every nonabelian simple group is perfect. -/
theorem commutator_top_eq_top_of_simple {S : Type*} [Group S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hS
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at h
    exact hab (Subgroup.mem_centralizer_iff.1 (h (Subgroup.mem_top b)) a (Subgroup.mem_top a))
  · exact h

/-- **Simple quotient of a subdirect product** (Babai Lemma 8.1.1; proof by P. P. Pálfy): if
normal subgroups `M i` over a finite index type satisfy `⨅ i, M i ≤ φ.ker` for an epimorphism
`φ : G →* S` onto a nonabelian simple group `S`, then `M i ≤ φ.ker` for some `i`. -/
theorem exists_le_ker_of_simple_of_le {G S : Type*} [Group G] [Group S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) {ι : Type*} [Finite ι] (M : ι → Subgroup G)
    (hM : ∀ i, (M i).Normal) (φ : G →* S) (hinf : ⨅ i, M i ≤ φ.ker)
    (hφ : Function.Surjective φ) : ∃ i, M i ≤ φ.ker := by
  classical
  have := Fintype.ofFinite ι
  by_contra hcon
  push Not at hcon
  have htop : ∀ i, (M i).map φ = ⊤ := by
    intro i
    have hn : ((M i).map φ).Normal := (hM i).map φ hφ
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((M i).map φ) with h | h
    · exact absurd ((Subgroup.map_eq_bot_iff _).1 h) (hcon i)
    · exact h
  have hperf := commutator_top_eq_top_of_simple hS
  have key : ∀ s : Finset ι, (s.inf M).Normal ∧ (s.inf M).map φ = ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_⟩
      · rw [Finset.inf_empty]
        infer_instance
      · rw [Finset.inf_empty, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
        exact hφ
    | insert a s ha ih =>
      obtain ⟨hn, hs⟩ := ih
      rw [Finset.inf_insert]
      have hna := hM a
      refine ⟨inferInstance, eq_top_iff.2 ?_⟩
      calc (⊤ : Subgroup S) = ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ := hperf.symm
        _ = ⁅(M a).map φ, (s.inf M).map φ⁆ := by rw [htop a, hs]
        _ = ⁅M a, s.inf M⁆.map φ := (Subgroup.map_commutator _ _ _).symm
        _ ≤ (M a ⊓ s.inf M).map φ := Subgroup.map_mono (Subgroup.commutator_le_inf _ _)
  have h := (key Finset.univ).2
  rw [Finset.inf_univ_eq_iInf, (Subgroup.map_eq_bot_iff _).2 hinf] at h
  obtain ⟨a, b, hab⟩ := hS
  have ha : a ∈ (⊥ : Subgroup S) := h ▸ Subgroup.mem_top a
  have hb : b ∈ (⊥ : Subgroup S) := h ▸ Subgroup.mem_top b
  rw [Subgroup.mem_bot] at ha hb
  exact hab (by rw [ha, hb])

end Subdirect

/-! ### 3. Effect of a vertex coloring on `t`-subsets (Babai Section 5.2) -/

section Subsets

/-- `C(n, k)² ≤ 4 C(n, k - 1) C(n, k + 1)` for `1 ≤ k < n` (Babai Claim 5.2.4). -/
theorem choose_mul_choose_le_four {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    n.choose k * n.choose k ≤ 4 * (n.choose (k - 1) * n.choose (k + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = k + 2 + j := ⟨n - (k + 2), by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 := Nat.choose_succ_right_eq (k + 2 + j) (k + 1)
  have h2 := Nat.choose_succ_right_eq (k + 2 + j) k
  rw [show k + 2 + j - (k + 1) = j + 1 by omega] at h1
  rw [show k + 2 + j - k = j + 2 by omega] at h2
  set A := (k + 2 + j).choose (k + 1)
  set B := (k + 2 + j).choose k
  set D := (k + 2 + j).choose (k + 1 + 1)
  have key : A * A * ((k + 1) * (j + 1)) = B * D * ((j + 2) * (k + 1 + 1)) := by
    calc A * A * ((k + 1) * (j + 1)) = (A * (k + 1)) * (A * (j + 1)) := by ring
      _ = (B * (j + 2)) * (D * (k + 1 + 1)) := by rw [h2, ← h1]
      _ = B * D * ((j + 2) * (k + 1 + 1)) := by ring
  have hpos : 0 < (j + 2) * (k + 1 + 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc A * A * ((j + 2) * (k + 1 + 1)) ≤ A * A * (4 * ((k + 1) * (j + 1))) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = 4 * (A * A * ((k + 1) * (j + 1))) := by ring
    _ = 4 * (B * D) * ((j + 2) * (k + 1 + 1)) := by rw [key]; ring

private theorem vandermonde_subset_le {m₁ m₂ t : ℕ} (s : Finset (ℕ × ℕ))
    (hs : s ⊆ antidiagonal t) :
    ∑ p ∈ s, m₁.choose p.1 * m₂.choose p.2 ≤ (m₁ + m₂).choose t := by
  rw [Nat.add_choose_eq]
  exact sum_le_sum_of_subset hs

private theorem choose_mul_choose_boundary {m₂ t₁ t₂ : ℕ} (h : 2 * (t₁ + t₂) ≤ t₁ + m₂)
    (h₁ : 1 ≤ t₁) :
    3 * (t₁.choose t₁ * m₂.choose t₂) ≤ 2 * (t₁ + m₂).choose (t₁ + t₂) := by
  have hle : t₁.choose t₁ * m₂.choose t₂ ≤ t₁.choose (t₁ - 1) * m₂.choose (t₂ + 1) := by
    rw [Nat.choose_self, one_mul]
    calc m₂.choose t₂ ≤ m₂.choose (t₂ + 1) :=
        Cslib.ForMathlib.Nat.choose_le_choose_succ (by omega)
      _ ≤ t₁.choose (t₁ - 1) * m₂.choose (t₂ + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
  have hsum := vandermonde_subset_le (m₁ := t₁) (m₂ := m₂) (t := t₁ + t₂)
    {(t₁, t₂), (t₁ - 1, t₂ + 1)} (by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact mem_antidiagonal.2 (by omega))
  rw [sum_pair (by simp only [ne_eq, Prod.mk.injEq]; omega)] at hsum
  dsimp only at hsum
  omega

/-- **The binomial inequality** (Babai Proposition 5.2.3): for `t₁, t₂ ≥ 1` and
`2 * (t₁ + t₂) ≤ m₁ + m₂`, `3 * C(m₁, t₁) * C(m₂, t₂) ≤ 2 * C(m₁ + m₂, t₁ + t₂)`. -/
theorem choose_mul_choose_le {m₁ m₂ t₁ t₂ : ℕ} (h : 2 * (t₁ + t₂) ≤ m₁ + m₂) (h₁ : 1 ≤ t₁)
    (h₂ : 1 ≤ t₂) :
    3 * (m₁.choose t₁ * m₂.choose t₂) ≤ 2 * (m₁ + m₂).choose (t₁ + t₂) := by
  let F : ℕ × ℕ → ℕ := fun p => m₁.choose p.1 * m₂.choose p.2
  rcases Nat.lt_or_ge m₁ t₁ with hs | hs
  · simp only [Nat.choose_eq_zero_of_lt hs, zero_mul, mul_zero, Nat.zero_le]
  rcases Nat.lt_or_ge m₂ t₂ with hu | hu
  · simp only [Nat.choose_eq_zero_of_lt hu, mul_zero, Nat.zero_le]
  rcases Nat.eq_or_lt_of_le hs with hs' | hs'
  · subst hs'
    exact choose_mul_choose_boundary h h₁
  rcases Nat.eq_or_lt_of_le hu with hu' | hu'
  · subst hu'
    rw [mul_comm (m₁.choose t₁), add_comm m₁ t₂, add_comm t₁ t₂]
    exact choose_mul_choose_boundary (by omega) h₂
  · have c₁ := choose_mul_choose_le_four (n := m₁) h₁ (by omega)
    have c₂ := choose_mul_choose_le_four (n := m₂) h₂ (by omega)
    set a := F (t₁, t₂)
    set x := F (t₁ - 1, t₂ + 1)
    set y := F (t₁ + 1, t₂ - 1)
    have hsq : a * a ≤ 16 * (x * y) := by
      have hm := Nat.mul_le_mul c₁ c₂
      calc a * a = (m₁.choose t₁ * m₁.choose t₁) * (m₂.choose t₂ * m₂.choose t₂) := by
            simp only [a, F]; ring
        _ ≤ 4 * (m₁.choose (t₁ - 1) * m₁.choose (t₁ + 1)) *
            (4 * (m₂.choose (t₂ - 1) * m₂.choose (t₂ + 1))) := hm
        _ = 16 * (x * y) := by simp only [x, y, F]; ring
    have hax : a ≤ 2 * (x + y) := by
      by_contra hc
      have hc' := Nat.lt_of_not_le hc
      have := Nat.mul_le_mul hc' hc'
      nlinarith [sq_nonneg ((x : ℤ) - y)]
    have hsum := vandermonde_subset_le (m₁ := m₁) (m₂ := m₂) (t := t₁ + t₂)
      {(t₁, t₂), (t₁ - 1, t₂ + 1), (t₁ + 1, t₂ - 1)} (by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> exact mem_antidiagonal.2 (by omega))
    rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega),
      sum_pair (by simp only [ne_eq, Prod.mk.injEq]; omega)] at hsum
    change a + (x + y) ≤ _ at hsum
    change 3 * a ≤ _
    omega

variable {α : Type*}

/-- `SameCounts Γ col T T'` holds when `T'` and `T` have equal intersection sizes with every color
class of `col` on `Γ`. -/
def SameCounts (Γ : Finset α) (col : α → ℕ) (T T' : Finset α) : Prop :=
  ∀ i ∈ Γ.image col, (T'.filter fun x => col x = i).card = (T.filter fun x => col x = i).card

instance (Γ : Finset α) (col : α → ℕ) (T T' : Finset α) : Decidable (SameCounts Γ col T T') :=
  inferInstanceAs (Decidable
    (∀ i ∈ Γ.image col, (T'.filter fun x => col x = i).card = (T.filter fun x => col x = i).card))

/-- Characterization of `SameCounts`. -/
@[simp, scoped grind =] theorem sameCounts_iff (Γ : Finset α) (col : α → ℕ) (T T' : Finset α) :
    SameCounts Γ col T T' ↔
      ∀ i ∈ Γ.image col,
        (T'.filter fun x => col x = i).card = (T.filter fun x => col x = i).card :=
  Iff.rfl

/-- **Mixed subsets** (Babai Lemma 5.2.1 (a)): if `2 * t ≤ |Γ|` and `T` meets at least two color
classes, then at most `(2/3) * C(|Γ|, t)` subsets of size `t` share the intersection counts of
`T`. -/
theorem card_sameCounts_le (Γ : Finset α) (col : α → ℕ) {t : ℕ} (ht : 2 * t ≤ Γ.card)
    {T : Finset α} (hT : T ∈ Γ.powersetCard t) (hmix : ∃ x ∈ T, ∃ y ∈ T, col x ≠ col y) :
    3 * ((Γ.powersetCard t).filter (SameCounts Γ col T)).card ≤ 2 * Γ.card.choose t := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hmix
  obtain ⟨hTΓ, hTc⟩ := mem_powersetCard.1 hT
  set S := (Γ.powersetCard t).filter (SameCounts Γ col T)
  set c := col x
  set t₁ := (T.filter fun z => col z = c).card with ht₁def
  have ht₁ : 1 ≤ t₁ := card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  have ht₁t : t₁ < t := by
    rw [← hTc]
    exact card_lt_card (filter_ssubset.2 ⟨y, hy, fun h => hxy h.symm⟩)
  set Δ := Γ.filter fun z => col z = c
  set Δ' := Γ.filter fun z => ¬ col z = c
  have hm : Δ.card + Δ'.card = Γ.card := card_filter_add_card_filter_not (s := Γ) _
  have hc : c ∈ Γ.image col := mem_image_of_mem _ (hTΓ hx)
  have hinj : S.card ≤ (Δ.powersetCard t₁ ×ˢ Δ'.powersetCard (t - t₁)).card := by
    refine card_le_card_of_injOn
      (fun T' => (T'.filter fun z => col z = c, T'.filter fun z => ¬ col z = c)) ?_ ?_
    · intro T' hT'
      obtain ⟨hT'1, hT'2⟩ := mem_filter.1 (mem_coe.1 hT')
      obtain ⟨hT'Γ, hT'c⟩ := mem_powersetCard.1 hT'1
      have hsame : (T'.filter fun z => col z = c).card = t₁ := hT'2 c hc
      have hsplit := card_filter_add_card_filter_not (s := T') (fun z => col z = c)
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
      exact ⟨⟨filter_subset_filter _ hT'Γ, hsame⟩, ⟨filter_subset_filter _ hT'Γ, by omega⟩⟩
    · intro T₁ _ T₂ _ he
      simp only [Prod.mk.injEq] at he
      rw [← filter_union_filter_not_eq (p := fun z => col z = c) T₁,
        ← filter_union_filter_not_eq (p := fun z => col z = c) T₂, he.1, he.2]
  rw [card_product, card_powersetCard, card_powersetCard] at hinj
  have hb := choose_mul_choose_le (m₁ := Δ.card) (m₂ := Δ'.card) (t₁ := t₁) (t₂ := t - t₁)
    (by omega) ht₁ (by omega)
  rw [hm, show t₁ + (t - t₁) = t by omega] at hb
  exact (Nat.mul_le_mul_left 3 hinj).trans hb

private theorem mul_choose_le_mul_choose {d m t : ℕ} (hdm : d ≤ m) (ht : 1 ≤ t) :
    m * d.choose t ≤ d * m.choose t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.le_zero.1 hdm, zero_mul, le_refl]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hm s)
    calc m * d.choose (s + 1) * m ^ s = d.choose (s + 1) * m ^ (s + 1) := by ring
      _ ≤ m.choose (s + 1) * d ^ (s + 1) := Nat.choose_mul_pow_le hdm (s + 1)
      _ = d * m.choose (s + 1) * d ^ s := by ring
      _ ≤ d * m.choose (s + 1) * m ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdm s)

/-- **Colorings without large classes** (Babai Corollary 5.2.2): if every color class has size at
most `a`, `1 ≤ t`, and `2 * t ≤ |Γ|`, then every `SameCounts` class has size at most `(2/3)` or
`(a / |Γ|)` of `C(|Γ|, t)`. -/
theorem card_sameCounts_le_of_le (Γ : Finset α) (col : α → ℕ) {a t : ℕ}
    (ha : ∀ x ∈ Γ, (Γ.filter fun y => col y = col x).card ≤ a) (h1 : 1 ≤ t)
    (ht : 2 * t ≤ Γ.card) {T : Finset α} (hT : T ∈ Γ.powersetCard t) :
    3 * ((Γ.powersetCard t).filter (SameCounts Γ col T)).card ≤ 2 * Γ.card.choose t ∨
      Γ.card * ((Γ.powersetCard t).filter (SameCounts Γ col T)).card ≤ a * Γ.card.choose t := by
  by_cases hmix : ∃ x ∈ T, ∃ y ∈ T, col x ≠ col y
  · exact Or.inl (card_sameCounts_le Γ col ht hT hmix)
  right
  have hmono : ∀ x ∈ T, ∀ y ∈ T, col x = col y := fun x hx y hy => by
    by_contra hne
    exact hmix ⟨x, hx, y, hy, hne⟩
  obtain ⟨hTΓ, hTc⟩ := mem_powersetCard.1 hT
  obtain ⟨x, hx⟩ : T.Nonempty := card_pos.1 (by omega)
  set S := (Γ.powersetCard t).filter (SameCounts Γ col T)
  set c := col x
  set Δ := Γ.filter fun z => col z = c
  have hd : Δ.card ≤ a := ha x (hTΓ hx)
  have hdm : Δ.card ≤ Γ.card := card_filter_le _ _
  have hc : c ∈ Γ.image col := mem_image_of_mem _ (hTΓ hx)
  have hTt : (T.filter fun z => col z = c).card = t := by
    rw [filter_true_of_mem fun z hz => hmono z hz x hx, hTc]
  have hsub : S ⊆ Δ.powersetCard t := by
    intro T' hT'
    obtain ⟨hT'1, hT'2⟩ := mem_filter.1 hT'
    obtain ⟨hT'Γ, hT'c⟩ := mem_powersetCard.1 hT'1
    have hsame : (T'.filter fun z => col z = c).card = T'.card := by
      rw [hT'2 c hc, hTt, hT'c]
    have hall := card_filter_eq_iff.1 hsame
    exact mem_powersetCard.2 ⟨fun z hz => mem_filter.2 ⟨hT'Γ hz, hall z hz⟩, hT'c⟩
  have hS : S.card ≤ Δ.card.choose t := by
    simpa only [card_powersetCard] using card_le_card hsub
  calc Γ.card * S.card ≤ Γ.card * Δ.card.choose t := Nat.mul_le_mul_left _ hS
    _ ≤ Δ.card * Γ.card.choose t := mul_choose_le_mul_choose hdm h1
    _ ≤ a * Γ.card.choose t := Nat.mul_le_mul_right _ hd

end Subsets

/-! ### 4. Large orbits and degree of multiple transitivity -/

section TransitivityDegree

open MulAction

/-- An orbit containing strictly more than half of `Γ` is unique. -/
theorem large_orbit_unique {Γ : Type*} [Fintype Γ] {P : Type*} [Group P] [MulAction P Γ]
    {γ δ : Γ} (hγ : Fintype.card Γ < 2 * Nat.card (orbit P γ))
    (hδ : Fintype.card Γ < 2 * Nat.card (orbit P δ)) : orbit P γ = orbit P δ := by
  obtain ⟨z, hzγ, hzδ⟩ : (orbit P γ ∩ orbit P δ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h
    have hu := Set.ncard_union_eq h
    have hle := Set.ncard_le_card (orbit P γ ∪ orbit P δ)
    rw [Nat.card_coe_set_eq] at hγ hδ
    rw [Nat.card_eq_fintype_card] at hle
    omega
  rw [← orbit_eq_iff.mpr hzγ, orbit_eq_iff.mpr hzδ]

private theorem isMultiplyPretransitive_add_two {Φ : Type*} (P : Subgroup (Perm Φ)) {e : ℕ}
    (u : Fin e ↪ Φ) (h : IsMultiplyPretransitive P Φ e)
    (h2 : IsMultiplyPretransitive (fixingSubgroup P (Set.range u))
      (SubMulAction.ofFixingSubgroup P (Set.range u)) 2) :
    IsMultiplyPretransitive P Φ (e + 2) := by
  have key : ∀ x : Fin (e + 2) ↪ Φ, ∃ a : P, ∀ i : Fin e, a • x (Fin.castAdd 2 i) = u i := fun x =>
    let ⟨a, ha⟩ := h.exists_smul_eq ((Fin.castAddEmb 2).trans x) u
    ⟨a, fun i => by rw [← ha]; rfl⟩
  have hout : ∀ (x : Fin (e + 2) ↪ Φ) (a : P), (∀ i : Fin e, a • x (Fin.castAdd 2 i) = u i) →
      ∀ j : Fin 2, a • x (Fin.natAdd e j) ∈ SubMulAction.ofFixingSubgroup P (Set.range u) := by
    intro x a ha j
    rw [SubMulAction.mem_ofFixingSubgroup_iff]
    rintro ⟨i, hi⟩
    rw [← ha i] at hi
    exact (i.isLt.trans_le (Nat.le_add_right e j)).ne
      (congrArg Fin.val (x.injective (smul_left_cancel a hi)))
  have hne : ∀ (x : Fin (e + 2) ↪ Φ) (a : P), a • x (Fin.natAdd e 0) ≠ a • x (Fin.natAdd e 1) :=
    fun x a hx => (Nat.lt_succ_self e).ne (congrArg Fin.val (x.injective (smul_left_cancel a hx)))
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha⟩ := key x
  obtain ⟨b, hb⟩ := key y
  rw [is_two_pretransitive_iff] at h2
  obtain ⟨f, hf0, hf1⟩ := h2 (a := ⟨_, hout x a ha 0⟩) (b := ⟨_, hout x a ha 1⟩)
    (c := ⟨_, hout y b hb 0⟩) (d := ⟨_, hout y b hb 1⟩)
    (fun h' => hne x a (congrArg Subtype.val h')) (fun h' => hne y b (congrArg Subtype.val h'))
  have hf : ∀ i : Fin e, (f : P) • u i = u i :=
    fun i => (mem_fixingSubgroup_iff P).mp f.prop _ ⟨i, rfl⟩
  refine ⟨b⁻¹ * (f : P) * a, ?_⟩
  ext i
  rw [smul_apply, mul_smul, mul_smul, inv_smul_eq_iff]
  refine Fin.addCases (fun j => by rw [ha j, hf j, hb j]) (fun j => ?_) i
  fin_cases j
  · exact congrArg Subtype.val hf0
  · exact congrArg Subtype.val hf1

/-- **Degree of transitivity under `TransitivityBound`:** a transitive group `P ≤ Equiv.Perm Φ`
not containing `alternatingGroup Φ` has exact transitivity degree `d` with `1 ≤ d`,
`d + 2 ≤ |Φ|`, and `d ≤ T |Φ|`. -/
-- mono-type: TransitivityBound fixes Type
theorem exists_degree {T : ℕ → ℕ} (hT : TransitivityBound T) {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] (P : Subgroup (Perm Φ)) [IsPretransitive P Φ]
    (hP : ¬ alternatingGroup Φ ≤ P) :
    ∃ d, 1 ≤ d ∧ d + 2 ≤ Fintype.card Φ ∧ d ≤ T (Fintype.card Φ) ∧
      IsMultiplyPretransitive P Φ d ∧ ¬ IsMultiplyPretransitive P Φ (d + 1) := by
  classical
  have htop : ¬ IsMultiplyPretransitive P Φ (Fintype.card Φ - 1) := fun h => by
    rw [← Nat.card_eq_fintype_card] at h
    exact hP ((Equiv.Perm.eq_top_of_isMultiplyPretransitive h).symm ▸ le_top)
  have h1 : IsMultiplyPretransitive P Φ 1 := is_one_pretransitive_iff.mpr inferInstance
  have hc : 2 ≤ Fintype.card Φ := by
    by_contra hc
    exact htop (by rw [show Fintype.card Φ - 1 = 0 by omega]; exact is_zero_pretransitive')
  have hex : ∃ d, ¬ IsMultiplyPretransitive P Φ (d + 1) :=
    ⟨Fintype.card Φ - 2, by rwa [show Fintype.card Φ - 2 + 1 = Fintype.card Φ - 1 by omega]⟩
  have hle : Nat.find hex ≤ Fintype.card Φ - 2 :=
    Nat.find_min' hex (by rwa [show Fintype.card Φ - 2 + 1 = Fintype.card Φ - 1 by omega])
  have hd1 : 1 ≤ Nat.find hex := by
    by_contra h0
    have hspec := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega] at hspec
    exact hspec h1
  have hdt : IsMultiplyPretransitive P Φ (Nat.find hex) := by
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rwa [not_not, show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
  exact ⟨Nat.find hex, hd1, by omega, hT.le_bound Φ P _ (by omega) hdt hP, hdt, Nat.find_spec hex⟩

/-- **Fixing `d - 1` points:** if `P` is `d`-transitive but not `(d + 1)`-transitive (`1 ≤ d`),
fixing `d - 1` distinct points yields a transitive, non-2-transitive action on the remaining
points. -/
theorem fixing_transitive_not_two {Φ : Type*} [Finite Φ] (P : Subgroup (Perm Φ)) {d : ℕ}
    (hd : 1 ≤ d) (h₁ : IsMultiplyPretransitive P Φ d)
    (h₂ : ¬ IsMultiplyPretransitive P Φ (d + 1)) (u : Fin (d - 1) ↪ Φ) :
    IsPretransitive (fixingSubgroup P (Set.range u))
        (SubMulAction.ofFixingSubgroup P (Set.range u)) ∧
      ¬ IsMultiplyPretransitive (fixingSubgroup P (Set.range u))
        (SubMulAction.ofFixingSubgroup P (Set.range u)) 2 := by
  have := Fintype.ofFinite Φ
  have hdΦ : d + 1 ≤ Fintype.card Φ := by
    by_contra hlt
    apply h₂
    refine ⟨fun x _ => ?_⟩
    have := Fintype.card_le_of_injective x x.injective
    rw [Fintype.card_fin] at this
    omega
  have hu : (Set.range u).ncard + 1 = d := by
    rw [Set.ncard_range_of_injective u.injective, Nat.card_fin]
    omega
  have := h₁
  refine ⟨is_one_pretransitive_iff.mp
    (SubMulAction.ofFixingSubgroup.isMultiplyPretransitive P (Set.range u) hu), fun h2 => h₂ ?_⟩
  have hpred : IsMultiplyPretransitive P Φ (d - 1) :=
    isMultiplyPretransitive_of_le (n := d) (by omega) (by rw [Nat.card_eq_fintype_card]; omega)
  have hadd := isMultiplyPretransitive_add_two P u hpred h2
  rwa [show d - 1 + 2 = d + 1 by omega] at hadd

end TransitivityDegree

/-! ### 5. Boundary witnesses -/

private example : IsGiant (MonoidHom.id (Perm (Fin 0))) :=
  IsGiant.of_surjective Function.surjective_id

private example : IsGiant (MonoidHom.id (Perm (Fin 1))) :=
  IsGiant.of_surjective Function.surjective_id

private example : IsGiant (MonoidHom.id (Perm (Fin 5))) :=
  IsGiant.of_surjective Function.surjective_id

private example : ∃ a b : alternatingGroup (Fin 4), a * b ≠ b * a :=
  alternatingGroup_nonabelian (by decide)

private example : 5 ≤ (⊥ : Subgroup (alternatingGroup (Fin 5))).index := by
  have hne : (⊥ : Subgroup (alternatingGroup (Fin 5))) ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := alternatingGroup_nonabelian (Λ := Fin 5) (by decide)
    have ha : a ∈ (⊥ : Subgroup (alternatingGroup (Fin 5))) := h ▸ Subgroup.mem_top a
    have hb : b ∈ (⊥ : Subgroup (alternatingGroup (Fin 5))) := h ▸ Subgroup.mem_top b
    rw [Subgroup.mem_bot] at ha hb
    exact hab (by rw [ha, hb])
  simpa only [Fintype.card_fin] using card_le_index_of_ne_top (Λ := Fin 5) (by decide) hne

end Cslib.GroupTheory.Perm.AltQuotient
