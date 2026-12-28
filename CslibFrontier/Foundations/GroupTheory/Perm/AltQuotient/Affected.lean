/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Basic
public import CslibFrontier.Foundations.GroupTheory.Perm.StringIso
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Group

/-!
# Affected Points, Unaffected Stabilizers, and Kernel Orbit Bounds

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). Working parametrically against the CFSG-free primitive-group
contract `AltQuotientIso K`, it formalizes Babai's Section 8.3 (Helfgott, Bajpai, and Dona
Section 4.1) theory of affected and unaffected points for a giant alternating quotient
`φ : G →* Equiv.Perm Λ`:

* **Affected and unaffected sets** ([Babai2017GraphIsomorphism], Definition 8.3.4): a point `x : Ω`
  is *affected* (`IsAffected φ x`, `x ∈ affectedSet φ`) if
  `alternatingGroup Λ ≰ (stabilizer G x).map φ`, and *unaffected* (`x ∈ unaffectedSet φ`)
  otherwise. Both sets are `G`-invariant (`isInvariant_affectedSet`, `isInvariant_unaffectedSet`).
* **Stabilizer-image bounds** ([Babai2017GraphIsomorphism], Lemmas 8.3.1 and 8.3.3): under
  `AltQuotientIso K` with `K` monotone, `5 ≤ |Λ|`, and `K N ≤ |Λ|` (which automatically forces
  `N < |Λ|! / 2`, proved in `lt_factorial_div_two`), every point in a transitive action on `≤ N`
  points has `(stabilizer G x).map φ ≠ ⊤` (`stabilizer_map_ne_top`), and every group whose orbits
  have size `≤ N` has at least one affected point (`exists_affected`).
* **Unaffected Stabilizer Theorem** ([Babai2017GraphIsomorphism], Theorem 8.3.5): for a giant
  representation `φ : G →* Equiv.Perm Λ`, the pointwise stabilizer of `unaffectedSet φ` still maps
  onto a subgroup containing `alternatingGroup Λ` (`unaffected_stabilizer`).
* **Affected Orbit Lemma** ([Babai2017GraphIsomorphism], Proposition 8.3.6 and Corollary 8.3.7):
  for every affected point `x`, the kernel `φ.ker` splits the orbit of `x` into orbits of size at
  most `|orbit G x| / |Λ|` (`card_orbit_ker_mul_index`, `affected_orbit`).

## Main definitions

* `Cslib.GroupTheory.Perm.AltQuotient.IsAffected`: affected-point predicate
  `¬ alternatingGroup Λ ≤ (stabilizer G x).map φ`.
* `Cslib.GroupTheory.Perm.AltQuotient.affectedSet`, `unaffectedSet`: the `G`-invariant sets of
  affected and unaffected points in `Ω`.

## Main results

* `Cslib.GroupTheory.Perm.AltQuotient.isAffected_smul_iff`, `isInvariant_affectedSet`,
  `isInvariant_unaffectedSet`: `G`-invariance of affected and unaffected points.
* `Cslib.GroupTheory.Perm.AltQuotient.lt_factorial_div_two`,
  `not_toPermHom_ker_le_of_altQuotientIso`, `stabilizer_map_ne_top`, `exists_affected`:
  the derived factorial-degree ceiling, primitive-quotient action-kernel non-containment, and
  Babai Lemmas 8.3.1 and 8.3.3 against `AltQuotientIso K`.
* `Cslib.GroupTheory.Perm.AltQuotient.card_orbit_ker_mul_index`, `affected_orbit`: kernel orbit
  factorization and the Affected Orbit Lemma (Babai Proposition 8.3.6 and Corollary 8.3.7).
* `Cslib.GroupTheory.Perm.AltQuotient.unaffected_stabilizer`: the Unaffected Stabilizer Theorem
  (Babai Theorem 8.3.5).

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically the source files
  lean/GraphIso/AltQuot/Affected.lean and lean/GraphIso/AltQuot/Unaffected.lean.
  Modifications (Apache-2.0 Section 4(b)): merged into `Cslib.GroupTheory.Perm.AltQuotient` on
  Lean 4.38 against `AltQuotientIso`, introduced `affectedSet` and `unaffectedSet` with
  `Cslib.GroupTheory.StringIso.IsInvariant` bridges and scoped `simp`/`grind` lemmas, generalized
  `not_toPermHom_ker_le_of_altQuotientIso` and dropped redundant surjectivity and factorial-degree
  hypotheses (`lt_factorial_div_two`) on `stabilizer_map_ne_top`, `exists_affected`, and
  `unaffected_stabilizer`, proved `unaffected_stabilizer` directly, factored shared stabilizer
  conjugation and orbit-kernel helpers, minimized `@[expose]` and public imports, and added
  boundary witnesses.
* [Babai2017GraphIsomorphism]: Section 8.3 (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: primitive quotients, stabilizers, and normal-subgroup orbits.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm.AltQuotient

open Equiv MulAction

/-! ### 1. Affected and unaffected points and their `G`-invariance -/

section AffectedSets

variable {Ω Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Point `x : Ω` is **affected** by `φ : G →* Equiv.Perm Λ` (Babai Definition 8.3.4) if
`(stabilizer G x).map φ` does not contain `alternatingGroup Λ`. -/
def IsAffected {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) (x : Ω) : Prop :=
  ¬ alternatingGroup Λ ≤ (stabilizer G x).map φ

/-- The set of points in `Ω` affected by `φ`. -/
def affectedSet {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) : Set Ω :=
  {x | IsAffected φ x}

/-- The set of points in `Ω` unaffected by `φ`. -/
def unaffectedSet {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) : Set Ω :=
  {x | ¬ IsAffected φ x}

/-- Characterization of `IsAffected φ x`. -/
@[scoped grind =] theorem isAffected_iff {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) (x : Ω) :
    IsAffected φ x ↔ ¬ alternatingGroup Λ ≤ (stabilizer G x).map φ :=
  Iff.rfl

/-- Membership characterization for `affectedSet φ`. -/
@[simp, scoped grind =] theorem mem_affectedSet {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) (x : Ω) :
    x ∈ affectedSet φ ↔ IsAffected φ x :=
  Iff.rfl

/-- Membership characterization for `unaffectedSet φ`. -/
@[simp, scoped grind =] theorem mem_unaffectedSet {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ)
    (x : Ω) : x ∈ unaffectedSet φ ↔ ¬ IsAffected φ x :=
  Iff.rfl

/-- The complement of `affectedSet φ` is `unaffectedSet φ`. -/
@[simp, scoped grind =] theorem compl_affectedSet {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) :
    (affectedSet φ)ᶜ = unaffectedSet φ := by
  ext x
  simp only [Set.mem_compl_iff, mem_affectedSet, mem_unaffectedSet]

/-- The complement of `unaffectedSet φ` is `affectedSet φ`. -/
@[simp, scoped grind =] theorem compl_unaffectedSet {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) :
    (unaffectedSet φ)ᶜ = affectedSet φ := by
  ext x
  simp only [Set.mem_compl_iff, mem_unaffectedSet, not_not, mem_affectedSet]

/-- Conjugating a subgroup stabilizer by `h ∈ H` preserves containment of `alternatingGroup Λ` in
the image under `φ : M →* Equiv.Perm Λ`, since `alternatingGroup Λ` is normal in `Equiv.Perm Λ`. -/
theorem alternatingGroup_le_map_inf_stabilizer_smul {M Ω' Λ' : Type*} [Group M] [MulAction M Ω']
    [Fintype Λ'] [DecidableEq Λ'] (φ : M →* Perm Λ') {H : Subgroup M} {h : M} (hh : h ∈ H)
    {x : Ω'} (hx : alternatingGroup Λ' ≤ (H ⊓ stabilizer M x).map φ) :
    alternatingGroup Λ' ≤ (H ⊓ stabilizer M (h • x)).map φ := by
  intro σ hσ
  obtain ⟨k, hk, hkσ⟩ :=
    Subgroup.mem_map.1 (hx (alternatingGroup.normal.conj_mem σ hσ (φ h⁻¹)))
  obtain ⟨hkH, hkS⟩ := Subgroup.mem_inf.1 hk
  refine Subgroup.mem_map.2
    ⟨h * k * h⁻¹, Subgroup.mem_inf.2 ⟨H.mul_mem (H.mul_mem hh hkH) (H.inv_mem hh), ?_⟩, ?_⟩
  · rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, mem_stabilizer_iff.1 hkS]
  · rw [map_mul, map_mul, hkσ, map_inv]
    group

/-- Being affected by `φ` is invariant under the action of `G`. -/
@[simp, scoped grind =] theorem isAffected_smul_iff {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ)
    (g : G) (x : Ω) : IsAffected φ (g • x) ↔ IsAffected φ x := by
  have step (a : G) (y : Ω) (h : alternatingGroup Λ ≤ (stabilizer G y).map φ) :
      alternatingGroup Λ ≤ (stabilizer G (a • y)).map φ := by
    rw [← top_inf_eq (stabilizer G (a • y))]
    exact alternatingGroup_le_map_inf_stabilizer_smul φ (Subgroup.mem_top a) (by rwa [top_inf_eq])
  exact not_congr ⟨fun h => by simpa only [inv_smul_smul] using step g⁻¹ (g • x) h, step g x⟩

/-- `affectedSet φ` is `G`-invariant. -/
theorem isInvariant_affectedSet {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) :
    Cslib.GroupTheory.StringIso.IsInvariant G (affectedSet φ) := by
  rw [Cslib.GroupTheory.StringIso.isInvariant_iff]
  intro g hg x hx
  exact (isAffected_smul_iff φ ⟨g, hg⟩ x).2 hx

/-- `unaffectedSet φ` is `G`-invariant. -/
theorem isInvariant_unaffectedSet {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) :
    Cslib.GroupTheory.StringIso.IsInvariant G (unaffectedSet φ) :=
  (isInvariant_affectedSet φ).compl

end AffectedSets

/-! ### 2. Stabilizer images of alternating quotients (Babai Lemmas 8.3.1 & 8.3.3) -/

section StabilizerImages

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

private theorem toPermHom_quotient_ker_le {G : Type*} [Group G] (M : Subgroup G) :
    (MulAction.toPermHom G (G ⧸ M)).ker ≤ M := fun _ ha => by
  rw [← MulAction.stabilizer_quotient M]
  exact congrArg (fun p : Perm (G ⧸ M) => p ((1 : G) : G ⧸ M)) (MonoidHom.mem_ker.1 ha)

private theorem mem_toPermHom_orbit_ker {G X : Type*} [Group G] [MulAction G X] (g : G) (y : X) :
    g ∈ (MulAction.toPermHom G (orbit G y)).ker ↔ ∀ z ∈ orbit G y, g • z = z :=
  ⟨fun hg z hz => congrArg Subtype.val (Equiv.Perm.ext_iff.1 (MonoidHom.mem_ker.1 hg) ⟨z, hz⟩),
    fun h => MonoidHom.mem_ker.2 (Equiv.Perm.ext_iff.2 fun w => Subtype.ext (h w.val w.property))⟩

private theorem stabilizer_orbit_self {G X : Type*} [Group G] [MulAction G X] (y : X) :
    stabilizer G (⟨y, mem_orbit_self y⟩ : orbit G y) = stabilizer G y :=
  SetLike.ext fun _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private theorem exists_factor_range {G H S : Type*} [Group G] [Group H] [Group S]
    (ρ : G →* H) (φ : G →* S) (hker : ρ.ker ≤ φ.ker) (hφ : Function.Surjective φ) :
    ∃ ψ : ρ.range →* S, Function.Surjective ψ ∧ ∀ g, ψ (ρ.rangeRestrict g) = φ g := by
  have hρ := MonoidHom.rangeRestrict_surjective ρ
  refine ⟨ρ.rangeRestrict.liftOfRightInverse (Function.surjInv hρ)
    (Function.rightInverse_surjInv hρ) ⟨φ, (MonoidHom.ker_rangeRestrict ρ).symm ▸ hker⟩,
    fun s => ?_, fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g⟩
  obtain ⟨g, rfl⟩ := hφ s
  exact ⟨ρ.rangeRestrict g, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g⟩

/-- **Primitive-quotient step of Babai Lemma 8.3.1:** if `M` is a maximal subgroup of a finite
group `G` with `M.map φ = ⊤` for `φ : G →* alternatingGroup Λ`, and `AltQuotientIso K` applies to
the primitive quotient `G ⧸ M`, then `(toPermHom G (G ⧸ M)).ker` cannot lie inside `φ.ker`. -/
-- mono-type: AltQuotientIso fixes Type
theorem not_toPermHom_ker_le_of_altQuotientIso {K : ℕ → ℕ} (hL : AltQuotientIso K)
    {G : Type} [Group G] [Finite G] {M : Subgroup G} (hMc : IsCoatom M)
    {φ : G →* alternatingGroup Λ} (hM : M.map φ = ⊤)
    (hk : K (Nat.card (G ⧸ M)) ≤ Fintype.card Λ) :
    ¬ (MulAction.toPermHom G (G ⧸ M)).ker ≤ φ.ker := by
  classical
  intro hAN
  have hφ : Function.Surjective φ := fun a =>
    let ⟨m, _, hm⟩ := Subgroup.mem_map.1 (hM ▸ Subgroup.mem_top a)
    ⟨m, hm⟩
  have : Nontrivial (G ⧸ M) := by
    rw [← Finite.one_lt_card_iff_nontrivial, ← Subgroup.index]
    exact Subgroup.one_lt_index_of_ne_top hMc.1
  have : IsPreprimitive G (G ⧸ M) :=
    (isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ M)).1
      (by rwa [MulAction.stabilizer_quotient])
  obtain ⟨ψ, hψ, hψρ⟩ := exists_factor_range (MulAction.toPermHom G (G ⧸ M)) φ hAN hφ
  have hPprim : IsPreprimitive (MulAction.toPermHom G (G ⧸ M)).range (G ⧸ M) :=
    IsPreprimitive.of_surjective
      (f := (⟨id, fun _ _ => rfl⟩ : (G ⧸ M) →ₑ[(MulAction.toPermHom G (G ⧸ M)).rangeRestrict] _))
      Function.surjective_id
  have : Fintype (G ⧸ M) := Fintype.ofFinite _
  have hinj := hL.injective_of_surjective (G ⧸ M) _ hPprim Λ ψ hψ
    (by rwa [← Nat.card_eq_fintype_card])
  apply hMc.1
  rw [eq_top_iff]
  intro g _
  obtain ⟨m, hm, e⟩ := Subgroup.mem_map.1 (hM ▸ Subgroup.mem_top (φ g))
  have h1 : m⁻¹ * g ∈ (MulAction.toPermHom G (G ⧸ M)).ker := by
    rw [← MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker]
    exact hinj (by rw [hψρ, map_one, map_mul, map_inv, e, inv_mul_cancel])
  simpa only [mul_inv_cancel_left] using M.mul_mem hm (toPermHom_quotient_ker_le M h1)

private theorem orbit_ker_le_ker_of_normal [IsSimpleGroup (alternatingGroup Λ)]
    (h5 : 5 ≤ Fintype.card Λ) {G : Type} [Group G] {X : Type} [Finite X] [MulAction G X]
    [IsPretransitive G X] {A : Subgroup G} [hAnorm : A.Normal] {φ : G →* alternatingGroup Λ}
    (hAφ : Function.Surjective (φ.comp A.subtype))
    (hfac : ∀ g : G, (∀ y : X, g • y = y) → φ g = 1) (x : X)
    (a : A) (ha : ∀ z ∈ orbit A x, (a : G) • z = z) : φ a = 1 := by
  obtain ⟨y, hy⟩ := exists_le_ker_of_simple_of_le (alternatingGroup_nonabelian (by omega))
    (fun y : X => (MulAction.toPermHom A (orbit A y)).ker) (fun _ => MonoidHom.normal_ker _)
    (φ.comp A.subtype) (fun b hb => hfac b fun z =>
      (mem_toPermHom_orbit_ker b z).1 (Subgroup.mem_iInf.1 hb z) z (mem_orbit_self z)) hAφ
  obtain ⟨g, rfl⟩ := exists_smul_eq G y x
  refine mul_left_cancel ((mul_eq_one_iff_eq_inv.1 (show (φ g)⁻¹ * φ a * φ g = 1 by
    simpa only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, map_inv]
      using hy ((mem_toPermHom_orbit_ker ⟨_, hAnorm.conj_mem' (a : G) a.property g⟩ y).2 <| by
        rintro _ ⟨c, rfl⟩
        have hfix : (a : G) • (g • (c : G) • y) = g • (c : G) • y := by
          simpa only [Subgroup.smul_def, mul_smul, inv_smul_smul] using
            ha _ ⟨⟨g * c * g⁻¹, hAnorm.conj_mem _ c.property g⟩, rfl⟩
        change (g⁻¹ * (a : G) * g) • ((c : G) • y) = (c : G) • y
        rw [mul_smul, mul_smul, hfix, inv_smul_smul]))).trans (mul_one _).symm)

private theorem stabilizer_normal_map_eq_top [IsSimpleGroup (alternatingGroup Λ)]
    (h5 : 5 ≤ Fintype.card Λ) {G : Type} [Group G] [Finite G] {X : Type} [MulAction G X]
    {A : Subgroup G} [hAnorm : A.Normal] {φ : G →* alternatingGroup Λ}
    (hAφ : Function.Surjective (φ.comp A.subtype)) {x : X}
    (hx : (stabilizer G x).map φ = ⊤) (hn : Nat.card (orbit A x) < (Fintype.card Λ).factorial / 2) :
    (stabilizer A x).map (φ.comp A.subtype) = ⊤ := by
  have : Nontrivial Λ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have : ((stabilizer A x).map (φ.comp A.subtype)).Normal := ⟨fun _ hs t => by
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 hs
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 (hx ▸ Subgroup.mem_top t)
    refine Subgroup.mem_map.2 ⟨⟨h * a * h⁻¹, hAnorm.conj_mem _ a.property h⟩, ?_,
      by simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, map_inv]⟩
    rw [mem_stabilizer_iff, Subgroup.smul_def, mul_smul, mul_smul,
      inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hh).symm, show (a : G) • x = x from ha,
      mem_stabilizer_iff.1 hh]⟩
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left fun hb => not_le.2 hn ?_
  have h1 := index_le_of_le (H := stabilizer A x) (M := (φ.comp A.subtype).ker)
    fun a ha => Subgroup.mem_bot.1 (hb ▸ Subgroup.mem_map_of_mem _ ha)
  rwa [Subgroup.index_ker, MonoidHom.range_eq_top.2 hAφ, Subgroup.card_top, index_stabilizer,
    nat_card_alternatingGroup, Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq] at h1

private theorem stab_map_ne_top_aux {K : ℕ → ℕ} (hL : AltQuotientIso K) (hK : Monotone K)
    (h5 : 5 ≤ Fintype.card Λ) {G : Type} [Group G] [Finite G] {X : Type} [Finite X]
    [MulAction G X] [IsPretransitive G X] (φ : G →* alternatingGroup Λ)
    (hfac : ∀ g : G, (∀ y : X, g • y = y) → φ g = 1)
    (hk : K (Nat.card X) ≤ Fintype.card Λ) (hn : Nat.card X < (Fintype.card Λ).factorial / 2)
    (x : X) : (stabilizer G x).map φ ≠ ⊤ := by
  have := alternatingGroup.isSimpleGroup (α := Λ) (by rwa [Nat.card_eq_fintype_card])
  suffices ∀ n (G : Type) [Group G] [Finite G] (X : Type) [Finite X] [MulAction G X]
      [IsPretransitive G X] (φ : G →* alternatingGroup Λ), Nat.card G ≤ n →
      (∀ g : G, (∀ y : X, g • y = y) → φ g = 1) → K (Nat.card X) ≤ Fintype.card Λ →
      Nat.card X < (Fintype.card Λ).factorial / 2 → ∀ x : X, (stabilizer G x).map φ ≠ ⊤ from
    this (Nat.card G) G X φ le_rfl hfac hk hn x
  intro n
  induction n with
  | zero =>
    intro G _ _ _ _ _ _ _ hG
    have := Nat.card_pos (α := G)
    omega
  | succ n ih =>
    intro G _ _ X _ _ _ φ hG hfac hk hn x hx
    classical
    have hφ : Function.Surjective φ := fun a =>
      let ⟨g, _, e⟩ := Subgroup.mem_map.1 (hx ▸ Subgroup.mem_top a)
      ⟨g, e⟩
    by_cases hHtop : stabilizer G x = ⊤
    · obtain ⟨a, ha⟩ := exists_ne (1 : alternatingGroup Λ)
      obtain ⟨g, rfl⟩ := hφ a
      exact ha (hfac g fun y => by
        obtain ⟨g', rfl⟩ := exists_smul_eq G x y
        have hfix : ∀ u : G, u • x = x := fun u => mem_stabilizer_iff.1 (hHtop ▸ Subgroup.mem_top u)
        rw [hfix g', hfix g])
    obtain ⟨M, hMc, hHM⟩ := (eq_top_or_exists_le_coatom (stabilizer G x)).resolve_left hHtop
    set A := (MulAction.toPermHom G (G ⧸ M)).ker
    have hAnorm : A.Normal := MonoidHom.normal_ker _
    have hAM : A ≤ M := toPermHom_quotient_ker_le M
    have hcardY : Nat.card (G ⧸ M) ≤ Nat.card X := by
      rw [← Subgroup.index, ← index_stabilizer_of_transitive G x]
      exact index_le_of_le hHM
    have : (A.map φ).Normal := hAnorm.map φ hφ
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (A.map φ) with hbot | htop
    · exact not_toPermHom_ker_le_of_altQuotientIso hL hMc
        (eq_top_iff.2 (hx ▸ Subgroup.map_mono hHM)) ((hK hcardY).trans hk)
        ((Subgroup.map_eq_bot_iff _).1 hbot)
    · have hAφ : Function.Surjective (φ.comp A.subtype) := fun a =>
        let ⟨g, hg, e⟩ := Subgroup.mem_map.1 (htop ▸ Subgroup.mem_top a)
        ⟨⟨g, hg⟩, e⟩
      have hcardA : Nat.card A ≤ n := by
        have hc := Subgroup.card_lt_of_lt (lt_of_le_of_lt hAM (lt_top_iff_ne_top.2 hMc.1))
        rw [Subgroup.card_top] at hc
        omega
      have hOle : Nat.card (orbit A x) ≤ Nat.card X := Finite.card_subtype_le _
      have hrec := ih A (orbit A x) (φ.comp A.subtype) hcardA
        (fun a ha => orbit_ker_le_ker_of_normal h5 hAφ hfac x a fun z hz =>
          congrArg Subtype.val (ha ⟨z, hz⟩))
        ((hK hOle).trans hk) (lt_of_le_of_lt hOle hn) ⟨x, mem_orbit_self x⟩
      rw [stabilizer_orbit_self] at hrec
      exact hrec (stabilizer_normal_map_eq_top h5 hAφ hx (lt_of_le_of_lt hOle hn))

private def diagAction (A : Type*) [Group A] : A × A →* Perm A where
  toFun g := ⟨fun x => g.fst * x * g.snd⁻¹, fun x => g.fst⁻¹ * x * g.snd,
    fun _ => by group, fun _ => by group⟩
  map_one' := Perm.ext fun _ => by
    simp only [Equiv.coe_fn_mk, Prod.fst_one, Prod.snd_one, one_mul, inv_one, mul_one,
      Perm.coe_one, id_eq]
  map_mul' _ _ := Perm.ext fun _ => by
    simp only [Equiv.coe_fn_mk, Prod.fst_mul, Prod.snd_mul, Perm.coe_mul, Function.comp_apply,
      mul_inv_rev, mul_assoc]

/-- **Factorial-degree ceiling:** under `AltQuotientIso K` with `K` monotone, `5 ≤ k`, and
`K n ≤ k`, we necessarily have `n < k! / 2`. The diagonal action of `Alt(k) × Alt(k)` on `Alt(k)`
via `(a, b) • x = a * x * b⁻¹` is faithful and preprimitive with non-injective projection `fst`. -/
theorem lt_factorial_div_two {K : ℕ → ℕ} (hL : AltQuotientIso K) (hK : Monotone K)
    {n k : ℕ} (h5 : 5 ≤ k) (hk : K n ≤ k) : n < k.factorial / 2 := by
  classical
  by_contra hle
  let A := alternatingGroup (Fin k)
  have h5' : 5 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact h5
  have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by rwa [Nat.card_eq_fintype_card])
  obtain ⟨u, v, huv⟩ := alternatingGroup_nonabelian (Λ := Fin k) (by omega)
  have hu1 : u ≠ 1 := fun h => huv (by rw [h, one_mul, mul_one])
  have : Nontrivial A := ⟨⟨u, 1, hu1⟩⟩
  let ρ := diagAction A
  have hZ : Subgroup.center A = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right fun htop =>
      huv (Subgroup.mem_center_iff.1 (htop ▸ Subgroup.mem_top u) v).symm
  have hker : ρ.ker = ⊥ := eq_bot_iff.2 fun ⟨a, b⟩ h => by
    have hx : ∀ x : A, a * x * b⁻¹ = x := fun x => congrArg (fun p : Perm A => p x) h
    have hab : a = b := mul_inv_eq_one.1 (by simpa only [mul_one] using hx 1)
    have ha : a = 1 := Subgroup.mem_bot.1 <| hZ ▸ Subgroup.mem_center_iff.2 fun x =>
      (eq_mul_of_mul_inv_eq (hab ▸ hx x)).symm
    exact Prod.ext ha (hab ▸ ha)
  have : IsPretransitive ρ.range A := ⟨fun x y =>
    ⟨ρ.rangeRestrict (y * x⁻¹, 1), by change y * x⁻¹ * x * 1⁻¹ = y; group⟩⟩
  have hdiag (g : A) : ρ.rangeRestrict (g, g) ∈ stabilizer ρ.range (1 : A) :=
    show g * 1 * g⁻¹ = 1 from (mul_one g).symm ▸ mul_inv_cancel g
  have hprim : IsPreprimitive ρ.range A := (isCoatom_stabilizer_iff_preprimitive ρ.range 1).1
    ⟨fun htop => hu1 (by
        simpa only [mul_one, inv_one] using (mem_stabilizer_iff.1
          (htop ▸ Subgroup.mem_top (ρ.rangeRestrict (u, 1))) : u * 1 * 1⁻¹ = 1)),
      fun M hSM => by
        let N := M.comap (ρ.rangeRestrict.comp (MonoidHom.inl A A))
        have h1 (g : A) : ρ.rangeRestrict (g, g) ∈ M := hSM.le (hdiag g)
        have : N.Normal := ⟨fun a ha g => by
          simpa only [N, Subgroup.mem_comap, MonoidHom.comp_apply, MonoidHom.inl_apply, ← map_inv,
            ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, mul_one, mul_inv_cancel] using
              M.mul_mem (M.mul_mem (h1 g) ha) (M.inv_mem (h1 g))⟩
        have hNne : N ≠ ⊥ := fun hbot => by
          obtain ⟨m, hmM, hmS⟩ := exists_mem_notMem_of_lt hSM
          obtain ⟨⟨a, b⟩, rfl⟩ := ρ.rangeRestrict_surjective m
          have hmem : a * b⁻¹ ∈ N := by
            simpa only [N, Subgroup.mem_comap, MonoidHom.comp_apply, MonoidHom.inl_apply,
              ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, mul_inv_cancel] using
                M.mul_mem hmM (M.inv_mem (h1 b))
          exact hmS (mul_inv_eq_one.1 (Subgroup.mem_bot.1 (hbot ▸ hmem)) ▸ hdiag a)
        have hNtop := (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_left hNne
        refine eq_top_iff.2 fun m _ => ?_
        obtain ⟨⟨a, b⟩, rfl⟩ := ρ.rangeRestrict_surjective m
        simpa only [N, Subgroup.mem_comap, MonoidHom.comp_apply, MonoidHom.inl_apply, ← map_mul,
          Prod.mk_mul_mk, inv_mul_cancel_right, one_mul] using
            M.mul_mem (hNtop ▸ Subgroup.mem_top (a * b⁻¹) : a * b⁻¹ ∈ N) (h1 b)⟩
  obtain ⟨ψ, hψ, hψρ⟩ :=
    exists_factor_range ρ (MonoidHom.fst A A) (hker ▸ bot_le) Prod.fst_surjective
  have hinj := hL.injective_of_surjective A ρ.range hprim (Fin k) ψ hψ <| by
    rw [← Nat.card_eq_fintype_card, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact (hK (not_lt.1 hle)).trans hk
  have hker_u : (1, u) ∈ ρ.ker :=
    MonoidHom.ker_rangeRestrict ρ ▸
      MonoidHom.mem_ker.2 (hinj ((hψρ (1, u)).trans (map_one ψ).symm))
  exact hu1 (congrArg Prod.snd (Subgroup.mem_bot.1 (hker ▸ hker_u)))

/-- **Transitive groups** (Babai Lemma 8.3.1): for a transitive group `G ≤ Equiv.Perm Ω` and a
homomorphism `φ : G →* alternatingGroup Λ`, every point stabilizer maps to a proper subgroup of
`alternatingGroup Λ`. -/
-- mono-type: AltQuotientIso fixes Type
theorem stabilizer_map_ne_top {Ω : Type} [Fintype Ω] {K : ℕ → ℕ} (hL : AltQuotientIso K)
    (hK : Monotone K) (G : Subgroup (Perm Ω)) [IsPretransitive G Ω]
    (φ : G →* alternatingGroup Λ) (h5 : 5 ≤ Fintype.card Λ)
    (hk : K (Fintype.card Ω) ≤ Fintype.card Λ) (x : Ω) :
    (stabilizer G x).map φ ≠ ⊤ := by
  refine stab_map_ne_top_aux hL hK h5 φ (fun g hg => ?_)
    (by rwa [Nat.card_eq_fintype_card])
    (by rw [Nat.card_eq_fintype_card]; exact lt_factorial_div_two hL hK h5 hk) x
  have : g = 1 := Subtype.ext (Equiv.ext hg)
  rw [this, map_one]

/-- **Existence of an affected point** (Babai Lemma 8.3.3): if every orbit of `G ≤ Equiv.Perm Ω`
has size at most `N` with `K N ≤ |Λ|`, then some `x : Ω` has `(stabilizer G x).map φ ≠ ⊤`. -/
-- mono-type: AltQuotientIso fixes Type
theorem exists_affected {Ω : Type} [Finite Ω] {K : ℕ → ℕ} (hL : AltQuotientIso K) (hK : Monotone K)
    (G : Subgroup (Perm Ω)) (φ : G →* alternatingGroup Λ) (hφ : Function.Surjective φ)
    (h5 : 5 ≤ Fintype.card Λ) {N : ℕ} (hN : ∀ x : Ω, Nat.card (orbit G x) ≤ N)
    (hk : K N ≤ Fintype.card Λ) :
    ∃ x : Ω, (stabilizer G x).map φ ≠ ⊤ := by
  have := alternatingGroup.isSimpleGroup (α := Λ) (by rwa [Nat.card_eq_fintype_card])
  let Mo : Ω → Subgroup G := fun y => (MulAction.toPermHom G (orbit G y)).ker
  have hinf : ⨅ y, Mo y ≤ φ.ker := fun g hg => by
    have : g = 1 := Subtype.ext (Equiv.ext fun z =>
      (mem_toPermHom_orbit_ker g z).1 (Subgroup.mem_iInf.1 hg z) z (mem_orbit_self z))
    rw [this, MonoidHom.mem_ker, map_one]
  obtain ⟨y, hy⟩ := exists_le_ker_of_simple_of_le (alternatingGroup_nonabelian (by omega)) Mo
    (fun _ => MonoidHom.normal_ker _) φ hinf hφ
  refine ⟨y, ?_⟩
  have hOle := hN y
  have hrec := stab_map_ne_top_aux hL hK h5 (X := orbit G y) φ
    (fun g hg => hy ((mem_toPermHom_orbit_ker g y).2 fun z hz => congrArg Subtype.val (hg ⟨z, hz⟩)))
    ((hK hOle).trans hk) (lt_of_le_of_lt hOle (lt_factorial_div_two hL hK h5 hk))
    ⟨y, mem_orbit_self y⟩
  rwa [stabilizer_orbit_self] at hrec

end StabilizerImages

/-! ### 3. Kernel orbits and the Affected Orbit Lemma (Babai Prop. 8.3.6 & Cor. 8.3.7) -/

section KernelOrbits

private theorem relIndex_sup_of_normal {G : Type*} [Group G] [Finite G] (H N : Subgroup G)
    [N.Normal] : H.relIndex (H ⊔ N) = H.relIndex N := by
  have e1 := Subgroup.relIndex_mul_relIndex (H ⊓ N) H (H ⊔ N) inf_le_left le_sup_left
  have e2 := Subgroup.relIndex_mul_relIndex (H ⊓ N) N (H ⊔ N) inf_le_right le_sup_right
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_sup_right] at e2
  have hne : N.relIndex H ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h := e1.trans e2.symm
  rw [mul_comm (H.relIndex N)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) h

private theorem card_orbit_smul_of_normal {G Ω : Type*} [Group G] [MulAction G Ω] (N : Subgroup G)
    [N.Normal] (g : G) (x : Ω) : Nat.card (orbit N (g • x)) = Nat.card (orbit N x) := by
  have hset : orbit N (g • x) = (fun z => g • z) '' orbit N x := by
    ext z
    simp only [Set.mem_image, mem_orbit_iff]
    constructor
    · rintro ⟨n, rfl⟩
      have hn : g⁻¹ * (n : G) * g ∈ N := by
        simpa only [inv_inv] using (inferInstance : N.Normal).conj_mem n n.property g⁻¹
      refine ⟨(⟨g⁻¹ * n * g, hn⟩ : N) • x, ⟨⟨g⁻¹ * n * g, hn⟩, rfl⟩, ?_⟩
      rw [Subgroup.smul_def, ← mul_smul, ← mul_assoc, mul_inv_cancel_left, mul_smul]
      rfl
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨⟨g * n * g⁻¹, (inferInstance : N.Normal).conj_mem n n.property g⟩, ?_⟩
      rw [Subgroup.smul_def, mul_smul, mul_smul, inv_smul_smul]
      rfl
  rw [hset, Nat.card_image_of_injective (MulAction.injective g)]

/-- **Kernel orbit factorization** (Babai Proposition 8.3.6): for a surjective homomorphism
`φ : G →* H` and `y ∈ orbit G x`, `|orbit φ.ker y| * [H : φ(G_x)] = |orbit G x|`. -/
theorem card_orbit_ker_mul_index {Ω : Type*} {G : Type*} [Group G] [Finite G] [MulAction G Ω]
    {H : Type*} [Group H] (φ : G →* H) (hφ : Function.Surjective φ) (x y : Ω)
    (hy : y ∈ orbit G x) :
    Nat.card (orbit φ.ker y) * ((stabilizer G x).map φ).index = Nat.card (orbit G x) := by
  obtain ⟨g, rfl⟩ := hy
  rw [card_orbit_smul_of_normal]
  set S := stabilizer G x
  have hmap : (S.map φ).index = (S ⊔ φ.ker).index := by
    rw [Subgroup.index_map, φ.range_eq_top_of_surjective hφ, Subgroup.index_top, mul_one]
  have hN : Nat.card (orbit φ.ker x) = S.relIndex φ.ker := by
    rw [Nat.card_coe_set_eq, ← index_stabilizer]
    rfl
  have hG : Nat.card (orbit G x) = S.index := by
    rw [Nat.card_coe_set_eq, ← index_stabilizer]
  rw [hN, hmap, hG, ← relIndex_sup_of_normal]
  exact Subgroup.relIndex_mul_index le_sup_left

/-- **The Affected Orbit Lemma** (Babai Corollary 8.3.7): the kernel of a giant representation
`φ : G →* Equiv.Perm Λ` (`|Λ| ≥ 5`) splits every affected orbit into orbits of at most `1 / |Λ|`
of its size. -/
theorem affected_orbit {Ω Λ : Type*} [Finite Ω] [Fintype Λ] [DecidableEq Λ]
    {G : Subgroup (Perm Ω)} (φ : G →* Perm Λ) (hφ : IsGiant φ) (h5 : 5 ≤ Fintype.card Λ)
    {x : Ω} (hx : IsAffected φ x) :
    Fintype.card Λ * Nat.card (orbit φ.ker x) ≤ Nat.card (orbit G x) := by
  have h := card_orbit_ker_mul_index φ.rangeRestrict φ.rangeRestrict_surjective x x
    (mem_orbit_self x)
  rw [MonoidHom.ker_rangeRestrict] at h
  set L := (stabilizer G x).map φ
  have hmapR : (stabilizer G x).map φ.rangeRestrict = L.subgroupOf φ.range := by
    ext r
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, L]
    exact ⟨fun ⟨g, hg, hr⟩ => ⟨g, hg, hr ▸ rfl⟩, fun ⟨g, hg, hgr⟩ => ⟨g, hg, Subtype.ext hgr⟩⟩
  have hidx : Fintype.card Λ ≤ ((stabilizer G x).map φ.rangeRestrict).index := by
    rw [hmapR]
    refine le_trans ?_
      (Subgroup.relIndex_le_of_le_right (isGiant_iff φ |>.1 hφ) Subgroup.index_ne_zero_of_finite)
    refine card_le_index_of_ne_top h5 ?_
    rw [Ne, Subgroup.subgroupOf_eq_top]
    exact hx
  rw [← h, mul_comm]
  exact Nat.mul_le_mul_left _ hidx

end KernelOrbits

/-! ### 4. The Unaffected Stabilizer Theorem (Babai Theorem 8.3.5) -/

section UnaffectedStabilizer

variable {Ω Λ : Type} [Finite Ω] [Fintype Λ] [DecidableEq Λ]

/-- **The Unaffected Stabilizer Theorem** (Babai Theorem 8.3.5): for a giant representation
`φ : G →* Equiv.Perm Λ`, the pointwise stabilizer of `unaffectedSet φ` still maps onto a subgroup
containing `alternatingGroup Λ`. -/
-- mono-type: AltQuotientIso fixes Type
theorem unaffected_stabilizer {K : ℕ → ℕ} (hL : AltQuotientIso K) (hK : Monotone K)
    (G : Subgroup (Perm Ω)) (φ : G →* Perm Λ) (hφ : IsGiant φ) (h5 : 5 ≤ Fintype.card Λ)
    {N : ℕ} (hN : ∀ x : Ω, Nat.card (orbit G x) ≤ N) (hk : K N ≤ Fintype.card Λ) :
    alternatingGroup Λ ≤ (fixingSubgroup G (unaffectedSet φ)).map φ := by
  classical
  let G₁ : Subgroup (Perm Ω) := ((alternatingGroup Λ).comap φ).map G.subtype
  have hle : G₁ ≤ G := Subgroup.map_subtype_le _
  let φ₁ : G₁ →* alternatingGroup Λ :=
    (φ.comp (Subgroup.inclusion hle)).codRestrict (alternatingGroup Λ) fun ⟨_, g, hg, h⟩ => h ▸ hg
  have hφ₁s : Function.Surjective φ₁ := fun ⟨a, ha⟩ => by
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 ((isGiant_iff φ).1 hφ ha)
    exact ⟨⟨g, Subgroup.mem_map.2 ⟨g, Subgroup.mem_comap.2 (hg.symm ▸ ha), rfl⟩⟩, Subtype.ext hg⟩
  set D : Set Ω := unaffectedSet φ
  have hinv : ∀ (g : G₁) (x : Ω), x ∈ D → g • x ∈ D := fun g x hx => by
    change ¬ IsAffected φ (Subgroup.inclusion hle g • x)
    rwa [isAffected_smul_iff]
  have hFn : (fixingSubgroup G₁ D).Normal := ⟨fun f hf g => by
    rw [mem_fixingSubgroup_iff] at hf ⊢
    intro y hy
    rw [mul_smul, mul_smul, hf (g⁻¹ • y) (hinv g⁻¹ y hy), smul_inv_smul]⟩
  have : ((fixingSubgroup G₁ D).map φ₁).Normal := hFn.map φ₁ hφ₁s
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top
      (by rwa [Nat.card_eq_fintype_card] : 5 ≤ Nat.card Λ)
      (N := (fixingSubgroup G₁ D).map φ₁) with hbot | htop
  · exfalso
    have hFker : fixingSubgroup G₁ D ≤ φ₁.ker := (Subgroup.map_eq_bot_iff _).1 hbot
    let S : SubMulAction G₁ Ω := ⟨D, hinv⟩
    let ρ := MulAction.toPermHom G₁ S
    have hker : ρ.ker ≤ φ₁.ker := fun g hg => hFker (mem_fixingSubgroup_iff _ |>.2 fun y hy =>
      congrArg (fun p : Perm S => (p ⟨y, hy⟩ : Ω)) (MonoidHom.mem_ker.1 hg))
    obtain ⟨ψ, hψs, hψ⟩ := exists_factor_range ρ φ₁ hker hφ₁s
    have horb : ∀ y : S, Nat.card (orbit ρ.range y) ≤ N := fun y => by
      refine (Nat.card_le_card_of_injective
        (fun z : orbit ρ.range y => (⟨(z.val : Ω), by
          obtain ⟨p, hp⟩ := z.property
          obtain ⟨g, hg⟩ := p.property
          refine ⟨Subgroup.inclusion hle g, ?_⟩
          change g • (y : Ω) = (z.val : Ω)
          rw [← hp]
          change g • (y : Ω) = (((p : Perm S) y : S) : Ω)
          rw [← hg]
          rfl⟩ : orbit G (y : Ω)))
        fun a b hab => by
          simp only [Subtype.mk.injEq] at hab
          exact Subtype.ext (Subtype.ext hab)).trans (hN y)
    obtain ⟨y, hy⟩ := exists_affected hL hK ρ.range ψ hψs h5 horb hk
    apply hy
    rw [eq_top_iff]
    rintro ⟨b, hb⟩ _
    obtain ⟨g, hg, hgb⟩ := Subgroup.mem_map.1 (not_not.1 y.property hb)
    let g₁ : G₁ := ⟨g, Subgroup.mem_map.2 ⟨g, Subgroup.mem_comap.2 (hgb.symm ▸ hb), rfl⟩⟩
    exact Subgroup.mem_map.2 ⟨ρ.rangeRestrict g₁, Subtype.ext (mem_stabilizer_iff.1 hg),
      (hψ g₁).trans (Subtype.ext hgb)⟩
  · intro a ha
    obtain ⟨σ, hσ, hσa⟩ :=
      Subgroup.mem_map.1 (htop ▸ Subgroup.mem_top (⟨a, ha⟩ : alternatingGroup Λ))
    exact Subgroup.mem_map.2 ⟨Subgroup.inclusion hle σ, hσ, congrArg Subtype.val hσa⟩

end UnaffectedStabilizer

/-! ### 5. Boundary witnesses -/

private example (φ : (⊤ : Subgroup (Perm (Fin 0))) →* Perm (Fin 5)) :
    unaffectedSet φ = ∅ :=
  Set.eq_empty_of_isEmpty _

private example :
    unaffectedSet (MonoidHom.id (Perm (Fin 1)) |>.comp (⊤ : Subgroup (Perm (Fin 1))).subtype) =
      Set.univ := by
  ext x
  simp only [mem_unaffectedSet, isAffected_iff, not_not, Set.mem_univ, iff_true]
  intro σ _
  have hσ : σ = 1 := Subsingleton.elim σ 1
  subst hσ
  exact Subgroup.one_mem _

private example (x : Fin 5) :
    IsAffected ((⊤ : Subgroup (Perm (Fin 5))).subtype) x := by
  intro hle
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨z, hzx, hzy⟩ : ∃ z : Fin 5, z ≠ x ∧ z ≠ y := by
    fin_cases x <;> fin_cases y <;> first | exact (hy rfl).elim | decide
  have hmem : Equiv.swap x y * Equiv.swap y z ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hy.symm, Equiv.Perm.sign_swap hzy.symm]
    decide
  obtain ⟨g, hg, hgx⟩ := Subgroup.mem_map.1 (hle hmem)
  have hfix : (g : Perm (Fin 5)) x = x := mem_stabilizer_iff.1 hg
  have hmove : (Equiv.swap x y * Equiv.swap y z) x = y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy.symm hzx.symm, Equiv.swap_apply_left]
  exact hy (by rw [← hmove, ← hgx, Subgroup.coe_subtype, hfix])

private example : 4 < (5 : ℕ).factorial / 2 :=
  lt_factorial_div_two altQuotientIso_succ (fun _ _ h => Nat.add_le_add_right h 1) le_rfl le_rfl

end Cslib.GroupTheory.Perm.AltQuotient
