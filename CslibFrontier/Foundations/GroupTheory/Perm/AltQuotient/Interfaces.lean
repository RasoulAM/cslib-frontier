/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# CFSG-Free Group-Theoretic Interfaces for Babai's Algorithm

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It freezes the two pure-math group-theoretic interface contracts that
decouple the combinatorial and alternating-quotient layers from the CFSG-free primitive-group
bounds:

* `AltQuotientIso K` (Babai Lemma 8.2.4 / Helfgott Lemma 4.1 / Pyber Lemma 12): every surjective
  homomorphism from a finite preprimitive permutation group `G ≤ Equiv.Perm Ω` onto
  `alternatingGroup Λ` with `K (Fintype.card Ω) ≤ Fintype.card Λ` is injective.
* `TransitivityBound T` (Wielandt's transitivity bound / Babai §13.1): every `t`-transitive
  subgroup `G ≤ Equiv.Perm Λ` with `t ≤ Fintype.card Λ` not containing `alternatingGroup Λ`
  satisfies `t ≤ T (Fintype.card Λ)`.

Both interfaces are proved satisfiable via elementary non-vacuity witnesses (`altQuotientIso_succ`,
`transitivityBound_id`), support threshold monotonicity (`AltQuotientIso.mono`,
`TransitivityBound.mono`), and reduce cleanly to canonical `Fin n` domains
(`AltQuotientIso.of_fin`, `TransitivityBound.of_fin`).

## Main definitions

* `Cslib.GroupTheory.Perm.AltQuotient.AltQuotientIso`: injectivity contract for large alternating
  quotients of finite preprimitive permutation groups.
* `Cslib.GroupTheory.Perm.AltQuotient.TransitivityBound`: transitivity ceiling for subgroups of
  `Equiv.Perm Λ` not containing `alternatingGroup Λ`.

## Main results

* `Cslib.GroupTheory.Perm.AltQuotient.AltQuotientIso.mono`,
  `AltQuotientIso.bijective_of_surjective`, `AltQuotientIso.ker_eq_bot_of_surjective`,
  `AltQuotientIso.mulEquivOfSurjective`, `AltQuotientIso.of_fin`: monotonicity, isomorphism
  characterization, and `Fin`-domain reduction for `AltQuotientIso`.
* `Cslib.GroupTheory.Perm.AltQuotient.TransitivityBound.mono`,
  `TransitivityBound.alternatingGroup_le_of_lt`, `TransitivityBound.of_fin`: monotonicity, giant
  contrapositive, and `Fin`-domain reduction for `TransitivityBound`.
* `Cslib.GroupTheory.Perm.AltQuotient.altQuotientIso_succ`, `transitivityBound_id`: elementary
  satisfiability witnesses proving neither contract is vacuous or contradictory.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically the source file
  lean/GraphIso/AltQuot/Interfaces.lean.
  Modifications (Apache-2.0 Section 4(b)): placed in `Cslib.GroupTheory.Perm.AltQuotient` on Lean
  4.38, packaged `AltQuotientIso` and `TransitivityBound` as documented `Prop`-valued structures,
  dropped the unused `[DecidableEq Ω]` hypothesis from `AltQuotientIso`, minimized `@[expose]`,
  and added monotonicity, isomorphism, giant-contrapositive, `Fin`-reduction, and a scoped `grind`
  interface lemma.
* [Babai2017GraphIsomorphism]: Babai's Lemma 8.2.4 and Section 13.1 (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: primitive and multiply transitive permutation groups.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm.AltQuotient

open Equiv MulAction
open scoped Pointwise

/-! ### 1. Alternating-quotient injectivity contract -/

/-- **Alternating-quotient injectivity contract** with threshold function `K : ℕ → ℕ`: every
surjective homomorphism from a finite preprimitive permutation group `G ≤ Equiv.Perm Ω` onto
`alternatingGroup Λ` with `K (Fintype.card Ω) ≤ Fintype.card Λ` is injective. -/
structure AltQuotientIso (K : ℕ → ℕ) : Prop where
  /-- Any epimorphism from a preprimitive subgroup `G ≤ Equiv.Perm Ω` onto `alternatingGroup Λ`
  with `K |Ω| ≤ |Λ|` is injective. -/
  injective_of_surjective :
    ∀ (Ω : Type) [Fintype Ω] (G : Subgroup (Perm Ω)), IsPreprimitive G Ω →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (φ : G →* alternatingGroup Λ),
        Function.Surjective φ → K (Fintype.card Ω) ≤ Fintype.card Λ → Function.Injective φ

namespace AltQuotientIso

/-- `AltQuotientIso` is monotone in the threshold function `K`. -/
theorem mono {K K' : ℕ → ℕ} (hK : AltQuotientIso K) (hle : ∀ n, K n ≤ K' n) :
    AltQuotientIso K' :=
  ⟨fun Ω _ G hG Λ _ _ φ hφ hk => hK.injective_of_surjective Ω G hG Λ φ hφ ((hle _).trans hk)⟩

/-- Any epimorphism meeting the `AltQuotientIso` threshold is bijective. -/
theorem bijective_of_surjective {K : ℕ → ℕ} (hK : AltQuotientIso K)
    {Ω : Type} [Fintype Ω] {G : Subgroup (Perm Ω)} (hG : IsPreprimitive G Ω)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {φ : G →* alternatingGroup Λ}
    (hφ : Function.Surjective φ) (hk : K (Fintype.card Ω) ≤ Fintype.card Λ) :
    Function.Bijective φ :=
  ⟨hK.injective_of_surjective Ω G hG Λ φ hφ hk, hφ⟩

/-- Any epimorphism meeting the `AltQuotientIso` threshold has trivial kernel. -/
theorem ker_eq_bot_of_surjective {K : ℕ → ℕ} (hK : AltQuotientIso K)
    {Ω : Type} [Fintype Ω] {G : Subgroup (Perm Ω)} (hG : IsPreprimitive G Ω)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {φ : G →* alternatingGroup Λ}
    (hφ : Function.Surjective φ) (hk : K (Fintype.card Ω) ≤ Fintype.card Λ) :
    φ.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff φ).2 (hK.injective_of_surjective Ω G hG Λ φ hφ hk)

/-- Construct the group isomorphism `G ≃* alternatingGroup Λ` from a surjective homomorphism
meeting the `AltQuotientIso` threshold. -/
noncomputable def mulEquivOfSurjective {K : ℕ → ℕ} (hK : AltQuotientIso K)
    {Ω : Type} [Fintype Ω] {G : Subgroup (Perm Ω)} (hG : IsPreprimitive G Ω)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {φ : G →* alternatingGroup Λ}
    (hφ : Function.Surjective φ) (hk : K (Fintype.card Ω) ≤ Fintype.card Λ) :
    G ≃* alternatingGroup Λ :=
  MulEquiv.ofBijective φ (hK.bijective_of_surjective hG hφ hk)

/-- Applying `mulEquivOfSurjective` agrees with the underlying homomorphism `φ`. -/
@[simp, scoped grind =] theorem mulEquivOfSurjective_apply {K : ℕ → ℕ} (hK : AltQuotientIso K)
    {Ω : Type} [Fintype Ω] {G : Subgroup (Perm Ω)} (hG : IsPreprimitive G Ω)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {φ : G →* alternatingGroup Λ}
    (hφ : Function.Surjective φ) (hk : K (Fintype.card Ω) ≤ Fintype.card Λ) (g : G) :
    hK.mulEquivOfSurjective hG hφ hk g = φ g := by
  rfl

private theorem isPreprimitive_map_permCongr {Ω Ω' : Type} (e : Ω ≃ Ω')
    {G : Subgroup (Perm Ω)} (hG : IsPreprimitive G Ω) :
    IsPreprimitive (G.map (Equiv.permCongrHom e).toMonoidHom) Ω' := by
  let eG : G ≃* G.map (Equiv.permCongrHom e).toMonoidHom :=
    Subgroup.equivMapOfInjective G (Equiv.permCongrHom e).toMonoidHom
      (Equiv.permCongrHom e).injective
  have hequiv : ∀ (g : G) (x : Ω), e (g • x) = eG g • e x := fun g x => by
    change e ((g : Perm Ω) x) = (Equiv.permCongr e (g : Perm Ω)) (e x)
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have : IsPreprimitive G Ω := hG
  have htrans : IsPretransitive (G.map (Equiv.permCongrHom e).toMonoidHom) Ω' := ⟨fun x' y' => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e.symm x') (e.symm y')
    refine ⟨eG g, ?_⟩
    have h := hequiv g (e.symm x')
    rw [hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm⟩
  exact
    { toIsPretransitive := htrans
      isTrivialBlock_of_isBlock := fun {B} hB => by
        have hpre : IsBlock G (e ⁻¹' B) := by
          rw [isBlock_iff_smul_eq_or_disjoint] at hB ⊢
          intro g
          have hset : g • (e ⁻¹' B) = e ⁻¹' (eG g • B) := by
            ext x
            simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem]
            have hinv : e (g⁻¹ • x) = (eG g)⁻¹ • e x := by
              have := hequiv g⁻¹ x
              rwa [map_inv] at this
            rw [← hinv]
          rw [hset]
          rcases hB (eG g) with heq | hdisj
          · exact Or.inl (congrArg (e ⁻¹' ·) heq)
          · exact Or.inr (hdisj.preimage e)
        rcases hG.isTrivialBlock_of_isBlock hpre with hsub | huniv
        · refine Or.inl (fun x hx y hy => ?_)
          have hxy := hsub (x := e.symm x) (by simpa only [Set.mem_preimage,
            Equiv.apply_symm_apply] using hx) (y := e.symm y) (by simpa only [Set.mem_preimage,
            Equiv.apply_symm_apply] using hy)
          simpa only [Equiv.apply_symm_apply] using congrArg e hxy
        · refine Or.inr (Set.eq_univ_of_forall fun y => ?_)
          have hy : e.symm y ∈ e ⁻¹' B := by rw [huniv]; trivial
          simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hy }

private noncomputable def altCongrEquiv {Λ Λ' : Type} [Fintype Λ] [DecidableEq Λ]
    [Fintype Λ'] [DecidableEq Λ'] (e : Λ ≃ Λ') :
    alternatingGroup Λ ≃* alternatingGroup Λ' :=
  (Subgroup.equivMapOfInjective (alternatingGroup Λ) (Equiv.permCongrHom e).toMonoidHom
    (Equiv.permCongrHom e).injective).trans (MulEquiv.subgroupCongr (by
      ext σ
      simp only [Subgroup.mem_map, Perm.mem_alternatingGroup]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        change Perm.sign (Equiv.permCongr e τ) = 1
        rw [Perm.sign_permCongr, hτ]
      · intro hσ
        refine ⟨Equiv.permCongr e.symm σ, ?_, ?_⟩
        · rw [Perm.sign_permCongr, hσ]
        · ext x
          change e ((Equiv.permCongr e.symm σ) (e.symm x)) = σ x
          simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]))

/-- To establish `AltQuotientIso K`, it suffices to prove the statement on canonical `Fin n` and
`Fin k` domains. -/
theorem of_fin {K : ℕ → ℕ}
    (h : ∀ (n : ℕ) (G : Subgroup (Perm (Fin n))), IsPreprimitive G (Fin n) →
      ∀ (k : ℕ) (φ : G →* alternatingGroup (Fin k)),
        Function.Surjective φ → K n ≤ k → Function.Injective φ) :
    AltQuotientIso K := by
  refine ⟨fun Ω _ G hG Λ _ _ φ hφ hk => ?_⟩
  let eΩ : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let eΛ : Λ ≃ Fin (Fintype.card Λ) := Fintype.equivFin Λ
  let G' : Subgroup (Perm (Fin (Fintype.card Ω))) := G.map (Equiv.permCongrHom eΩ).toMonoidHom
  let eG : G ≃* G' :=
    Subgroup.equivMapOfInjective G (Equiv.permCongrHom eΩ).toMonoidHom
      (Equiv.permCongrHom eΩ).injective
  let eA : alternatingGroup Λ ≃* alternatingGroup (Fin (Fintype.card Λ)) := altCongrEquiv eΛ
  let φ' : G' →* alternatingGroup (Fin (Fintype.card Λ)) :=
    eA.toMonoidHom.comp (φ.comp eG.symm.toMonoidHom)
  have hφ' : Function.Surjective φ' := eA.surjective.comp (hφ.comp eG.symm.surjective)
  have hinj' : Function.Injective φ' :=
    h (Fintype.card Ω) G' (isPreprimitive_map_permCongr eΩ hG) (Fintype.card Λ) φ' hφ' hk
  intro a b hab
  apply eG.injective
  apply hinj'
  change eA (φ (eG.symm (eG a))) = eA (φ (eG.symm (eG b)))
  rw [eG.symm_apply_apply, eG.symm_apply_apply, hab]

end AltQuotientIso

/-- **Satisfiability of `AltQuotientIso`**: for `k ≥ n + 1`, there is no epimorphism from a
permutation group on `n ≥ 2` points onto `Alt(k)` (`n! < (n + 1)! / 2`), while `Perm Ω` is
subsingleton for `n ≤ 1`. -/
theorem altQuotientIso_succ : AltQuotientIso (· + 1) := by
  refine ⟨fun Ω _ G _ Λ _ _ φ hφ hk => ?_⟩
  classical
  set n := Fintype.card Ω with hn
  set k := Fintype.card Λ with hkdef
  by_cases hn1 : n ≤ 1
  · have hsub : Subsingleton (Perm Ω) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_perm]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn1 with h0 | h1
      · rw [← hn, h0, Nat.factorial_zero]
      · rw [← hn, h1, Nat.factorial_one]
    have : Subsingleton G := ⟨fun a b => Subtype.ext (Subsingleton.elim (a : Perm Ω) b)⟩
    exact Function.injective_of_subsingleton _
  · exfalso
    have hk' : n + 1 ≤ k := hk
    have : Nontrivial Λ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have h1 := Nat.card_le_card_of_surjective φ hφ
    have h2 : Nat.card G ≤ Nat.card (Perm Ω) :=
      Nat.card_le_card_of_injective G.subtype G.subtype_injective
    have hA : Nat.card (alternatingGroup Λ) = k.factorial / 2 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]
    have hP : Nat.card (Perm Ω) = n.factorial := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card]
    have hle : k.factorial / 2 ≤ n.factorial := by
      rw [← hA, ← hP]
      exact h1.trans h2
    have hfac : (n + 1).factorial ≤ k.factorial := Nat.factorial_le hk'
    have hsucc : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hev : 2 ∣ k.factorial := Nat.dvd_factorial two_pos (by omega)
    have h2k : 2 * (k.factorial / 2) = k.factorial := Nat.mul_div_cancel' hev
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    nlinarith

/-! ### 2. Multiple-transitivity bound contract -/

/-- **Multiple-transitivity bound contract** with threshold function `T : ℕ → ℕ`: every
`t`-transitive subgroup `G ≤ Equiv.Perm Λ` with `t ≤ Fintype.card Λ` not containing
`alternatingGroup Λ` satisfies `t ≤ T (Fintype.card Λ)`. -/
structure TransitivityBound (T : ℕ → ℕ) : Prop where
  /-- Any `t`-transitive subgroup on `Λ` (`t ≤ |Λ|`) missing `alternatingGroup Λ` has
  `t ≤ T |Λ|`. -/
  le_bound :
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (G : Subgroup (Perm Λ)) (t : ℕ),
      t ≤ Fintype.card Λ → IsMultiplyPretransitive G Λ t → ¬ alternatingGroup Λ ≤ G →
        t ≤ T (Fintype.card Λ)

namespace TransitivityBound

/-- `TransitivityBound` is monotone in the threshold function `T`. -/
theorem mono {T T' : ℕ → ℕ} (hT : TransitivityBound T) (hle : ∀ k, T k ≤ T' k) :
    TransitivityBound T' :=
  ⟨fun Λ _ _ G t ht hG hA => (hT.le_bound Λ G t ht hG hA).trans (hle _)⟩

/-- **Giant contrapositive.** If a `t`-transitive subgroup `G ≤ Equiv.Perm Λ` satisfies
`T |Λ| < t ≤ |Λ|`, then `alternatingGroup Λ ≤ G`. -/
theorem alternatingGroup_le_of_lt {T : ℕ → ℕ} (hT : TransitivityBound T)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {G : Subgroup (Perm Λ)} {t : ℕ}
    (ht : t ≤ Fintype.card Λ) (hG : IsMultiplyPretransitive G Λ t) (hlt : T (Fintype.card Λ) < t) :
    alternatingGroup Λ ≤ G := by
  by_contra hA
  have hle := hT.le_bound Λ G t ht hG hA
  omega

private theorem isMultiplyPretransitive_map_permCongr {Λ Λ' : Type} (e : Λ ≃ Λ')
    {G : Subgroup (Perm Λ)} {t : ℕ} (hG : IsMultiplyPretransitive G Λ t) :
    IsMultiplyPretransitive (G.map (Equiv.permCongrHom e).toMonoidHom) Λ' t := by
  let eG : G ≃* G.map (Equiv.permCongrHom e).toMonoidHom :=
    Subgroup.equivMapOfInjective G (Equiv.permCongrHom e).toMonoidHom
      (Equiv.permCongrHom e).injective
  have : IsMultiplyPretransitive G Λ t := hG
  refine ⟨fun x' y' => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (x'.trans e.symm.toEmbedding)
    (y'.trans e.symm.toEmbedding)
  refine ⟨eG g, ?_⟩
  ext i
  have hi := congrArg (fun f : Fin t ↪ Λ => e (f i)) hg
  change (Equiv.permCongr e (g : Perm Λ)) (x' i) = y' i
  simpa only [Equiv.permCongr_apply, smul_apply, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Subgroup.smul_def, Perm.smul_def, Equiv.apply_symm_apply] using hi

/-- To establish `TransitivityBound T`, it suffices to prove the bound on canonical `Fin k`
domains. -/
theorem of_fin {T : ℕ → ℕ}
    (h : ∀ (k : ℕ) (G : Subgroup (Perm (Fin k))) (t : ℕ),
      t ≤ k → IsMultiplyPretransitive G (Fin k) t → ¬ alternatingGroup (Fin k) ≤ G → t ≤ T k) :
    TransitivityBound T := by
  refine ⟨fun Λ _ _ G t ht hG hA => ?_⟩
  let e : Λ ≃ Fin (Fintype.card Λ) := Fintype.equivFin Λ
  let G' : Subgroup (Perm (Fin (Fintype.card Λ))) := G.map (Equiv.permCongrHom e).toMonoidHom
  refine h (Fintype.card Λ) G' t ht (isMultiplyPretransitive_map_permCongr e hG) fun hle => hA ?_
  intro σ hσ
  have hmem : Equiv.permCongr e σ ∈ G' := hle (by
    rw [Perm.mem_alternatingGroup, Perm.sign_permCongr]
    exact Perm.mem_alternatingGroup.1 hσ)
  obtain ⟨τ, hτ, heq⟩ := Subgroup.mem_map.1 hmem
  exact ((Equiv.permCongrHom e).injective heq) ▸ hτ

end TransitivityBound

/-- **Satisfiability of `TransitivityBound`**: the identity function `id` trivially bounds `t`
because `t ≤ Fintype.card Λ` is assumed. -/
theorem transitivityBound_id : TransitivityBound id :=
  ⟨fun _ _ _ _ _ ht _ _ => ht⟩

end Cslib.GroupTheory.Perm.AltQuotient
