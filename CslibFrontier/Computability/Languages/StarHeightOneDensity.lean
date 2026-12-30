/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.DensityCharacterization
public import CslibFrontier.Computability.Languages.LanguageHom
public import CslibFrontier.Computability.Languages.StarHeight
import CslibFrontier.Computability.Languages.DensityClosure
import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Basic.Finite.Sum

/-!
# Star height one and polynomial density

Theorem 3.9 [Yu1997, §3.5, p. 82]: a regular language is of star height one if and only if it is
the image of a regular language of polynomial density under a finite substitution.

Star height one is read as "at most one", as in the chapter's proof, which starts from an
arbitrary expression of star height one: a finite language (star height zero) is also such an
image. `IsRegular.starHeight_eq_one_iff` gives the reading "exactly one", which adds that the
language is infinite.

The chapter proves the "only if" direction by renaming each starred subexpression `e*` to a new
letter `ē*`. The proof here is a structural induction on the expression instead: the images of
regular languages of polynomial density under finite substitutions contain the finite languages
and the stars of finite languages, and are closed under union and concatenation (Theorem 3.8 (d)
and (f) bound the densities). The "if" direction, which the chapter calls obvious, uses
Theorem 3.6: a regular language of polynomial density is a finite union of languages
`x y₁* z₁ ⋯ y_m* z_m`, and a finite substitution maps such a language to a concatenation of finite
languages and stars of finite languages.

## Main results

* `Cslib.ForMathlib.Language.exists_starHeight_le_one_iff`: Theorem 3.9 for languages given by a
  regular expression of star height at most one.
* `Cslib.ForMathlib.Language.IsRegular.starHeight_le_one_iff`,
  `Cslib.ForMathlib.Language.IsRegular.starHeight_eq_one_iff`: the same for the star height of a
  regular language over a finite alphabet.

## References

* [S. Yu, *Regular Languages*][Yu1997]
-/

public section

open scoped Computability

universe u

namespace Cslib.ForMathlib.Language

open _root_.Language Cslib.ForMathlib.RegularExpression

variable {α : Type u}

/-! ### Images of languages of polynomial density -/

/-- `L` is the image of a regular language of polynomial density under a finite substitution. -/
private def IsPolySubst (L : _root_.Language α) : Prop :=
  ∃ (β : Type u) (_ : Finite β) (P : _root_.Language β) (τ : β → _root_.Language α),
    P.IsRegular ∧ (∃ C k, ∀ n, density P n ≤ C * (n + 1) ^ k) ∧ (∀ b, (τ b).Finite) ∧
      subst τ P = L

private theorem isPolySubst_of_finite {L : _root_.Language α} (hL : L.Finite) :
    IsPolySubst L :=
  ⟨PUnit, inferInstance, starChain [PUnit.unit] [], fun _ => L, isRegular_starChain _ _,
    ⟨1, 0, fun n => by simpa using density_starChain_le [PUnit.unit] [] n⟩, fun _ => hL,
    by simp [starChain]⟩

private theorem isPolySubst_kstar_of_finite {L : _root_.Language α} (hL : L.Finite) :
    IsPolySubst (L∗) :=
  ⟨PUnit, inferInstance, starChain [] [([PUnit.unit], [])], fun _ => L, isRegular_starChain _ _,
    ⟨1, 0, fun n => by simpa using density_starChain_le [] [([PUnit.unit], [])] n⟩,
    fun _ => hL, by simp [starChain, subst_kstar]⟩

private theorem IsPolySubst.add {A B : _root_.Language α} (hA : IsPolySubst A)
    (hB : IsPolySubst B) : IsPolySubst (A + B) := by
  obtain ⟨β₁, _, P₁, τ₁, hP₁, ⟨C₁, k₁, hC₁⟩, hτ₁, rfl⟩ := hA
  obtain ⟨β₂, _, P₂, τ₂, hP₂, ⟨C₂, k₂, hC₂⟩, hτ₂, rfl⟩ := hB
  refine ⟨β₁ ⊕ β₂, inferInstance, map Sum.inl P₁ + map Sum.inr P₂, Sum.elim τ₁ τ₂,
    Cslib.Language.IsRegular.add (Cslib.Language.IsRegular.map _ hP₁)
      (Cslib.Language.IsRegular.map _ hP₂), ⟨C₁ + C₂, max k₁ k₂, fun n => ?_⟩,
    fun | .inl b => hτ₁ b | .inr b => hτ₂ b,
    by simp only [map_add, subst_map, Sum.elim_comp_inl, Sum.elim_comp_inr]⟩
  calc density _ n ≤ density (map Sum.inl P₁) n + density (map Sum.inr P₂) n :=
        (density_add _ _ n).1
    _ ≤ C₁ * (n + 1) ^ k₁ + C₂ * (n + 1) ^ k₂ := add_le_add
        ((density_map_le _ _ n).trans (hC₁ n)) ((density_map_le _ _ n).trans (hC₂ n))
    _ ≤ (C₁ + C₂) * (n + 1) ^ max k₁ k₂ := by
        rw [add_mul]
        exact add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..)))

private theorem IsPolySubst.mul {A B : _root_.Language α} (hA : IsPolySubst A)
    (hB : IsPolySubst B) : IsPolySubst (A * B) := by
  obtain ⟨β₁, _, P₁, τ₁, hP₁, ⟨C₁, k₁, hC₁⟩, hτ₁, rfl⟩ := hA
  obtain ⟨β₂, _, P₂, τ₂, hP₂, ⟨C₂, k₂, hC₂⟩, hτ₂, rfl⟩ := hB
  exact ⟨β₁ ⊕ β₂, inferInstance, map Sum.inl P₁ * map Sum.inr P₂, Sum.elim τ₁ τ₂,
    Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.map _ hP₁)
      (Cslib.Language.IsRegular.map _ hP₂),
    ⟨C₁ * C₂, k₁ + k₂ + 1, density_mul_le_pow (fun n => (density_map_le _ _ n).trans (hC₁ n))
      (fun n => (density_map_le _ _ n).trans (hC₂ n))⟩,
    fun | .inl b => hτ₁ b | .inr b => hτ₂ b,
    by simp only [map_mul, subst_map, Sum.elim_comp_inl, Sum.elim_comp_inr]⟩

private theorem isPolySubst_of_starHeight_le_one :
    ∀ r : RegularExpression α, starHeight r ≤ 1 → IsPolySubst r.matches'
  | .zero, _ => isPolySubst_of_finite (finite_matches'_of_starHeight_eq_zero _ rfl)
  | .epsilon, _ => isPolySubst_of_finite (finite_matches'_of_starHeight_eq_zero _ rfl)
  | .char _, _ => isPolySubst_of_finite (finite_matches'_of_starHeight_eq_zero _ rfl)
  | .plus r s, h => by
    have h : max (starHeight r) (starHeight s) ≤ 1 := h
    exact (isPolySubst_of_starHeight_le_one r (by omega)).add
      (isPolySubst_of_starHeight_le_one s (by omega))
  | .comp r s, h => by
    have h : max (starHeight r) (starHeight s) ≤ 1 := h
    exact (isPolySubst_of_starHeight_le_one r (by omega)).mul
      (isPolySubst_of_starHeight_le_one s (by omega))
  | .star r, h => by
    have h : starHeight r + 1 ≤ 1 := h
    exact isPolySubst_kstar_of_finite (finite_matches'_of_starHeight_eq_zero r (by omega))

/-! ### Expressions of star height at most one -/

/-- `L` is denoted by a regular expression of star height at most one. -/
private def HasStarHeightLeOne (L : _root_.Language α) : Prop :=
  ∃ r : RegularExpression α, r.matches' = L ∧ starHeight r ≤ 1

private theorem hasStarHeightLeOne_of_finite {L : _root_.Language α} (hL : L.Finite) :
    HasStarHeightLeOne L := by
  obtain ⟨r, hr, hm⟩ := Cslib.Language.exists_starHeight_zero_of_finite hL
  exact ⟨r, hm, by omega⟩

private theorem hasStarHeightLeOne_kstar_of_finite {L : _root_.Language α} (hL : L.Finite) :
    HasStarHeightLeOne (L∗) := by
  obtain ⟨r, hr, rfl⟩ := Cslib.Language.exists_starHeight_zero_of_finite hL
  exact ⟨r.star, rfl, by change starHeight r + 1 ≤ 1; omega⟩

private theorem HasStarHeightLeOne.add {A B : _root_.Language α} (hA : HasStarHeightLeOne A)
    (hB : HasStarHeightLeOne B) : HasStarHeightLeOne (A + B) := by
  obtain ⟨r, rfl, hr⟩ := hA
  obtain ⟨s, rfl, hs⟩ := hB
  exact ⟨r.plus s, rfl, max_le hr hs⟩

private theorem HasStarHeightLeOne.mul {A B : _root_.Language α} (hA : HasStarHeightLeOne A)
    (hB : HasStarHeightLeOne B) : HasStarHeightLeOne (A * B) := by
  obtain ⟨r, rfl, hr⟩ := hA
  obtain ⟨s, rfl, hs⟩ := hB
  exact ⟨r.comp s, rfl, max_le hr hs⟩

private theorem hasStarHeightLeOne_iSup {N : ℕ} (A : Fin N → _root_.Language α)
    (h : ∀ i, HasStarHeightLeOne (A i)) : HasStarHeightLeOne (⨆ i, A i) := by
  induction N with
  | zero =>
    convert hasStarHeightLeOne_of_finite (L := 0) Set.finite_empty
    ext w
    simp only [mem_iSup, notMem_zero, IsEmpty.exists_iff]
  | succ N ih =>
    convert (h 0).add (ih (fun i => A i.succ) fun i => h _)
    ext w
    simp only [mem_iSup, mem_add, Fin.exists_fin_succ]

private theorem hasStarHeightLeOne_subst_starChain {β : Type*} {τ : β → _root_.Language α}
    (hτ : ∀ b, (τ b).Finite) (x : List β) (l : List (List β × List β)) :
    HasStarHeightLeOne (subst τ (starChain x l)) := by
  induction l generalizing x with
  | nil => simpa [starChain] using hasStarHeightLeOne_of_finite (substWord_finite hτ x)
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    simp only [starChain, map_mul, subst_kstar, subst_singleton]
    exact ((hasStarHeightLeOne_of_finite (substWord_finite hτ x)).mul
      (hasStarHeightLeOne_kstar_of_finite (substWord_finite hτ y))).mul (ih z)

/-! ### Theorem 3.9 -/

/-- **Theorem 3.9** [Yu1997, §3.5, p. 82]: a language is denoted by a regular expression of star
height at most one if and only if it is the image of a regular language of polynomial density
under a finite substitution. -/
theorem exists_starHeight_le_one_iff {L : _root_.Language α} :
    (∃ r : RegularExpression α, r.matches' = L ∧ starHeight r ≤ 1) ↔
      ∃ (β : Type u) (_ : Finite β) (P : _root_.Language β) (τ : β → _root_.Language α),
        P.IsRegular ∧ (∃ C k, ∀ n, density P n ≤ C * (n + 1) ^ k) ∧ (∀ b, (τ b).Finite) ∧
          subst τ P = L := by
  constructor
  · rintro ⟨r, rfl, hr⟩
    exact isPolySubst_of_starHeight_le_one r hr
  · rintro ⟨β, _, P, τ, hP, ⟨C, k, hC⟩, hτ, rfl⟩
    obtain ⟨N, x, l, -, rfl⟩ := (IsRegular.exists_density_le_iff hP k).1 ⟨C, hC⟩
    rw [subst_iSup]
    exact hasStarHeightLeOne_iSup _ fun i => hasStarHeightLeOne_subst_starChain hτ _ _

/-- **Theorem 3.9** [Yu1997, §3.5, p. 82] for the star height of a regular language over a finite
alphabet: it is at most one if and only if the language is the image of a regular language of
polynomial density under a finite substitution. -/
theorem IsRegular.starHeight_le_one_iff [Finite α] {L : _root_.Language α} (h : L.IsRegular) :
    Cslib.Language.IsRegular.starHeight h ≤ 1 ↔
      ∃ (β : Type u) (_ : Finite β) (P : _root_.Language β) (τ : β → _root_.Language α),
        P.IsRegular ∧ (∃ C k, ∀ n, density P n ≤ C * (n + 1) ^ k) ∧ (∀ b, (τ b).Finite) ∧
          subst τ P = L :=
  (Cslib.Language.IsRegular.starHeight_le_iff h 1).trans exists_starHeight_le_one_iff

/-- Theorem 3.9 with star height exactly one: a regular language over a finite alphabet has star
height one if and only if it is infinite and the image of a regular language of polynomial
density under a finite substitution. -/
theorem IsRegular.starHeight_eq_one_iff [Finite α] {L : _root_.Language α} (h : L.IsRegular) :
    Cslib.Language.IsRegular.starHeight h = 1 ↔ ¬ (L : Set (List α)).Finite ∧
      ∃ (β : Type u) (_ : Finite β) (P : _root_.Language β) (τ : β → _root_.Language α),
        P.IsRegular ∧ (∃ C k, ∀ n, density P n ≤ C * (n + 1) ^ k) ∧ (∀ b, (τ b).Finite) ∧
          subst τ P = L := by
  rw [← IsRegular.starHeight_le_one_iff h, ← Cslib.Language.IsRegular.starHeight_eq_zero_iff h]
  omega

end Cslib.ForMathlib.Language
