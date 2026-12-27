/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.CubeClassification
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Generation
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.LambdaCube
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.SubjectReduction
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.TypingScoping
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.TypingUniqueness
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Universes

/-! Boundary and witness checks for Pure Type Systems: capture-avoiding substitution, empty
contexts and empty specifications, lambda cube separation and kind-spine boundaries, subject
reduction and closed canonical-form boundaries, non-injective sort morphisms, scoping exclusions,
typing uniqueness vs non-functional ambiguity, and predicative universe hierarchy. -/

set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

/-! ### Core substitution, reduction, and empty-specification boundaries -/

example : Term.subst (fun _ => .bvar 2)
    (.lam (.bvar 0) (.bvar 1) : Term Unit) = .lam (.bvar 2) (.bvar 3) := rfl

example : Term.instantiate (.lam (.sort ()) (.bvar 1) : Term Unit) (.bvar 0) =
    .lam (.sort ()) (.bvar 1) := rfl

open scoped Cslib.LambdaCalculus.PureTypeSystem.Term in
example (f : Bool → Unit) (ρ τ : Nat → Nat) (t a : Term Bool) :
    Term.mapSorts f (Term.rename ρ (Term.rename τ (t.instantiate a))) =
      ((Term.mapSorts f t).rename (Term.liftRen (ρ ∘ τ))).instantiate
        ((Term.mapSorts f a).rename (ρ ∘ τ)) := by
  grind

example {S : Type} {n : Nat} {A : Term S} (h : Lookup [] n A) : False := by cases h

private def emptySpecification : Specification Unit where
  axioms _ _ := False
  rule _ _ _ := False

example {Γ : List (Term Unit)} {t A : Term Unit} (h : Typing emptySpecification Γ t A) :
    False := by
  induction h <;> assumption

/-! ### Lambda cube, sort morphisms, scoping, uniqueness, and universes -/

example : ¬ Cube.lambdaArrow.specification.rule .box .star .star := by
  simp [Cube.specification, Cube.lambdaArrow]

-- Polymorphic identity separates `λ2` from `λ→`: untypable at every type in `λ→`.
example : ¬ ∃ A, Typing Cube.lambdaArrow.specification [] Cube.polymorphicIdentity A := by
  rintro ⟨A, h⟩
  cases h.generation with
  | @lam _ _ _ _ _ s₂ _ hDom hCod hr ht _ =>
      cases (Cube.sort_type_eq_box hDom).2
      have hs : Typing Cube.lambdaArrow.specification [] (.sort .star) (.sort .box) :=
        .sort ⟨rfl, rfl⟩
      have hA : Typing Cube.lambdaArrow.specification [.sort .star] (.bvar 0) (.sort .star) :=
        .var hs
      have hIdSort : Typing Cube.lambdaArrow.specification [.sort .star]
          Cube.identityType (.sort .star) := .pi hA (hA.weaken hA) ⟨rfl, trivial⟩
      have hconv := Typing.unique Cube.lambdaArrow.functional
        ht (Cube.identity_typing Cube.lambdaArrow)
      cases s₂ with
      | star => cases hr.2
      | box =>
          have hk := Cube.isKindHead_conv hCod hIdSort hconv
          rw [Cube.isKindHead_eq_true_of_kind hCod,
            Cube.isKindHead_eq_false_of_type hIdSort] at hk
          cases hk

-- Passing beta contraction in `[x : A, A : *]` whose typing is preserved by subject reduction.
example :
    let Γ : List (Term CubeSort) := [.bvar 0, .sort .star]
    let redex : Term CubeSort := .app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)
    Typing Cube.lambdaArrow.specification Γ redex (.bvar 1) ∧
      Beta redex (.bvar 0) ∧
      Typing Cube.lambdaArrow.specification Γ (.bvar 0) (.bvar 1) := by
  have hs : Typing Cube.lambdaArrow.specification [] (.sort .star) (.sort .box) := .sort ⟨rfl, rfl⟩
  have hA : Typing Cube.lambdaArrow.specification [.sort .star] (.bvar 0) (.sort .star) := .var hs
  have hApp : Typing Cube.lambdaArrow.specification [.bvar 0, .sort .star]
      (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)) (.bvar 1) :=
    .app ((Cube.identity_typing Cube.lambdaArrow).weaken hA) (.var hA)
  have hStep : Beta (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0) : Term CubeSort) (.bvar 0) :=
    .beta (.bvar 1) (.bvar 0) (.bvar 0)
  exact ⟨hApp, hStep, hApp.subject_reduction hStep⟩

-- Closedness (`Γ = []`) is required in `Typing.canonical_lambda`: an open variable of product type
-- is beta-normal without being a lambda abstraction.
example :
    let Γ : List (Term CubeSort) := [Cube.identityType, .sort .star]
    Typing Cube.lambdaArrow.specification Γ (.bvar 0) (.pi (.bvar 1) (.bvar 2)) ∧
      Relation.Normal Beta (.bvar 0 : Term CubeSort) ∧
      ¬ ∃ D b, (Term.bvar 0 : Term CubeSort) = .lam D b := by
  have hs : Typing Cube.lambdaArrow.specification [] (.sort .star) (.sort .box) := .sort ⟨rfl, rfl⟩
  have hA : Typing Cube.lambdaArrow.specification [.sort .star] (.bvar 0) (.sort .star) := .var hs
  have hIdT : Typing Cube.lambdaArrow.specification [.sort .star] Cube.identityType (.sort .star) :=
    .pi hA (hA.weaken hA) ⟨rfl, trivial⟩
  exact ⟨.var hIdT, normal_bvar 0, by rintro ⟨_, _, h⟩; cases h⟩

-- Raw kind-spine and `skel` boundaries: `Π _:□. *` passes `isKindHead` yet is untypable at every
-- cube corner, and substituting the non-kind polymorphic type into `.bvar 0` alters `skel`.
example (C : Cube) :
    let badKind : Term CubeSort := .pi (.sort .box) (.sort .star)
    let σ : Nat → Term CubeSort := fun _ => Cube.polymorphicIdentityType
    isKindHead badKind = true ∧
      (¬ ∃ A, Typing C.specification [] badKind A) ∧
      (∀ n, isKindHead (σ n) = false) ∧
      skel ((Term.bvar 0).subst σ) = .arrow .star .star ∧
      skel ((Term.bvar 0).subst σ) ≠ skel (.bvar 0) := by
  refine ⟨rfl, ?_, fun _ => rfl, rfl, fun h => KindSkel.noConfusion h⟩
  rintro ⟨_, h⟩
  cases h.generation with
  | pi hDom _ _ _ => exact Cube.not_typing_box hDom

private def allSorts (S : Type) : Specification S where
  axioms _ _ := True
  rule _ _ _ := True

-- Non-injective sort translation collapsing `Bool` to `Unit`.
example : Typing (allSorts Unit) [] (.sort ()) (.sort ()) :=
  (Typing.sort (P := allSorts Bool) (s := false) (t := true) trivial).map
    { sortMap := fun _ => ()
      map_axioms := fun _ => trivial
      map_rule := fun _ => trivial }

example : ¬ Term.Scoped 0 (.lam (.bvar 0) (.bvar 0) : Term Unit) := fun h =>
  Nat.not_lt_zero 0 h.1

example {S : Type} (P : Specification S) (n : Nat) (A : Term S) :
    ¬ Typing P [] (.bvar n) A := fun h =>
  Nat.not_lt_zero n h.scoped.1

private def ambiguous : Specification Bool where
  axioms _ _ := True
  rule _ _ _ := False

-- Functionality is necessary for typing uniqueness: `ambiguous` assigns two non-convertible types.
example : Typing ambiguous [] (.sort false) (.sort false) ∧
    Typing ambiguous [] (.sort false) (.sort true) ∧
    ¬ Conv (Term.sort false) (.sort true) :=
  ⟨.sort trivial, .sort trivial, by rw [conv_sort_iff]; decide⟩

-- Strict predicativity: no type-in-type axiom, and `Universes.identityType i` inhabits
-- `sort (i + 1)` rather than `sort i` (unlike impredicative `allSorts Unit` above).
example (i : Nat) : ¬ Universes.specification.axioms i i := by
  simp [Universes.specification]

example (i : Nat) :
    Typing Universes.specification [] (Universes.identityType i) (.sort (i + 1)) ∧
      ¬ Typing Universes.specification [] (Universes.identityType i) (.sort i) := by
  have hs : Typing Universes.specification [] (.sort i) (.sort (i + 1)) := .sort rfl
  have hA : Typing Universes.specification [.sort i] (.bvar 0) (.sort i) := .var hs
  have hBody : Typing Universes.specification [.sort i] (.pi (.bvar 0) (.bvar 1)) (.sort i) :=
    .pi hA (hA.weaken hA) (by simp [Universes.specification])
  refine ⟨.pi hs hBody (by simp [Universes.specification, Nat.le_succ]), fun h => ?_⟩
  cases h.generation with
  | pi hDom _ hr hc =>
      cases hDom.generation with
      | sort ha hcDom =>
          have hs₁ : _ = _ := conv_sort_iff.mp hcDom
          have hs₃ : _ = _ := conv_sort_iff.mp hc
          change _ = _ + 1 at ha
          change _ = max _ _ at hr
          omega
