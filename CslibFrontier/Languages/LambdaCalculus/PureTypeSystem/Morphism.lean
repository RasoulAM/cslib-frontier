/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing

/-!
# Translations between pure type systems

A map of sorts that preserves sort axioms and product-formation rules translates every typing
derivation, including dependent application and beta conversion. It does not need to be injective.
Inclusion of specifications with the same sorts is the special case with the identity sort map.
This supplies the common proof behind the inclusions in the lambda cube and universe embeddings.

## Main definitions

* `Term.mapSorts`: relabel the sort alphabet of an annotated term.
* `Specification.Morphism`: a sort map preserving sort axioms and product-formation rules.

## Main results

* `Typing.map`: every specification morphism preserves derivability.
* `Typing.mono`: adding axioms or product rules preserves derivability.

No reflection or conservativity is claimed for an arbitrary morphism.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u v w
variable {S : Type u} {T : Type v} {U : Type w}

namespace Term

/-- Change the sort alphabet of an annotated term, preserving all binders and variables. -/
@[expose] def mapSorts (f : S → T) : Term S → Term T
  | sort s => sort (f s)
  | bvar n => bvar n
  | app t a => app (mapSorts f t) (mapSorts f a)
  | lam A t => lam (mapSorts f A) (mapSorts f t)
  | pi A B => pi (mapSorts f A) (mapSorts f B)

/-- Relabeling sorts by the identity map leaves every term unchanged. -/
@[simp, scoped grind =] theorem mapSorts_id (t : Term S) : mapSorts id t = t := by
  induction t <;> simp [mapSorts, *]

/-- Sequential sort relabelings compose into a single sort map. -/
@[scoped grind =] theorem mapSorts_comp (f : S → T) (g : T → U) (t : Term S) :
    mapSorts g (mapSorts f t) = mapSorts (g ∘ f) t := by
  induction t <;> simp [mapSorts, *]

/-- Relabeling sorts commutes with variable renaming. -/
@[simp, scoped grind =] theorem mapSorts_rename (f : S → T) (ρ : Nat → Nat) (t : Term S) :
    mapSorts f (rename ρ t) = rename ρ (mapSorts f t) := by
  induction t generalizing ρ <;> simp [mapSorts, rename, *]

/-- Relabeling sorts commutes with capture-avoiding substitution. -/
@[scoped grind =] theorem mapSorts_subst (f : S → T) (σ : Nat → Term S) (t : Term S) :
    mapSorts f (subst σ t) = subst (fun n => mapSorts f (σ n)) (mapSorts f t) := by
  have hl : ∀ (σ : Nat → Term S),
      (fun n => mapSorts f (liftSub σ n)) = liftSub (fun n => mapSorts f (σ n)) := by
    intro σ
    funext n
    cases n with
    | zero => rfl
    | succ n => exact mapSorts_rename f Nat.succ (σ n)
  induction t generalizing σ <;> simp [mapSorts, subst, *]

/-- Relabeling sorts commutes with beta instantiation. -/
@[simp, scoped grind =] theorem mapSorts_instantiate (f : S → T) (t a : Term S) :
    mapSorts f (instantiate t a) = instantiate (mapSorts f t) (mapSorts f a) := by
  simp only [instantiate, mapSorts_subst]
  congr 1
  funext n
  cases n <;> rfl

end Term

/-- Relabeling sorts preserves full beta reduction. -/
theorem Beta.mapSorts {t t' : Term S} (h : Beta t t') (f : S → T) :
    Beta (t.mapSorts f) (t'.mapSorts f) := by
  induction h with
  | beta A t a =>
      simpa only [Term.mapSorts, Term.mapSorts_instantiate] using
        Beta.beta (A.mapSorts f) (t.mapSorts f) (a.mapSorts f)
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih
  | lamDomain _ ih => exact .lamDomain ih
  | lamBody _ ih => exact .lamBody ih
  | piDomain _ ih => exact .piDomain ih
  | piBody _ ih => exact .piBody ih

/-- Relabeling sorts preserves beta conversion. -/
theorem Conv.mapSorts {t t' : Term S} (h : Conv t t') (f : S → T) :
    Conv (t.mapSorts f) (t'.mapSorts f) :=
  h.lift (Term.mapSorts f) (fun h => h.mapSorts f)

namespace Specification

/-- A sort map preserving the axioms and product rules of two pure type systems. -/
structure Morphism (P : Specification S) (Q : Specification T) where
  /-- Translation of sorts. -/
  sortMap : S → T
  /-- Every source axiom is a target axiom. -/
  map_axioms : ∀ {s t}, P.axioms s t → Q.axioms (sortMap s) (sortMap t)
  /-- Every source product-formation rule is a target rule. -/
  map_rule : ∀ {s t r}, P.rule s t r → Q.rule (sortMap s) (sortMap t) (sortMap r)

end Specification

variable {P : Specification S} {Q : Specification T}

/-- Specification morphisms transport complete typing derivations. -/
theorem Typing.map (F : Specification.Morphism P Q) {Γ : List (Term S)} {t A : Term S}
    (h : Typing P Γ t A) :
    Typing Q (Γ.map (Term.mapSorts F.sortMap)) (t.mapSorts F.sortMap) (A.mapSorts F.sortMap) := by
  induction h with
  | sort h => exact .sort (F.map_axioms h)
  | var _ ih =>
      simpa only [List.map_cons, Term.mapSorts, Term.mapSorts_rename] using Typing.var ih
  | weaken _ _ ih ihB =>
      simpa only [List.map_cons, Term.mapSorts_rename] using Typing.weaken ih ihB
  | pi _ _ hr ihA ihB => exact .pi ihA ihB (F.map_rule hr)
  | lam _ _ hr _ ihA ihB iht => exact .lam ihA ihB (F.map_rule hr) iht
  | app _ _ ihf iha =>
      simpa only [Term.mapSorts, Term.mapSorts_instantiate] using Typing.app ihf iha
  | conv _ _ hconv iht ihB => exact .conv iht ihB (hconv.mapSorts F.sortMap)

/-- Enlarging the axiom and product-rule relations preserves every derivable judgment. -/
theorem Typing.mono {Q : Specification S}
    (haxioms : ∀ {s t}, P.axioms s t → Q.axioms s t)
    (hrule : ∀ {s t r}, P.rule s t r → Q.rule s t r)
    {Γ : List (Term S)} {t A : Term S} (h : Typing P Γ t A) : Typing Q Γ t A := by
  have hid : Term.mapSorts (@id S) = id := funext Term.mapSorts_id
  simpa only [hid, List.map_id, id_eq] using
    h.map { sortMap := id, map_axioms := haxioms, map_rule := hrule }

end Cslib.LambdaCalculus.PureTypeSystem
