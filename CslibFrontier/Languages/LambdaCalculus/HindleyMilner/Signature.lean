/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Scheme

/-!
# Shared type signatures

A stored signature has a distinguished result and one ordered pair per arrow.
Leaves are unknowns. A caller may interpret them arbitrarily but must supply
one type per vertex, preserving sharing throughout that call. Only the typing
relation is used to describe the interface between successive solvers.

## Main results

* `Signature.admits_iff` characterizes all choices at the root using one generic
  valuation. Neither the representation nor instantiation requires listing a
  type as a tree.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

/-- A table of ordered arrow descriptors. An absent descriptor denotes a variable. -/
abbrev Arrows (n : ℕ) := Fin n → Option (Fin n × Fin n)

/-- A solver result with a designated output. The same descriptor can be used
in both argument positions of any number of later arrows. -/
structure Signature where
  /-- Physical row count. -/
  size : ℕ
  /-- Index of the principal type. -/
  root : Fin size
  /-- Indices of the domain and codomain, or a leaf. -/
  edges : Arrows size

variable {Base : Type u} {X : Type v} {n : ℕ}

/-- The local equations of a table. -/
@[expose] def Arrows.Holds (edges : Arrows n) (τ : Fin n → Mono Base X) : Prop :=
  ∀ i j k, edges i = some (j, k) → τ i = .arrow (τ j) (τ k)

/-- A generic valuation interprets every leaf by its own variable. -/
@[expose] def Arrows.Generic (edges : Arrows n) (τ : Fin n → Mono Base (Fin n)) : Prop :=
  edges.Holds τ ∧ ∀ i, edges i = none → τ i = unknown i

theorem Arrows.Holds.subst {edges : Arrows n} {τ : Fin n → Mono Base X}
    (h : edges.Holds τ) {Y : Type*} (σ : X → Mono Base Y) :
    edges.Holds (fun i => (τ i).subst σ) :=
  fun i j k eq => congrArg (Ty.subst σ) (h i j k eq)

theorem Arrows.Generic.factor {edges : Arrows n} {τ : Fin n → Mono Base (Fin n)}
    {σ : Fin n → Mono Base X} (h : edges.Generic τ) (valid : edges.Holds σ) (i : Fin n) :
    (τ i).subst σ = σ i := by
  induction size : (τ i).arrowDepth using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    cases eq : edges i with
    | none =>
      rw [h.2 i eq]
      rfl
    | some pair =>
      obtain ⟨j, k⟩ := pair
      rw [h.1 i j k eq, Ty.arrowDepth] at size
      rw [h.1 i j k eq, valid i j k eq]
      exact congrArg₂ Ty.arrow (ih _ (by omega) j rfl) (ih _ (by omega) k rfl)

namespace Signature

/-- Start at the requested root. Both children become reachable together. -/
inductive Reachable (s : Signature) : Fin s.size → Prop
  /-- The queried root. -/
  | root : Reachable s s.root
  /-- Both children of a reachable arrow must be retained. -/
  | child {i j k c} : Reachable s i → s.edges i = some (j, k) →
      c = j ∨ c = k → Reachable s c

/-- Unreachable positions are inert leaves. -/
@[expose] def Live (s : Signature) : Prop :=
  ∀ i, s.edges i ≠ none → s.Reachable i

/-- A root- and edge-preserving map between signatures preserves reachability. -/
theorem Reachable.map {s t : Signature} {i : Fin s.size} (hi : s.Reachable i)
    (f : Fin s.size → Fin t.size) (root : f s.root = t.root)
    (step : ∀ x y z, s.edges x = some (y, z) → t.edges (f x) = some (f y, f z)) :
    t.Reachable (f i) := by
  induction hi with
  | root => rw [root]; exact .root
  | child _ edge choice ih =>
    exact .child ih (step _ _ _ edge) (choice.imp (congrArg f) (congrArg f))

/-- The local equations on descriptors reachable from the root. -/
@[expose] def Holds (s : Signature) (τ : Fin s.size → Mono Base X) : Prop :=
  ∀ i, s.Reachable i → ∀ j k, s.edges i = some (j, k) → τ i = .arrow (τ j) (τ k)

/-- A valuation is generic on the reachable descriptors of a signature if it
satisfies every reachable arrow and maps each reachable leaf to its own variable. -/
@[expose] def Generic (s : Signature) (τ : Fin s.size → Mono Base (Fin s.size)) : Prop :=
  s.Holds τ ∧ ∀ i, s.Reachable i → s.edges i = none → τ i = unknown i

/-- Substitution preserves reachable local equations. -/
theorem Holds.subst {s : Signature} {τ : Fin s.size → Mono Base X}
    (h : s.Holds τ) {Y : Type*} (σ : X → Mono Base Y) :
    s.Holds (fun i => (τ i).subst σ) :=
  fun i hi j k eq => congrArg (Ty.subst σ) (h i hi j k eq)

/-- Every global equation witness restricts to the reachable descriptors. -/
theorem holds_of_edges {s : Signature} {τ : Fin s.size → Mono Base X}
    (h : s.edges.Holds τ) : s.Holds τ :=
  fun i _ => h i

/-- On a live signature, reachable equations coincide with all-row equations. -/
theorem Live.holds_iff {s : Signature} (live : s.Live) (τ : Fin s.size → Mono Base X) :
    s.Holds τ ↔ s.edges.Holds τ :=
  ⟨fun h i j k edge => h i (live i (by simp [edge])) j k edge, holds_of_edges⟩

/-- Every global generic valuation restricts to the reachable descriptors. -/
theorem generic_of_edges {s : Signature} {τ : Fin s.size → Mono Base (Fin s.size)}
    (h : s.edges.Generic τ) : s.Generic τ :=
  ⟨holds_of_edges h.1, fun i _ => h.2 i⟩

/-- Factor any reachable-equation witness through a reachable-generic valuation. -/
theorem Generic.factor {s : Signature} {τ : Fin s.size → Mono Base (Fin s.size)}
    {σ : Fin s.size → Mono Base X} (h : s.Generic τ) (valid : s.Holds σ)
    {i : Fin s.size} (hi : s.Reachable i) :
    (τ i).subst σ = σ i := by
  induction size : (τ i).arrowDepth using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    cases eq : s.edges i with
    | none =>
      rw [h.2 i hi eq]
      rfl
    | some pair =>
      obtain ⟨j, k⟩ := pair
      rw [h.1 i hi j k eq, Ty.arrowDepth] at size
      rw [h.1 i hi j k eq, valid i hi j k eq]
      exact congrArg₂ Ty.arrow
        (ih _ (by omega) (.child hi eq (.inl rfl)) rfl)
        (ih _ (by omega) (.child hi eq (.inr rfl)) rfl)

/-- Existence of an assignment satisfying every reachable descriptor with the
specified type at the root. -/
@[expose] def Admits (s : Signature) (a : Mono Base X) : Prop :=
  ∃ τ, s.Holds τ ∧ τ s.root = a

/-- On a live signature, admitting a root type is equivalent to admitting an
all-row valuation. -/
theorem Live.admits_iff {s : Signature} (live : s.Live) {a : Mono Base X} :
    s.Admits a ↔ ∃ τ, s.edges.Holds τ ∧ τ s.root = a :=
  exists_congr fun τ => and_congr_left fun _ => live.holds_iff τ

/-- Characterize admitted root types from a valuation that is generic on the
reachable subgraph. -/
theorem admits_iff_of_generic {s : Signature} {τ : Fin s.size → Mono Base (Fin s.size)}
    (h : s.Generic τ) {a : Mono Base X} :
    s.Admits a ↔ ∃ σ : Fin s.size → Mono Base X, (τ s.root).subst σ = a := by
  constructor
  · rintro ⟨σ, valid, rfl⟩
    exact ⟨σ, h.factor valid .root⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨_, h.1.subst σ, rfl⟩

theorem admits_iff {s : Signature} {τ : Fin s.size → Mono Base (Fin s.size)}
    (h : s.edges.Generic τ) {a : Mono Base X} :
    s.Admits a ↔ ∃ σ : Fin s.size → Mono Base X, (τ s.root).subst σ = a :=
  admits_iff_of_generic (generic_of_edges h)

end Signature

end Cslib.LambdaCalculus.HindleyMilner
