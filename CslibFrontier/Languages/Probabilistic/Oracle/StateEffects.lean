/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Function.Basic
import CslibFrontier.Foundations.Data.List.LookupUpdate

/-!
# Functional partial-map tables for oracle state

Library infrastructure (no cited result) providing `Cslib.Oracle.Table`, a computable functional
partial map `K → Option V` wrapped in a single-field structure so `Table.get` stays a rigid constant
head symbol for `simp` and `grind` E-matching. Unlike a bare `K → Option V` (or the dependent,
single-universe `Cslib.RandomOracle.Cache`), `Table` carries independent key and value universes
and equips `get`, `set`, `∅`, and `ofList` with a confluent `simp` and `scoped grind` API without
requiring `Fintype` on `K` or `V`.

All `grind` rules are scoped to `Cslib.Oracle` (and `Cslib.Oracle.Table`), so
`open scoped Cslib.Oracle` enables them without affecting unrelated importers. Because `Table`
stores a function, it does not carry `DecidableEq` or `Hashable` instances.

## Main definitions

* `Cslib.Oracle.Table`: single-field wrapper around `K → Option V` with projection `Table.get`.
* `Cslib.Oracle.Table.set`, `Cslib.Oracle.Table.ofList`: pointwise overwrite and first-match
  association-list view (with `∅` via `EmptyCollection` and `Inhabited`).

## Interface lemmas

* `Cslib.Oracle.Table.ext`, `Cslib.Oracle.Table.get_empty`, `Cslib.Oracle.Table.get_set`,
  `Cslib.Oracle.Table.get_set_self`, `Cslib.Oracle.Table.get_set_of_ne`,
  `Cslib.Oracle.Table.ofList_nil`, `Cslib.Oracle.Table.get_ofList`: extensionality, lookup
  equations, and `simp` / `scoped grind` normal forms.

## Main results

* `Cslib.Oracle.Table.get_set_eq_update`: `Table.set` agrees with `Function.update` on `get`.
* `Cslib.Oracle.Table.set_comm`: commutation of writes at distinct keys.
* `Cslib.Oracle.Table.ofList_cons`: prepending `(k, v)` to an association list matches `Table.set`
  under any lawful `BEq K` and `DecidableEq K`.
-/

public section

namespace Cslib.Oracle

universe u v

/-- A functional partial map from `K` to `V`. Wrapping `K → Option V` in a structure keeps
`Table.get` as a rigid constant head for `simp` and `grind` E-matching. -/
structure Table (K : Type u) (V : Type v) where
  /-- Look up the value stored at a key, if any. -/
  get : K → Option V

namespace Table

variable {K : Type u} {V : Type v}

/-- Two tables are equal when they agree on every key. -/
@[ext] theorem ext {t₁ t₂ : Table K V} (h : ∀ k, t₁.get k = t₂.get k) : t₁ = t₂ := by
  cases t₁
  cases t₂
  exact congrArg Table.mk (funext h)

/-- The empty table `∅` maps every key to `none`. -/
instance : EmptyCollection (Table K V) := ⟨⟨fun _ => none⟩⟩

/-- Default `Table` is `∅`. -/
instance : Inhabited (Table K V) := ⟨∅⟩

/-- Insert or overwrite the binding `k ↦ v`. -/
@[expose] def set [DecidableEq K] (t : Table K V) (k : K) (v : V) : Table K V :=
  ⟨fun k' => if k' = k then some v else t.get k'⟩

/-- View an association list as a `Table` via first-match `List.lookup`. -/
@[expose] def ofList [BEq K] (l : List (K × V)) : Table K V := ⟨fun k => l.lookup k⟩

/-- Looking up any key in `∅` yields `none`. -/
@[simp, scoped grind =] theorem get_empty (k : K) : (∅ : Table K V).get k = none := rfl

/-- Conditional lookup after `set`, kept out of `simp` to avoid expanding `ite` chains. -/
@[scoped grind =] theorem get_set [DecidableEq K] (t : Table K V) (k k' : K) (v : V) :
    (t.set k v).get k' = if k' = k then some v else t.get k' := rfl

/-- Looking up the key just written by `set` returns `some v`. -/
@[simp] theorem get_set_self [DecidableEq K] (t : Table K V) (k : K) (v : V) :
    (t.set k v).get k = some v := ite_eq_left rfl

/-- Looking up a distinct key after `set` leaves the stored value unchanged. -/
@[simp] theorem get_set_of_ne [DecidableEq K] (t : Table K V) {k k' : K} (v : V) (h : k' ≠ k) :
    (t.set k v).get k' = t.get k' := ite_eq_right h

/-- `Table.set` updates the underlying lookup function via `Function.update`. -/
theorem get_set_eq_update [DecidableEq K] (t : Table K V) (k : K) (v : V) :
    (t.set k v).get = Function.update t.get k (some v) := by
  funext k'
  by_cases h : k' = k <;> simp [h]

/-- Writing at two distinct keys commutes. -/
theorem set_comm [DecidableEq K] (t : Table K V) {k₁ k₂ : K} (h : k₁ ≠ k₂) (v₁ v₂ : V) :
    (t.set k₁ v₁).set k₂ v₂ = (t.set k₂ v₂).set k₁ v₁ := by
  ext k
  grind

/-- `ofList []` is the empty table `∅`. -/
@[simp, scoped grind =] theorem ofList_nil [BEq K] : ofList ([] : List (K × V)) = ∅ := rfl

/-- Prepending `(k, v)` to an association list corresponds to `Table.set`. -/
@[simp, scoped grind =] theorem ofList_cons [BEq K] [LawfulBEq K] [DecidableEq K]
    (k : K) (v : V) (l : List (K × V)) :
    ofList ((k, v) :: l) = (ofList l).set k v :=
  congrArg Table.mk <|
    (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate k v l).trans
      (get_set_eq_update (ofList l) k v).symm

/-- Looking up in `ofList l` is `l.lookup`. -/
@[scoped grind =] theorem get_ofList [BEq K] (l : List (K × V)) (k : K) :
    (ofList l).get k = l.lookup k := rfl

end Table

attribute [scoped grind =]
  Table.get_empty Table.get_set Table.ofList_nil Table.ofList_cons Table.get_ofList

end Cslib.Oracle
