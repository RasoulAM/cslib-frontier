/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Execution
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.GraphOutput
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanSize

/-!
# Views of HM source ports

Each window selects the syntax ports of one job in a shared table.
A valuation interprets the entire graph at once, including the input
descriptors at the start of the job's interval.

## Main results

* `Graph.Window.Valid` gives one valuation for the whole window.
  `Graph.Window.Valid.lookup` projects the admitted type at one port.
* `Graph.Views.Correct` specifies the interface used by source reconstruction.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace Graph

universe u v

/-- Interpretation of the declaration signatures, for reasoning about a run. -/
abbrev types (Base : Type u) [DecidableEq Base] (p : Plan) : Results Base :=
  Plan.results Region.solve p.defs

/-- A shared table and a map from relative syntax ports to physical ports. -/
structure Window where
  /-- Rows of the complete table. -/
  rows : ℕ
  /-- Descriptor view of each physical port. -/
  read : Fin (2 * rows) → Option Signature
  /-- The physical port of a relative position. -/
  address : ℕ → Option (Fin (2 * rows))

variable {Base : Type u} {X : Type v} {n i : ℕ} {τ : ℕ → Mono Base X}

/-- Read the result or binder of a source row. -/
@[expose] def Window.view (w : Window) (j : ℕ) := (w.address j).bind w.read

/-- Every active position is read at the given type under one interpretation. -/
@[expose] def Window.Valid (w : Window) (len : ℕ) (τ : ℕ → Mono Base X) : Prop :=
  ∃ σ, HindleyMilner.Readback w.read σ ∧
    ∀ j, j < 2 * len → ∃ a, w.address j = some a ∧ σ a = τ j

theorem Window.Valid.lookup {w : Window} (ok : w.Valid n τ) (lt : i < 2 * n) :
    ∃ s, w.view i = some s ∧ s.Admits (τ i) := by
  obtain ⟨_, ⟨_, _, _, good, desc, vals⟩, eq⟩ := ok
  obtain ⟨j, addr, val⟩ := eq _ lt
  rw [view, addr, Option.bind_some]
  exact ⟨_, desc _, _, Signature.holds_of_edges good, (vals _).trans val⟩

/-- The information needed to read back a compiled plan. -/
structure Views where
  /-- A window for every job that ran. The last index denotes the root job. -/
  job : ℕ → Option Window
  /-- Principal signature for every successful definition. -/
  saved : ℕ → Option Signature

/-- One job, with all the relative positions of its source. -/
@[expose] def Views.Valued (tr : Views) (job len : ℕ) (τ : ℕ → Mono Base X) : Prop :=
  ∃ w, tr.job job = some w ∧ w.Valid len τ

/-- Reconstruction may pass to a larger type-variable set at each let. -/
structure Views.Correct (tr : Views) (p : Plan) (n : ℕ) (Base : Type u)
    [DecidableEq Base] : Prop where
  /-- All definitions have their precise type families. -/
  signatures : ∀ (Y : Type v) {i r}, p.defs[i]? = some r → ∀ a : Mono Base Y,
    (∃ g, tr.saved i = some g ∧ g.Admits a) ↔ Region.Instance (types Base p i) a
  /-- All joint interpretations respect the equations and the source. -/
  annotated : ∀ {Y : Type v} {i r}, (p.jobs n)[i]? = some r → ∀ {ρ : ℕ → Mono Base Y},
    tr.Valued i r.nodeCount ρ → Region.Annotated (types Base p) ρ [] 0 r
  /-- Every possible result type extends to a joint interpretation of its job. -/
  realize : ∀ {Y : Type v} {i r}, (p.jobs n)[i]? = some r → ∀ {a : Mono Base Y},
    Region.Types (types Base p) [] r a → ∃ ρ, tr.Valued i r.nodeCount ρ ∧ ρ 0 = a

end Graph

end Cslib.LambdaCalculus.HindleyMilner
