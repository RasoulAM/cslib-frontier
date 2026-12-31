/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.QueryCount

/-!
# Query budgets for `StateT.lift` and `StateT.map`

Running a lifted `OracleComp` (or `ProbOracleComp`) computation inside `StateT` preserves its cost
and query budgets, and so does mapping the output of a stateful computation.

## Main results

* `StateT.run_lift_map`: running a mapped `StateT.lift` pushes state pairing inside the map.
* `Cslib.OracleComp.isCostBounded_run_lift`: lifting a program into `StateT` preserves
  `IsCostBounded`.
* `Cslib.OracleComp.isCostBounded_run_lift_map`: lifting a mapped program into `StateT` preserves
  `IsCostBounded`.
* `Cslib.OracleComp.isCostBounded_run_map`: mapping the output of a `StateT` computation preserves
  `IsCostBounded`.
* `Cslib.ProbOracleComp.isQueryBounded_run_lift_query`: lifting a single external query into
  `StateT` has query bound `1`.
* `Cslib.ProbOracleComp.isQueryBounded_run_lift_map_query`: lifting a single mapped external query
  into `StateT` has query bound `1`.
-/

public section

section

universe u v

/-- Running a mapped computation lifted into `StateT` pushes state pairing inside the map. -/
theorem StateT.run_lift_map {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {σ α β : Type u} (f : α → β) (x : m α) (s : σ) :
    (StateT.lift (σ := σ) (f <$> x)).run s = (fun a => (f a, s)) <$> x := by
  rw [StateT.run_lift, bind_pure_comp, Functor.map_map]

end

namespace Cslib

namespace OracleComp

universe u v

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α β : Type v}

/-- Lifting a program into `StateT` leaves its cost budget unchanged. -/
theorem isCostBounded_run_lift {cost : ι → ℕ} {program : OracleComp spec α} {n : ℕ}
    {σ : Type v} (s : σ) :
    IsCostBounded cost ((StateT.lift (σ := σ) program).run s) n ↔
      IsCostBounded cost program n := by
  rw [StateT.run_lift, bind_pure_comp, isCostBounded_map_iff]

/-- Lifting a mapped program into `StateT` leaves its cost budget unchanged. -/
theorem isCostBounded_run_lift_map {cost : ι → ℕ} {f : α → β} {program : OracleComp spec α}
    {n : ℕ} {σ : Type v} (s : σ) :
    IsCostBounded cost ((StateT.lift (σ := σ) (f <$> program)).run s) n ↔
      IsCostBounded cost program n := by
  rw [StateT.run_lift_map, isCostBounded_map_iff]

/-- Mapping the output of a stateful computation leaves its cost budget unchanged. -/
theorem isCostBounded_run_map {cost : ι → ℕ} {σ : Type v} (f : α → β)
    {x : StateT σ (OracleComp spec) α} {s : σ} {n : ℕ} :
    IsCostBounded cost ((f <$> x).run s) n ↔ IsCostBounded cost (x.run s) n := by
  rw [StateT.run_map, isCostBounded_map_iff]

end OracleComp

namespace ProbOracleComp

universe u

/-- Lifting a single external query into `StateT` makes one query. -/
theorem isQueryBounded_run_lift_query {ιE : Type u} {E : ιE → Type} {σ : Type}
    (q : ιE) (s : σ) :
    OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.query (spec := E) q)).run s) 1 :=
  (OracleComp.isCostBounded_run_lift s).mpr (OracleComp.IsCostBounded.query _)

/-- Lifting a single mapped external query into `StateT` makes one query. -/
theorem isQueryBounded_run_lift_map_query {ιE : Type u} {E : ιE → Type} {σ γ : Type}
    (q : ιE) (f : E q → γ) (s : σ) :
    OracleComp.IsQueryBounded
      ((StateT.lift (f <$> ProbOracleComp.query (spec := E) q)).run s) 1 :=
  (OracleComp.isCostBounded_run_lift_map s).mpr (OracleComp.IsCostBounded.query _)

end ProbOracleComp

end Cslib
