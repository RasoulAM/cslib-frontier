/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Languages.Probabilistic.RandomOracle.LazyRO

/-!
# Client and boundary tests for `OraclePkg`, `Oracle.Table`, and `RandomOracle.LazyRO`

Ordinary `module` client checks (without `import all`) covering:
* `scoped grind` lookup/update and `ofList` chains on `Cslib.Oracle.Table` over types with
  non-default `BEq` instances (`ℕ`, `String`), cross-universe values, and a counterexample showing
  `k₁ ≠ k₂` is required in `Table.set_comm`;
* `scoped grind` equations for `roLazy`, `roEager`, `roLazyPkg`, and `roEagerPkg`;
* `Fintype`-free eager-versus-lazy equivalence over unbounded `ℕ → ℕ` oracles with adaptive
  repeated `sample`/`get` calls, memoization consistency, preservation of pre-populated entries,
  and a negative witness showing `roEager` and `roLazy` differ on the final `Table` state;
* `OraclePkg` linking (`∘ₚ`), `ofState`, `attach`, and `toOracle` lowering (including `scoped grind`
  and concrete state-threading on a stateful prefetch wrapper).
-/

public section

namespace CslibFrontierTests.OracleEffects

open Cslib Cslib.Oracle Cslib.RandomOracle Cslib.Probability
open scoped Cslib.Oracle Cslib.RandomOracle Cslib.OraclePkg

/-! ### `Table` scoped `grind` chains and boundary witnesses -/

/-- Multi-step `set` and `empty` chain discharged by `scoped grind` alone. -/
example (a b c : ℕ) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    let t := (((∅ : Table ℕ String).set a "x").set b "y").set c "z"
    (t.set a "w").get a = some "w" ∧ (t.set a "w").get b = some "y" ∧
      (t.set a "w").get c = some "z" := by
  grind

/-- `ofList` agrees with `set` on `String` keys (whose `BEq` is not `instBEqOfDecidableEq`) and
discharges shadowed-key lookup and empty-list lookup via `scoped grind`. -/
example (l : List (String × ℕ)) (k : String) (hk : k ≠ "a") :
    (Table.ofList (("a", 2) :: ("a", 1) :: l)).get "a" = some 2 ∧
      (Table.ofList (("a", 2) :: l)).get k = l.lookup k ∧
      (Table.ofList ([] : List (String × ℕ))).get k = none := by
  grind

/-- `Table` supports distinct key and value universes. -/
example : ((∅ : Table ℕ (ULift.{1} ℕ)).set 3 ⟨7⟩).get 3 = some ⟨7⟩ := by
  simp

/-- `Table.set_comm` fails when `k₁ = k₂` and the written values differ. -/
theorem table_set_comm_ne :
    ((∅ : Table ℕ ℕ).set 0 1).set 0 2 ≠ ((∅ : Table ℕ ℕ).set 0 2).set 0 1 := by
  intro h
  have h0 := congrArg (fun t => t.get 0) h
  simp at h0

/-! ### `LazyRO` on unbounded `ℕ` domains and boundary witnesses -/

/-- Unbounded-range sampler: draws a fair bit and shifts it by `2 * x` in `ℕ` (no `Fintype`). -/
private def shiftBit (x : ℕ) : ProbComp ℕ :=
  (fun b : Fin 2 => 2 * x + b.val) <$> ProbComp.unifFin 1

/-- `scoped grind` exercises the `StateT.run` and package-lowering equations of `LazyRO`. -/
example (t : Table ℕ ℕ) (x : ℕ) :
    ((roLazyPkg shiftBit).toOracle (.sample x)).run t = pure ((), t) ∧
      ((roEagerPkg shiftBit).toOracle (.get x)).run t = (roLazy shiftBit (.get x)).run t := by
  grind

/-- `scoped grind` unfolds `run_roLazy_get` and `run_roEager_sample` on a cached key. -/
example (t : Table ℕ ℕ) (x y : ℕ) (h : t.get x = some y) :
    (roLazy shiftBit (.get x)).run t = pure (y, t) ∧
      (roEager shiftBit (.sample x)).run t = pure ((), t) := by
  grind

/-- `roEager` does not overwrite a pre-populated entry on `sample`. -/
example :
    ProbComp.eval ((roEager shiftBit (.sample 0)).run ((∅ : Table ℕ ℕ).set 0 99)) =
      PMF.pure ((), (∅ : Table ℕ ℕ).set 0 99) := by
  rw [run_roEager_sample]
  simp

/-- Negative witness: `roEager` and `roLazy` do NOT have the same joint `(output, state)` law when
`sample` is never followed by `get`, so projecting `Prod.fst` in `eval_ro_eager_eq_lazy` is
necessary. -/
theorem roEager_ne_roLazy_joint :
    ProbComp.eval (((ProbOracleComp.query (ROQuery.sample 0)).runState
        (roEager (fun _ : ℕ => (pure 42 : ProbComp ℕ)))).run ∅) ≠
      ProbComp.eval (((ProbOracleComp.query (ROQuery.sample 0)).runState
        (roLazy (fun _ : ℕ => (pure 42 : ProbComp ℕ)))).run ∅) := by
  intro h
  have hget := congrArg (PMF.map fun p : Unit × Table ℕ ℕ => p.2.get 0) h
  simp only [ProbOracleComp.runState_query, run_roEager_sample, run_roLazy_sample, Table.get_empty,
    pure_bind, ProbComp.eval_pure, PMF.pure_map, Table.get_set_self] at hget
  have happ := congrArg (fun μ : PMF (Option ℕ) => μ none) hget
  simp at happ

/-- Memoization consistency: `sample 0` followed by two `get 0` calls returns equal outputs with
probability `1` under both `roEager` and `roLazy` on the randomized sampler `shiftBit`. -/
example :
    let prog : ProbOracleComp (ROSpec ℕ ℕ) Bool := do
      let _ ← ProbOracleComp.query (.sample 0)
      let a ← ProbOracleComp.query (.get 0)
      let b ← ProbOracleComp.query (.get 0)
      pure (decide (a = b))
    ProbComp.eval (Prod.fst <$> (prog.runState (roEager shiftBit)).run ∅) = PMF.pure true := by
  intro prog
  rw [eval_ro_eager_eq_lazy]
  simp only [prog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, run_roLazy_sample, pure_bind,
    run_roLazy_get, Table.get_empty, bind_assoc, Table.get_set_self, decide_true, map_bind,
    map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- Adaptive `ℕ → ℕ` distinguisher with duplicate `sample` calls and a dependent `get` query has
identical output law under `roEager` and `roLazy` from any initial table. -/
example (t₀ : Table ℕ ℕ) :
    let D : ProbOracleComp (ROSpec ℕ ℕ) ℕ := do
      let _ ← ProbOracleComp.query (.sample 5)
      let _ ← ProbOracleComp.query (.sample 5)
      let y ← ProbOracleComp.query (.get 5)
      let _ ← ProbOracleComp.query (.sample (y + 1))
      ProbOracleComp.query (ROQuery.get (y + 1))
    ProbComp.eval (Prod.fst <$> (D.runState (roEager shiftBit)).run t₀) =
      ProbComp.eval (Prod.fst <$> (D.runState (roLazy shiftBit)).run t₀) :=
  eval_ro_eager_eq_lazy shiftBit _ t₀

/-- `map_memoize_eq_roLazy_get` and `eval_roLazy_get_eq_answer` compose cleanly on `ℕ` keys. -/
example (l : List (ℕ × ℕ)) (x : ℕ) :
    (ProbComp.eval ((memoize shiftBit x).run l)).map (fun p => (p.1, Table.ofList p.2)) =
      (RandomOracle.answer (fun z => ProbComp.eval (shiftBit z)) x (Table.ofList l).toCache).map
        (fun p => (p.1, ⟨p.2⟩)) := by
  rw [← eval_roLazy_get_eq_answer, ← map_memoize_eq_roLazy_get, ProbComp.eval_map]
  rfl

/-! ### `OraclePkg` linking and lowering -/

/-- Stateful wrapper that pre-samples the next counter value and reads the requested key. -/
private def prefetchPkg : OraclePkg (ROSpec ℕ ℕ) (fun _ : ℕ => ℕ) ℕ where
  handle x n := do
    let _ ← ProbOracleComp.query (ROQuery.sample n)
    let y ← ProbOracleComp.query (ROQuery.get x)
    pure (y, n + 1)

/-- `scoped grind` lowers `OraclePkg.link` and `OraclePkg.ofState` to `OraclePkg.attach`. -/
example (x : ℕ) (o : (q : ROQuery ℕ) → StateT (Table ℕ ℕ) ProbComp (ROSpec ℕ ℕ q))
    (q : ROQuery ℕ) :
    (OraclePkg.ofState o).toOracle q = o q ∧
      (prefetchPkg ∘ₚ roLazyPkg shiftBit).toOracle x =
        prefetchPkg.attach (roLazyPkg shiftBit).toOracle x := by
  grind

/-- Linking `prefetchPkg` with `roEagerPkg` vs. `roLazyPkg` preserves the output law, and running
one linked step on a cached key advances the wrapper counter without modifying the lazy table. -/
example (A : ProbOracleComp (fun _ : ℕ => ℕ) ℕ) (n₀ : ℕ) :
    ProbComp.eval
        (Prod.fst <$> (A.runState (prefetchPkg ∘ₚ roEagerPkg shiftBit).toOracle).run (n₀, ∅)) =
      ProbComp.eval
        (Prod.fst <$> (A.runState (prefetchPkg ∘ₚ roLazyPkg shiftBit).toOracle).run (n₀, ∅)) ∧
    ((prefetchPkg ∘ₚ roLazyPkg shiftBit).toOracle 3).run (n₀, (∅ : Table ℕ ℕ).set 3 99) =
      pure (99, (n₀ + 1, (∅ : Table ℕ ℕ).set 3 99)) := by
  refine ⟨eval_link_roEagerPkg_eq_roLazyPkg shiftBit prefetchPkg A n₀ ∅, ?_⟩
  rw [OraclePkg.toOracle_link, OraclePkg.run_attach]
  change (fun x => (x.1.1, (x.1.2, x.2))) <$>
      ((prefetchPkg.handle 3 n₀).runState (roLazyPkg shiftBit).toOracle).run _ = _
  simp [prefetchPkg, run_roLazy_get]

end CslibFrontierTests.OracleEffects
