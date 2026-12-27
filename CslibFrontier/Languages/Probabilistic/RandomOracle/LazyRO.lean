/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Package
public import CslibFrontier.Languages.Probabilistic.Oracle.StateEffects
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList

/-!
# Eager and lazy random oracles on arbitrary domains

Library infrastructure (no cited result) for delayed-sampling random-oracle arguments without any
`Fintype` or `Finite` assumption on the input or output type. Whereas
`Cslib.RandomOracle.run_interpret_answer_complete` completes an entire finite-domain cache at once,
and `Cslib.ProbOracleComp.runWith_presample` pre-samples a single fixed parameter, this module
provides a two-operation interface `ROQuery In` (`sample x` to pre-sample an arbitrary adaptive key
without returning the answer, and `get x` to read the memoized answer) backed by
`Cslib.Oracle.Table`, together with computable `ProbComp` handlers `roEager` and `roLazy` and
`Cslib.ClosedPkg` wrappers `roEagerPkg` and `roLazyPkg`.

The handlers bridge directly to `Cslib.RandomOracle.Cache`, `Cslib.RandomOracle.answer`, and
`Cslib.memoize`. The eager-versus-lazy output equivalence (`eval_ro_eager_eq_lazy` and the
linked-package form `eval_link_roEagerPkg_eq_roLazyPkg`) reuses
`Cslib.RandomOracle.answerList`, `Cslib.RandomOracle.answerList_append`,
`Cslib.RandomOracle.answerList_cons`, `Cslib.RandomOracle.answerList_bind_answer`, and
`Cslib.ProbOracleComp.runWith_map_fst_simulation` to record eagerly sampled keys in a ghost list and
commute every `get` past pending draws, with no `Nodup`, query-bound, or finiteness hypotheses.

Equations on `roLazy`, `roEager`, and their packages are stated in `StateT.run` form (with the
reduced result type `α := Unit` or `α := Out` so `simp` discrimination trees match both
`ROSpec`-typed and reduced calls) so callers do not unfold `StateT.run` in `simp`. All `grind` rules
are scoped to `Cslib.RandomOracle`.

## Main definitions

* `Cslib.Oracle.Table.toCache`: view a `Table In Out` as a `Cslib.RandomOracle.Cache`.
* `Cslib.RandomOracle.ROQuery`, `Cslib.RandomOracle.ROSpec`: two-operation (`sample` / `get`)
  random-oracle query type and response specification.
* `Cslib.RandomOracle.roLazy`, `Cslib.RandomOracle.roEager`: computable lazy and eager-on-`sample`
  stateful `ProbComp` handlers over `Table In Out`.
* `Cslib.RandomOracle.roLazyPkg`, `Cslib.RandomOracle.roEagerPkg`: `Cslib.ClosedPkg` wrappers built
  via `Cslib.OraclePkg.ofState`.

## Interface lemmas

* `Cslib.RandomOracle.run_roLazy_sample`, `Cslib.RandomOracle.run_roLazy_get`,
  `Cslib.RandomOracle.run_roEager_sample`, `Cslib.RandomOracle.roEager_get`,
  `Cslib.RandomOracle.run_roEager_sample_eq_map_get`, `Cslib.RandomOracle.toOracle_roLazyPkg`,
  `Cslib.RandomOracle.toOracle_roEagerPkg`: `StateT.run` and package-lowering equations.

## Main results

* `Cslib.RandomOracle.eval_roLazy_get_eq_answer`,
  `Cslib.RandomOracle.eval_roEager_sample_eq_answer`: single-step evaluation bridges to
  `Cslib.RandomOracle.answer`.
* `Cslib.RandomOracle.map_memoize_eq_roLazy_get`: exact `ProbComp` bridge from `Cslib.memoize` to
  `roLazy` along `Cslib.Oracle.Table.ofList`.
* `Cslib.RandomOracle.eval_ro_eager_eq_lazy`,
  `Cslib.RandomOracle.eval_link_roEagerPkg_eq_roLazyPkg`: eager-versus-lazy output-distribution
  equivalence for every adaptive `ProbOracleComp` distinguisher from an arbitrary initial table
  (directly and behind any stateful `Cslib.OraclePkg`), with no `Fintype In` or `Fintype Out`
  requirement.
-/

public section

namespace Cslib.Oracle.Table

universe u

/-- View a `Table In Out` as a `Cslib.RandomOracle.Cache`. -/
abbrev toCache {In Out : Type u} (t : Table In Out) :
    Cslib.RandomOracle.Cache (fun _ : In => Out) := t.get

end Cslib.Oracle.Table

namespace Cslib.RandomOracle

open Cslib.Oracle Cslib.Probability
open scoped Cslib.OraclePkg

/-! ### Two-operation random-oracle interface and handlers -/

/-- Queries to a delayed-sampling random oracle: `sample x` requests pre-sampling at `x` without
returning the value, and `get x` returns the memoized value at `x`. -/
inductive ROQuery (In : Type) where
  /-- Pre-sample the oracle output at `x` if not already cached. -/
  | sample (x : In)
  /-- Read the oracle output at `x`, sampling and caching on first access. -/
  | get (x : In)
  deriving DecidableEq, Repr

/-- Response specification of `ROQuery In` with output type `Out`. -/
abbrev ROSpec (In Out : Type) : ROQuery In → Type
  | .sample _ => Unit
  | .get _ => Out

section Handlers

variable {In Out : Type} [DecidableEq In]

/-- Lazy random oracle: `sample x` is a no-op; `get x` returns the cached value or draws and stores
a fresh value from `dout x`. -/
@[expose] def roLazy (dout : In → ProbComp Out) :
    (q : ROQuery In) → StateT (Table In Out) ProbComp (ROSpec In Out q)
  | .sample _ => fun t => pure ((), t)
  | .get x => fun t =>
    match t.get x with
    | some y => pure (y, t)
    | none => do
      let y ← dout x
      pure (y, t.set x y)

/-- Eager-on-`sample` random oracle: `sample x` draws and stores a fresh value from `dout x` when
`x` is absent; `get x` behaves identically to `roLazy`. -/
@[expose] def roEager (dout : In → ProbComp Out) :
    (q : ROQuery In) → StateT (Table In Out) ProbComp (ROSpec In Out q)
  | .sample x => fun t =>
    match t.get x with
    | some _ => pure ((), t)
    | none => do
      let y ← dout x
      pure ((), t.set x y)
  | .get x => roLazy dout (.get x)

/-- `roLazy` packaged as a `ClosedPkg` via `OraclePkg.ofState`. -/
@[expose] def roLazyPkg (dout : In → ProbComp Out) : ClosedPkg (ROSpec In Out) (Table In Out) :=
  OraclePkg.ofState (roLazy dout)

/-- `roEager` packaged as a `ClosedPkg` via `OraclePkg.ofState`. -/
@[expose] def roEagerPkg (dout : In → ProbComp Out) : ClosedPkg (ROSpec In Out) (Table In Out) :=
  OraclePkg.ofState (roEager dout)

/-- `roLazy` treats `sample x` as a no-op. -/
@[simp, scoped grind =] theorem run_roLazy_sample (dout : In → ProbComp Out) (x : In)
    (t : Table In Out) : StateT.run (α := Unit) (roLazy dout (.sample x)) t = pure ((), t) := rfl

/-- `StateT.run` equation for `roLazy` on `get x`. -/
@[scoped grind =] theorem run_roLazy_get (dout : In → ProbComp Out) (x : In) (t : Table In Out) :
    StateT.run (α := Out) (roLazy dout (.get x)) t =
      match t.get x with
      | some y => pure (y, t)
      | none => (do let y ← dout x; pure (y, t.set x y)) := rfl

/-- `StateT.run` equation for `roEager` on `sample x`. -/
@[scoped grind =] theorem run_roEager_sample (dout : In → ProbComp Out) (x : In)
    (t : Table In Out) :
    StateT.run (α := Unit) (roEager dout (.sample x)) t =
      match t.get x with
      | some _ => pure ((), t)
      | none => (do let y ← dout x; pure ((), t.set x y)) := rfl

/-- `roEager` agrees with `roLazy` on `get x`. -/
@[simp, scoped grind =] theorem roEager_get (dout : In → ProbComp Out) (x : In) :
    roEager dout (.get x) = roLazy dout (.get x) := rfl

/-- `roEager` on `sample x` runs `roLazy` on `get x` and discards the returned value. -/
theorem run_roEager_sample_eq_map_get (dout : In → ProbComp Out) (x : In) (t : Table In Out) :
    StateT.run (α := Unit) (roEager dout (.sample x)) t =
      (fun p => ((), p.2)) <$> StateT.run (α := Out) (roLazy dout (.get x)) t := by
  rw [run_roEager_sample, run_roLazy_get]
  cases t.get x <;> simp

/-- Lowering `roLazyPkg` recovers `roLazy`. -/
@[simp, scoped grind =] theorem toOracle_roLazyPkg (dout : In → ProbComp Out) (q : ROQuery In) :
    (roLazyPkg dout).toOracle q = roLazy dout q :=
  OraclePkg.toOracle_ofState (roLazy dout) q

/-- Lowering `roEagerPkg` recovers `roEager`. -/
@[simp, scoped grind =] theorem toOracle_roEagerPkg (dout : In → ProbComp Out) (q : ROQuery In) :
    (roEagerPkg dout).toOracle q = roEager dout q :=
  OraclePkg.toOracle_ofState (roEager dout) q

/-! ### Bridges to `RandomOracle.answer` and `Cslib.memoize` -/

/-- On `get x`, evaluating `roLazy` equals `RandomOracle.answer` wrapped in `Table.mk`. -/
theorem eval_roLazy_get_eq_answer (dout : In → ProbComp Out) (x : In) (t : Table In Out) :
    ProbComp.eval (StateT.run (α := Out) (roLazy dout (.get x)) t) =
      (answer (fun z => ProbComp.eval (dout z)) x t.toCache).map (fun p => (p.1, ⟨p.2⟩)) := by
  rw [run_roLazy_get]
  cases hx : t.get x with
  | some y =>
    rw [answer_of_some _ t.toCache x y hx]
    simp only [pmf_norm]
  | none =>
    rw [answer_of_none _ t.toCache x hx]
    have hset : ∀ y, t.set x y = ⟨Function.update t.get x (some y)⟩ :=
      fun y => congrArg Table.mk (t.get_set_eq_update x y)
    simp only [pmf_norm, hset]
    rfl

/-- On `sample x`, evaluating `roEager` runs `RandomOracle.answer` and discards its value. -/
theorem eval_roEager_sample_eq_answer (dout : In → ProbComp Out) (x : In) (t : Table In Out) :
    ProbComp.eval (StateT.run (α := Unit) (roEager dout (.sample x)) t) =
      (answer (fun z => ProbComp.eval (dout z)) x t.toCache).map (fun p => ((), ⟨p.2⟩)) := by
  rw [run_roEager_sample_eq_map_get, ProbComp.eval_map, eval_roLazy_get_eq_answer, PMF.map_comp]
  rfl

/-- Mapping the list cache of `Cslib.memoize` by `Table.ofList` yields `roLazy` on `get x` as an
exact `ProbComp` equality. -/
theorem map_memoize_eq_roLazy_get [BEq In] [LawfulBEq In] (dout : In → ProbComp Out) (x : In)
    (l : List (In × Out)) :
    Prod.map id Table.ofList <$> (memoize dout x).run l =
      StateT.run (α := Out) (roLazy dout (.get x)) (Table.ofList l) := by
  rw [run_roLazy_get, Table.get_ofList]
  change Prod.map id Table.ofList <$> memoize dout x l = _
  cases h : l.lookup x with
  | some y => simp [memoize_of_some dout x l y h]
  | none => simp [memoize_of_none dout x l h]

/-! ### Eager-versus-lazy equivalence without `Fintype` -/

/-- Ghost-augmented lazy kernel recording every `sample x` key in a pending list without drawing. -/
private noncomputable def pendingLazy (d : In → PMF Out) :
    (q : ROQuery In) → StateT (List In × Cache (fun _ : In => Out)) PMF (ROSpec In Out q)
  | .sample x => fun (ps, c) => PMF.pure ((), (ps ++ [x], c))
  | .get x => fun (ps, c) => (answer d x c).map fun (v, c') => (v, (ps, c'))

/-- **Eager-versus-lazy random-oracle equivalence from an arbitrary initial table** (requiring no
`Fintype In` or `Fintype Out`). Replacing `roEager dout` with `roLazy dout` leaves the output
distribution of every adaptive `ProbOracleComp` distinguisher unchanged. -/
theorem eval_ro_eager_eq_lazy {β : Type} (dout : In → ProbComp Out)
    (D : ProbOracleComp (ROSpec In Out) β) (t₀ : Table In Out) :
    ProbComp.eval (Prod.fst <$> (D.runState (roEager dout)).run t₀) =
      ProbComp.eval (Prod.fst <$> (D.runState (roLazy dout)).run t₀) := by
  let d : In → PMF Out := fun x => ProbComp.eval (dout x)
  let rel : List In × Cache (fun _ : In => Out) → PMF (Table In Out) :=
    fun (ps, c) => (answerList d ps c).map Table.mk
  have hEager := ProbOracleComp.runWith_map_fst_simulation (pendingLazy d)
    (fun q t => ProbComp.eval ((roEager dout q).run t)) rel
    (fun q ⟨ps, c⟩ => by
      cases q with
      | sample x =>
        simp only [pendingLazy, rel, answerList_append, answerList_cons, pmf_norm]
        refine congrArg (PMF.bind _) (funext fun c' => ?_)
        rw [eval_roEager_sample_eq_answer]
        simp only [answerList, pmf_norm, d]
        rfl
      | get x =>
        simp only [pendingLazy, rel, roEager_get, pmf_norm]
        have hcomm := congrArg
          (PMF.map fun p : Out × Cache (fun _ : In => Out) => (p.1, Table.mk p.2))
          (answerList_bind_answer d ps x c)
        simp only [pmf_norm] at hcomm
        refine hcomm.symm.trans (congrArg (PMF.bind _) (funext fun c' => ?_))
        exact (eval_roLazy_get_eq_answer dout x ⟨c'⟩).symm)
    D ([], t₀.get)
  have hLazy := ProbOracleComp.runWith_map_fst_of_represent (pendingLazy d)
    (fun q t => ProbComp.eval ((roLazy dout q).run t)) (fun s => Table.mk s.2)
    (fun q ⟨_, c⟩ => by
      cases q with
      | sample x =>
        simp only [pendingLazy, pmf_norm]
        rw [run_roLazy_sample, ProbComp.eval_pure]
      | get x =>
        simp only [pendingLazy, pmf_norm, d]
        exact (eval_roLazy_get_eq_answer dout x ⟨c⟩).symm)
    D ([], t₀.get)
  simp only [rel, answerList, pmf_norm] at hEager
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState]
  exact hEager.symm.trans hLazy

/-- **Eager-versus-lazy equivalence behind a stateful `OraclePkg`** (requiring no `Fintype In` or
`Fintype Out`). Linking `P` with `roEagerPkg dout` or `roLazyPkg dout` yields the same output
distribution for every adaptive program `A` and initial state `(r₀, t₀)`. -/
theorem eval_link_roEagerPkg_eq_roLazyPkg {QOut ρ β : Type} {specOut : QOut → Type}
    (dout : In → ProbComp Out) (P : OraclePkg (ROSpec In Out) specOut ρ)
    (A : ProbOracleComp specOut β) (r₀ : ρ) (t₀ : Table In Out) :
    ProbComp.eval (Prod.fst <$> (A.runState (P ∘ₚ roEagerPkg dout).toOracle).run (r₀, t₀)) =
      ProbComp.eval (Prod.fst <$> (A.runState (P ∘ₚ roLazyPkg dout).toOracle).run (r₀, t₀)) := by
  have hlink (Q : ClosedPkg (ROSpec In Out) (Table In Out))
      (O : (q : ROQuery In) → StateT (Table In Out) ProbComp (ROSpec In Out q))
      (hQ : ∀ q, Q.toOracle q = O q) : (P ∘ₚ Q).toOracle = P.attach O :=
    funext fun q => by rw [OraclePkg.toOracle_link, funext hQ]
  rw [hlink _ _ (toOracle_roEagerPkg dout), hlink _ _ (toOracle_roLazyPkg dout)]
  have h := congrArg (PMF.map Prod.fst) (eval_ro_eager_eq_lazy dout (P.simulate A r₀) t₀)
  simpa only [OraclePkg.runState_simulate, pmf_norm] using h

end Handlers

end Cslib.RandomOracle
