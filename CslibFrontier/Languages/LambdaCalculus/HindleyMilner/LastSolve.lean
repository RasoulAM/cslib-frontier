/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchInference
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Views

/-!
# Recovering all the job results from a successful batch

A job may not need to publish its last signature. Its solved equations are
still present in the final joint graph. Each read goes to an earlier job on
a path ending at the root, so all these equations were solved with exact
input families. This also covers a definition with no source occurrences.

## Main results

* `Batch.lastSolve` exhibits the final solve and identifies the type family
  of every input with the corresponding scheduled definition.
* `Batch.LastSolve.at_job` reads the type family of any job from this graph.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow RoundTable

namespace Batch

universe u v

variable {rule : WriteRule} {n b : ℕ} {p : Plan} {e : Expr}
  {Base : Type u} {X : Type v} {rs : List Region}
  {read : Fin (2 * volume b rs) → Option Signature}

/-- Evidence about the final table for one choice of type variables. -/
structure LastSolve (rs : List Region) (b : ℕ) (db : Results Base) (X : Type v)
    (read : Fin (2 * volume b rs) → Option Signature) where
  /-- Every use resolves to an earlier declaration. -/
  ordered : Plan.Each (Region.Scoped 0) 0 rs
  /-- The snapshot read by the last solve. -/
  table : ℕ → Slot b
  /-- Its inputs are principal in the final environment. -/
  exactInputs : ∀ j : Fin rs.length, ∀ i ∈ (rs.get j).reads, ∀ a : Mono Base X,
    (table i).signature.Admits a ↔ Region.Instance (db i) a
  /-- Size of the solver memory. -/
  memory : ℕ
  /-- Width of a word. -/
  width : ℕ
  /-- The solver's storage layout. -/
  layout : InferenceLayout (volume b rs) memory
  /-- The contents just after unification. -/
  mid : Memory memory width
  /-- Number of elimination waves. -/
  waves : ℕ
  /-- The final solve used the disjoint union of the refreshed jobs. -/
  solved : InferenceResult layout Base
    (batchRows b rs table).get mid waves
  /-- Unification succeeded. -/
  accepts : layout.Accepts mid
  /-- Finishing the batch preserves every port. -/
  outputs : read = output layout mid

theorem lastSolve [DecidableEq Base] {k : Kernel rule (p.rowCount n b)}
    {net : Wiring (p.jobs n).length (p.rowCount n b) b}
    {out : Result k.memory k.width} {g : Signature}
    (eq : plan n e = some p) (hw : p.wiring n b = some net)
    (ran : p.invoke n b k = some out)
    (done : k.verdict net out.memory = .complete g) (X : Type v) :
    Nonempty (LastSolve (p.jobs n) b (Graph.types Base p) X
      (output k.solver.layout out.memory)) := by
  have ord := plan_ordered eq
  have jobs := Plan.ordered_jobs ord
  obtain ⟨net', hw', fin⟩ := p.finished ord ran Base X
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  obtain ⟨last⟩ := fin.2 g done
  obtain ⟨ready, solved⟩ := last.onPlan hw
  have inv : Invariant (p.jobs n) (Graph.types Base p) X last.round last.table := by
    apply last.snapshot.invariant jobs
    intro i r get used
    rw [Plan.jobs, List.getElem?_append_left (used.lt_defs ord)] at get
    simpa using (Plan.execute_solved Region.solve ord.1
      (Region.solve_iff (Base := Base) X) i r get)
  refine ⟨jobs, last.table, fun j => ?_, _, _, _, last.mid, last.waves, solved, last.accepts,
    last.outputs⟩
  have get := List.getElem?_eq_getElem j.isLt
  exact inv.exact_inputs jobs get ((Plan.time_le_root eq).trans ready)

namespace LastSolve

variable {db : Results Base} (h : LastSolve rs b db X read)

include h in
theorem scope_at (j : Fin rs.length) : Region.Scoped 0 j.val (rs.get j) := by
  simpa using h.ordered _ _ (List.getElem?_eq_getElem j.isLt)

include h in
theorem at_job (j : Fin rs.length) (a : Mono Base X) :
    (∃ s, read (jobRoot b rs j) = some s ∧ s.Admits a) ↔
      Region.Types db [] (rs.get j) a := by
  obtain ⟨v, ports⟩ := valid_batch b h.ordered h.table
  rw [h.outputs, ← ports j, v.at_job h.solved h.accepts]
  exact possible_iff (h.scope_at j) (h.exactInputs j)

end LastSolve

end Batch

end Cslib.LambdaCalculus.HindleyMilner
