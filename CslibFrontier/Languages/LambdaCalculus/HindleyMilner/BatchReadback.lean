/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.SourceLabels
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.SourceReadback

/-!
# Inspecting source types after parallel HM inference

The caller supplies the static source index computed with the plan. Keeping
the batch result also keeps access to every source type from the same final
memory. No copies of the individual solved syntax trees are needed.

## Main results

* `Batch.inspect_answer` identifies the verdict and charge of `Batch.inspect`
  with those of `Batch.run`, including on type and capacity errors.
* `Batch.inspect_iff` characterizes a successful result both by coherent
  source annotations and by the ordinary HM judgment.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM RoundTable

namespace Batch

universe u v

/-- The ordinary answer together with access to intermediate types.
The windows are meaningful when the verdict is `.complete`. -/
structure Inspection where
  /-- Verdict and resources used. -/
  answer : Answer
  /-- All job and declaration positions in final memory. -/
  views : Graph.Views
  /-- Optional PRAM gather at these addresses. Only available on success. -/
  collect : List Graph.Address → Option Labels

variable {rule : WriteRule} (machine : ∀ n, Kernel rule n) (n b : ℕ) (p : Plan)

/-- Run one batch and expose the syntax ports in the returned memory. -/
@[expose] def inspect : Option Inspection :=
  let k := machine (p.rowCount n b)
  (p.wiring n b).bind fun net =>
    ((k.batch net).run rule (k.start net (input b (p.jobs n)).get)).map fun out =>
      let v := k.verdict net out.memory
      ⟨⟨v, out.usage⟩, views b (p.jobs n) (output k.solver.layout out.memory),
        match v with
        | .complete _ => emit k out.memory
        | _ => fun _ => none⟩

theorem inspect_answer : (inspect machine n b p).map Inspection.answer = run machine n b p := by
  simp only [inspect, run, Option.map_bind, Option.map_map, Function.comp_def]

variable {Base : Type u} {X : Type v} {e : Expr} {g : Signature} {out : Inspection}
  {Δ : List (Mono Base X)} {a : Mono Base X} {loc : Graph.Index e}
  {machine n b p}

theorem Inspection.ran (ok : inspect machine n b p = some out) :
    run machine n b p = some out.answer := by
  rw [← inspect_answer, ok, Option.map_some]

theorem Inspection.work (ok : inspect machine n b p = some out) :
    out.answer.usage.work ≤ (machine (p.rowCount n b)).workers * out.answer.usage.time := by
  obtain ⟨net, _, hmap⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨res, ran, rfl⟩ := Option.map_eq_some_iff.mp hmap
  have cap := (machine (p.rowCount n b)).capacity_solver
  simpa only [max_eq_right (show 1 ≤ (machine (p.rowCount n b)).workers by omega)]
    using (Program.work_bounds ran).2

theorem Inspection.collect_work {req : List Graph.Address} {labels : Labels}
    (ok : inspect machine n b p = some out) (got : out.collect req = some labels) :
    labels.usage.work ≤ (machine (p.rowCount n b)).workers * labels.usage.time := by
  obtain ⟨net, _, hmap⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨res, _, rfl⟩ := Option.map_eq_some_iff.mp hmap
  dsimp only at got
  cases h : (machine (p.rowCount n b)).verdict net res.memory with
  | complete =>
    rw [h] at got
    exact emit_work got
  | rejected | exhausted =>
    rw [h] at got
    contradiction

theorem Inspection.no_transfer (ok : inspect machine n b p = some out)
    (failed : ∀ g, out.answer.verdict ≠ .complete g) (req : List Graph.Address) :
    out.collect req = none := by
  obtain ⟨net, _, hmap⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨res, _, rfl⟩ := Option.map_eq_some_iff.mp hmap
  dsimp only at failed ⊢
  cases v : (machine (p.rowCount n b)).verdict net res.memory with
  | complete g => exact (failed g v).elim
  | rejected | exhausted => rfl

theorem inspect_correct [DecidableEq Base] (eq : plan n e = some p)
    (ok : inspect machine n b p = some out) (done : out.answer.verdict = .complete g) :
    Graph.Views.Correct.{u, v} out.views p n Base := by
  obtain ⟨net, hw, hmap⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨res, hrun, rfl⟩ := Option.map_eq_some_iff.mp hmap
  have ran : p.invoke n b (machine (p.rowCount n b)) = some res := by
    simp only [Plan.invoke, hw, hrun, Option.bind_some]
  exact views_correct eq hw ran done

theorem inspect_iff (eq : plan Δ.length e = some p) (idx : Graph.index Δ.length e = some loc)
    (ok : inspect machine Δ.length b p = some out)
    (done : out.answer.verdict = .complete g) :
    (g.Admits (Region.curry Δ a) ↔ Graph.Readback p out.views loc Δ a) ∧
    (Graph.Readback p out.views loc Δ a ↔ Typing (Δ.map Scheme.mono) e a) := by
  classical
  have port := Graph.readback_iff (a := a) (inspect_correct eq ok done) eq idx
  have principal := iff (a := a) eq (Inspection.ran ok) (by rw [done]; simp)
  rw [done] at principal
  exact ⟨principal.trans port.symm, port⟩

end Batch

end Cslib.LambdaCalculus.HindleyMilner
