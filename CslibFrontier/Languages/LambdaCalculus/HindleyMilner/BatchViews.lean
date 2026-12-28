/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.LastSolve

/-!
# Source windows in a shared batch answer

The port following a job's copied signatures is the result of the term.
All its internal syntax ports are consecutive. Relocating each of them
through the static placement therefore gives a window into the same solver
memory, independent of how much of a slot was used.

## Main results

* `Batch.LastSolve.annotated` checks a whole window under a single valuation.
* `Batch.LastSolve.realize` extends any possible result type to such a window.
* `Batch.views_correct` connects all the windows to source reconstruction.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow RoundTable

namespace Batch

universe u v

variable {rule : WriteRule} {n b : ℕ} {p : Plan} {e : Expr}
  {Base : Type u} {X : Type v} {rs : List Region} {db : Results Base}
  {read : Fin (2 * volume b rs) → Option Signature}

/-- Static port number, skipping the descriptors copied before a job. -/
@[expose] def syntaxPort (b : ℕ) (rs : List Region) (j : Fin rs.length) (i : ℕ) :
    Option (Fin (2 * volume b rs)) :=
  if h : 2 * copies b (rs.get j) + i < 2 * size b (rs.get j) then
    some (Assembly.ports (addr b rs j) ⟨_, h⟩)
  else none

/-- A syntax-only window into one job. -/
@[expose] def window (b : ℕ) (rs : List Region) (read : Fin (2 * volume b rs) → Option Signature)
    (j : Fin rs.length) : Graph.Window :=
  ⟨_, read, syntaxPort b rs j⟩

/-- All windows refer to the same graph. The last job is the root expression,
so only its predecessors supply declaration signatures. -/
@[expose] def views (b : ℕ) (rs : List Region) (read : Fin (2 * volume b rs) → Option Signature) :
    Graph.Views where
  job i := if h : i < rs.length then some (window b rs read ⟨i, h⟩) else none
  saved i := if h : i + 1 < rs.length then read (jobRoot b rs ⟨i, by omega⟩) else none

private theorem offset {r : Region} {i : ℕ} :
    2 * copies b r + i < 2 * size b r ↔ i < 2 * r.nodeCount := by
  rw [size, copies, Region.term_nodeCount, Nat.mul_add 2, Nat.add_lt_add_iff_left]

namespace LastSolve

variable (h : LastSolve rs b db X read) (j : Fin rs.length)

include h in
theorem annotated {τ : ℕ → Mono Base X}
    (ok : (window b rs read j).Valid (rs.get j).nodeCount τ) :
    Region.Annotated db τ [] 0 (rs.get j) := by
  obtain ⟨lay⟩ := refresh_spec h.table (h.scope_at j)
  obtain ⟨σ, valid, mapped⟩ := ok
  change Fin (2 * volume b rs) → Mono Base X at σ
  change Readback read σ at valid
  rw [h.outputs, output_joint_iff h.solved] at valid
  let arr := assembly b rs (fun j => refresh h.table (rs.get j))
  have localSol := (arr.solutions_iff.mp valid).1 j
  have assign : TypeAssignment.ofSlots _ ((σ ∘ arr.view j) ∘ lay.src.ports) =
      Region.annotation τ 0 (Region.term 0 0 (rs.get j)) := by
    refine congrArg (TypeAssignment.ofSlots _) ?_
    funext s
    have lt := (lay.src.ports s).isLt
    rw [lay.port_eq] at lt
    change 2 * copies b (rs.get j) + TypeSlot.position 0 s < 2 * size b (rs.get j) at lt
    obtain ⟨a, addrEq, value⟩ := mapped _ (offset.mp lt)
    simp only [window, syntaxPort, dite_eq_left lt] at addrEq
    have pos : lay.src.ports s = (⟨_, lt⟩ : Fin (2 * size b (rs.get j))) :=
      Fin.ext (lay.port_eq s)
    exact (congrArg (σ ∘ arr.view j) pos).trans
      ((congrArg σ (Option.some.inj addrEq)).trans value)
  obtain ⟨ts, admits, typeOk⟩ := (Pool.assignment_iff lay _).mp ⟨_, localSol, assign⟩
  apply Region.annotated_of_satisfies _ (h.scope_at j) typeOk
  exact instances_of_inputs (fun i hi t => (h.exactInputs j i hi t).mp) admits

include h in
theorem realize {a : Mono Base X} (ok : Region.Types db [] (rs.get j) a) :
    ∃ τ, (window b rs read j).Valid (rs.get j).nodeCount τ ∧ τ 0 = a := by
  have root := (h.at_job j a).mpr ok
  rw [h.outputs, output_iff h.solved] at root
  obtain ⟨σ, sol, eq⟩ := root
  let τ i :=
    if hi : 2 * copies b (rs.get j) + i < 2 * size b (rs.get j) then
      σ (Assembly.ports (addr b rs j) ⟨_, hi⟩)
    else a
  refine ⟨τ, ⟨σ, ?_, fun i hi => ?_⟩, ?_⟩
  · change Readback read σ
    rw [h.outputs, output_joint_iff h.solved]
    exact sol
  · simp only [window, syntaxPort, τ, dite_eq_left (offset.mpr hi)]
    exact ⟨_, rfl, rfl⟩
  · have lt := Nat.mul_lt_mul_of_pos_left (copies_lt b (rs.get j)) (by decide : 0 < 2)
    simp only [τ, Nat.add_zero, dite_eq_left lt]
    exact eq

end LastSolve

theorem views_correct [DecidableEq Base] {k : Kernel rule (p.rowCount n b)}
    {net : Wiring (p.jobs n).length (p.rowCount n b) b}
    {out : Result k.memory k.width} {g : Signature}
    (eq : plan n e = some p) (hw : p.wiring n b = some net)
    (ran : p.invoke n b k = some out)
    (done : k.verdict net out.memory = .complete g) :
    Graph.Views.Correct.{u, v} (views b (p.jobs n)
      (output k.solver.layout out.memory)) p n Base := by
  constructor
  · intro Y i r found a
    obtain ⟨h⟩ := lastSolve (Base := Base) eq hw ran done Y
    have hi := (List.getElem?_eq_some_iff.mp found).choose
    have get : (p.jobs n)[i]? = some r := by
      rwa [Plan.jobs, List.getElem?_append_left hi]
    obtain ⟨bound, job⟩ := List.getElem?_eq_some_iff.mp get
    have solved := Plan.execute_solved Region.solve (plan_ordered eq).1
      (Region.solve_iff (Base := Base) Y) i r found
    rw [Nat.zero_add] at solved
    have decl : i + 1 < (p.jobs n).length := by simpa [Plan.jobs] using hi
    simp only [views, dite_eq_left decl]
    refine (h.at_job ⟨i, bound⟩ a).trans ?_
    rw [List.get_eq_getElem, job]
    exact (solved a).symm
  · rintro Y i r get τ ⟨w, address, valid⟩
    obtain ⟨h⟩ := lastSolve (Base := Base) eq hw ran done Y
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
    simp only [views, dite_eq_left hi, Option.some.injEq] at address
    subst w
    exact h.annotated ⟨i, hi⟩ valid
  · intro Y i r get a possible
    obtain ⟨h⟩ := lastSolve (Base := Base) eq hw ran done Y
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
    obtain ⟨τ, valid, root⟩ := h.realize ⟨i, hi⟩ possible
    exact ⟨τ, ⟨_, by simp only [views, dite_eq_left hi], valid⟩, root⟩

end Batch

end Cslib.LambdaCalculus.HindleyMilner
