/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RunBatch
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Routing

/-!
# PRAM inference for HM plans

Compile a plan once to its static circuit of job addresses and a table of
starting words. A single PRAM execution takes this table to a descriptor
graph, a type error, or an explicit capacity error. The slot argument `b`
provides `b + 1` descriptors per use. The output graph shares one set of
type variables across the argument and result positions. Costs start at the
compiled table. They exclude generating and storing the wiring and expanding
the shared result into a tree.

## Main results

* `Batch.measured` relates the executable interface to a single terminating
  machine invocation with the stated charge.
* `Batch.iff` characterizes a conclusive answer on an open term.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph RoundTable

universe u v

namespace Plan

variable (p : Plan) (n b : ℕ)

/-- Static addresses used in a batch when all references point to earlier jobs. -/
abbrev wiring : Option (Wiring (p.jobs n).length (p.rowCount n b) b) :=
  network b (p.jobs n) (p.lastIndex n)

/-- An ordered plan always has a validated static wiring. -/
theorem exists_wiring {p : Plan} {n : ℕ} (b : ℕ) (ord : p.Ordered n 0) :
    ∃ net, p.wiring n b = some net :=
  exists_network (p.lastIndex n) (ordered_jobs ord)

/-- Execute this plan at a fixed slot capacity, returning `none` if static routing
fails. Root inference and source readback bind `p.wiring n b` directly so they can
reuse the validated wiring when reading the verdict, and relate back to `invoke`
in proofs. -/
@[expose, inline] def invoke {rule : WriteRule} (k : Kernel rule (p.rowCount n b)) :
    Option (Result k.memory k.width) :=
  (p.wiring n b).bind fun net =>
    (k.batch net).run rule (k.start net (input b (p.jobs n)).get)

theorem finished {p : Plan} {n b : ℕ} {rule : WriteRule} {k : Kernel rule (p.rowCount n b)}
    {out : Result k.memory k.width} (ord : p.Ordered n 0) (ran : p.invoke n b k = some out)
    (Base : Type u) (X : Type v) :
    ∃ net, p.wiring n b = some net ∧
      k.Finished net (input b (p.jobs n)).get Base X out.memory := by
  obtain ⟨net, hw, hrun⟩ := Option.bind_eq_some_iff.mp ran
  have jobs := ordered_jobs ord
  obtain ⟨other, ok, _, _, done⟩ := Kernel.batch_spec jobs (realizes jobs hw)
    (k.bounded net (input b (p.jobs n)).get Base) X
  obtain rfl := Option.some.inj (ok.symm.trans hrun)
  exact ⟨net, hw, done⟩

end Plan

/-- The last pass on a compiled plan uses the refreshed rows of every job
and occurs after the dependencies of the root have been resolved. -/
theorem Kernel.FinalPass.onPlan {rule : WriteRule} {n b : ℕ} {p : Plan}
    {k : Kernel rule (p.rowCount n b)} {mem : Memory k.memory k.width}
    {Base : Type u} {net : Wiring (p.jobs n).length (p.rowCount n b) b}
    (hw : p.wiring n b = some net)
    (last : k.FinalPass net (input b (p.jobs n)).get Base mem) :
    p.levels n ≤ last.round + 1 ∧
      InferenceResult k.solver.layout Base
        (batchRows b (p.jobs n) last.table).get
        last.mid last.waves := by
  constructor
  · simpa only [network_last hw] using! last.ready
  · simpa only [update_rows hw] using! last.solved

namespace Batch

/-- The observable answer retains the cost on all three paths. -/
structure Answer where
  /-- Graph or reason for stopping. -/
  verdict : Verdict
  /-- Charge of the single PRAM computation. -/
  usage : Usage

variable {rule : WriteRule} (machine : ∀ n, Kernel rule n) (n b : ℕ) (p : Plan)

/-- Run the controller from the compiled rows. The option reflects failure
of routing or PRAM evaluation and is always populated on an ordered plan. -/
@[expose] def run : Option Answer :=
  let k := machine (p.rowCount n b)
  (p.wiring n b).bind fun net =>
    ((k.batch net).run rule (k.start net (input b (p.jobs n)).get)).map fun out =>
      ⟨k.verdict net out.memory, out.usage⟩

/-- Evidence for both the running time and the answer obtained from memory. -/
@[expose] def Measured (d : ℕ) (answer : Answer) : Prop :=
  let k := machine (p.rowCount n b)
  ∃ net out, p.wiring n b = some net ∧
    (k.batch net).run rule (k.start net (input b (p.jobs n)).get) = some out ∧
    answer = ⟨k.verdict net out.memory, out.usage⟩ ∧
    out.usage ≤ k.batchLimit (p.jobs n).length d (p.levels n)

variable {Base : Type u} {X : Type v} {n b p} {d : ℕ} {ans : Answer}

theorem measured {net : Wiring (p.jobs n).length (p.rowCount n b) b}
    (ord : p.Ordered n 0) (hw : p.wiring n b = some net) (X : Type v)
    (bound : (machine (p.rowCount n b)).Bounded net (input b (p.jobs n)).get Base d) :
    ∃ ans, run machine n b p = some ans ∧ Measured machine n b p d ans ∧
      Concludes (p.jobs n) Base X b (p.lastIndex n) ans.verdict := by
  have ordered := Plan.ordered_jobs ord
  have real := realizes ordered hw
  obtain ⟨out, ran, _, cost, done, _⟩ :=
    Kernel.batch_spec ordered real bound X
  rw [network_last hw] at cost done
  exact ⟨_, by simp only [run, hw, ran, Option.bind_some, Option.map_some],
    ⟨net, out, hw, ran, rfl, cost⟩, done⟩

theorem terminates (b : ℕ) (ord : p.Ordered n 0) : (run machine n b p).isSome := by
  obtain ⟨net, hw⟩ := Plan.exists_wiring b ord
  obtain ⟨ans, ok, _⟩ := measured machine ord hw Unit
    ((machine _).bounded net (input b (p.jobs n)).get Empty)
  exact Option.isSome_iff_exists.mpr ⟨ans, ok⟩

variable {machine} {Δ : List (Mono Base X)} {a : Mono Base X} {e : Expr}

theorem concludes (ord : p.Ordered n 0) (done : run machine n b p = some ans)
    (Base : Type u) (X : Type v) : Concludes (p.jobs n) Base X b (p.lastIndex n) ans.verdict := by
  obtain ⟨net, hw, hmap⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨out, hrun, rfl⟩ := Option.map_eq_some_iff.mp hmap
  have ran : p.invoke n b (machine (p.rowCount n b)) = some out := by
    simp only [Plan.invoke, hw, hrun, Option.bind_some]
  obtain ⟨net', hw', fin⟩ := p.finished ord ran Base X
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  simpa only [network_last hw] using! fin.1

theorem iff (eq : plan Δ.length e = some p) (done : run machine Δ.length b p = some ans)
    (space : ans.verdict ≠ .exhausted) :
    ans.verdict.Admits (Region.curry Δ a) ↔ Typing (Δ.map Scheme.mono) e a := by
  exact (concludes (plan_ordered eq) done Base X).iff eq rfl space

end Batch

end Cslib.LambdaCalculus.HindleyMilner
