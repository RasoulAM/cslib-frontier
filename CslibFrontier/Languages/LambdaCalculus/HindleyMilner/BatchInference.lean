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

/-- All addresses used in a batch, independent of the answers to its solves. -/
abbrev wiring : Wiring (p.jobs n).length (p.rowCount n b) b :=
  network b (p.jobs n) (p.lastIndex n)

/-- Execute this plan at a fixed slot capacity. Both root inference and
source readback project from this same final memory and usage.
Inlining lets the caller reuse the wiring when reading the verdict. -/
@[expose, inline] def invoke {rule : WriteRule} (k : Kernel rule (p.rowCount n b)) :
    Option (Result k.memory k.width) :=
  let net := p.wiring n b
  (k.batch net).run rule (k.start net (input b (p.jobs n)).get)

theorem finished {p : Plan} {n b : ℕ} {rule : WriteRule} {k : Kernel rule (p.rowCount n b)}
    {out : Result k.memory k.width} (ord : p.Ordered n 0) (ran : p.invoke n b k = some out)
    (Base : Type u) (X : Type v) :
    k.Finished (p.wiring n b) (input b (p.jobs n)).get Base X out.memory := by
  have jobs := ordered_jobs ord
  obtain ⟨other, ok, _, _, done⟩ := Kernel.batch_spec jobs (realizes b (p.lastIndex n) jobs)
    (k.bounded (p.wiring n b) (input b (p.jobs n)).get Base) X
  obtain rfl := Option.some.inj (ok.symm.trans ran)
  exact done

end Plan

/-- The last pass on a compiled plan uses the refreshed rows of every job
and occurs after the dependencies of the root have been resolved. -/
theorem Kernel.FinalPass.onPlan {rule : WriteRule} {n b : ℕ} {p : Plan}
    {k : Kernel rule (p.rowCount n b)} {mem : Memory k.memory k.width}
    {Base : Type u}
    (last : k.FinalPass (p.wiring n b) (input b (p.jobs n)).get Base mem)
    (ord : p.Ordered n 0) :
    p.levels n ≤ last.round + 1 ∧
      InferenceResult k.solver.layout Base
        (batchRows b (p.jobs n) last.table).get
        last.mid last.waves := by
  constructor
  · simpa only [Plan.wiring, network_last] using! last.ready
  · simpa only [Plan.wiring, update_rows b _ (Plan.ordered_jobs ord)] using! last.solved

namespace Batch

/-- The observable answer retains the cost on all three paths. -/
structure Answer where
  /-- Graph or reason for stopping. -/
  verdict : Verdict
  /-- Charge of the single PRAM computation. -/
  usage : Usage

variable {rule : WriteRule} (machine : ∀ n, Kernel rule n) (n b : ℕ) (p : Plan)

/-- Run the controller from the compiled rows. The option reflects failure
of PRAM evaluation itself and is always populated on an ordered plan. -/
@[expose] def run : Option Answer :=
  let k := machine (p.rowCount n b)
  let net := p.wiring n b
  (p.invoke n b k).map fun out =>
    ⟨k.verdict net out.memory, out.usage⟩

/-- Evidence for both the running time and the answer obtained from memory. -/
@[expose] def Measured (d : ℕ) (answer : Answer) : Prop :=
  let k := machine (p.rowCount n b)
  let net := p.wiring n b
  ∃ out, p.invoke n b k = some out ∧
    answer = ⟨k.verdict net out.memory, out.usage⟩ ∧
    out.usage ≤ k.batchLimit (p.jobs n).length d (p.levels n)

variable {Base : Type u} {X : Type v} {n b p} {d : ℕ} {ans : Answer}

theorem measured (ord : p.Ordered n 0) (X : Type v)
    (bound : (machine (p.rowCount n b)).Bounded (p.wiring n b) (input b (p.jobs n)).get Base d) :
    ∃ ans, run machine n b p = some ans ∧ Measured machine n b p d ans ∧
      Concludes (p.jobs n) Base X b (p.lastIndex n) ans.verdict := by
  have ordered := Plan.ordered_jobs ord
  have real := realizes b (p.lastIndex n) ordered
  obtain ⟨out, ran, _, cost, done, _⟩ :=
    Kernel.batch_spec ordered real bound X
  simp only [network_last] at cost done
  exact ⟨_, by dsimp only [run, Plan.invoke, Plan.wiring]; rw [ran]; rfl,
    ⟨out, ran, rfl, cost⟩, done⟩

theorem terminates (b : ℕ) (ord : p.Ordered n 0) : (run machine n b p).isSome := by
  obtain ⟨ans, ok, _⟩ := measured machine ord Unit
    ((machine _).bounded (p.wiring n b) (input b (p.jobs n)).get Empty)
  exact Option.isSome_iff_exists.mpr ⟨ans, ok⟩

variable {machine} {Δ : List (Mono Base X)} {a : Mono Base X} {e : Expr}

theorem concludes (ord : p.Ordered n 0) (done : run machine n b p = some ans)
    (Base : Type u) (X : Type v) : Concludes (p.jobs n) Base X b (p.lastIndex n) ans.verdict := by
  obtain ⟨out, ran, rfl⟩ := Option.map_eq_some_iff.mp done
  simpa only [Plan.wiring, network_last] using! (p.finished ord ran Base X).1

theorem iff (eq : plan Δ.length e = some p) (done : run machine Δ.length b p = some ans)
    (space : ans.verdict ≠ .exhausted) :
    ans.verdict.Admits (Region.curry Δ a) ↔ Typing (Δ.map Scheme.mono) e a := by
  exact (concludes (plan_ordered eq) done Base X).iff eq rfl space

end Batch

end Cslib.LambdaCalculus.HindleyMilner
