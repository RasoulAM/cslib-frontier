/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.LoopState
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Decision

/-!
# Termination and correctness of the synchronous machine

Neither a clock for the dependency graph nor a depth for any intermediate
type is given to the machine. The proofs use them to estimate cost. Each
pass which continues uses one dependency level, and even an unsuccessful
pass is charged to the same bound.

## Main results

* `Kernel.Bounded` only constrains joint solves actually reached by the machine.
  Three times the row count always suffices.
* `Kernel.batch_spec` proves termination of the PRAM execution and certifies
  its verdict, with a cost for the whole loop.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow RoundTable

universe u v

variable {rule : WriteRule} {n b d : ℕ} {rs : List Region} {k : Kernel rule n}
  {net : Wiring rs.length n b} {input : Fin n → ScopedRow n}
  {Base : Type u} {X : Type v} {mem : Memory k.memory k.width}

namespace Kernel

/-- A common depth bound for the concrete tables submitted to the solver.
A terminating failure must be included. -/
@[expose] def Bounded (k : Kernel rule n) (net : Wiring rs.length n b)
    (input : Fin n → ScopedRow n) (Base : Type u) (d : ℕ) : Prop :=
  ∀ {mem rows}, k.Reaches net input mem → (mem (k.control net)).val ≠ 0 →
    k.solver.layout.compiler.Encodes mem rows →
      3 * n ≤ d ∨ ∃ h : WellFounded (quotient Base rows).Child,
        ∀ q, (quotient Base rows).height h q ≤ d

theorem bounded (k : Kernel rule n) (net : Wiring rs.length n b)
    (input : Fin n → ScopedRow n) (Base : Type u) : k.Bounded net input Base (3 * n) :=
  fun _ _ _ => Or.inl le_rfl

private def AtTest (k : Kernel rule n) (net : Wiring rs.length n b) (input : Fin n → ScopedRow n)
    (Base : Type u) (X : Type v) (left : ℕ) (mem : Memory k.memory k.width) : Prop :=
  k.Reaches net input mem ∧ k.LoopState net input Base X left mem

variable (ord : Plan.Each (Region.Scoped 0) 0 rs) (wiring : Wiring.Realizes rs net input)
  (bound : k.Bounded net input Base d)

include ord wiring bound in
private theorem pass_spec {left : ℕ} (state : k.AtTest net input Base X (left + 1) mem)
    (running : (mem (k.control net)).val ≠ 0) :
    (k.pass net).FramedSpec rule mem Set.univ (k.passLimit rs.length d)
      (k.AtTest net input Base X left) := by
  obtain ⟨reached, st⟩ := state
  rcases st with ⟨stop, _⟩ | ⟨onBit, t, table, count, early, snap, bits, code⟩
  · exact (running stop).elim
  have cap := k.capacity_solver
  have tick := Wiring.tick_spec ord wiring (show n ≤ k.workers by omega)
    k.solver.width k.scan_work bits rule
  obtain ⟨scan, tickRun, write, tickCost, ready⟩ := tick
  have keep := k.tick_frame net write
  have rows := encodes_of_eqOn (keep.mono Set.subset_union_left) code
  have depth := bound reached running code
  obtain ⟨out, run, frame, cost, waves, res⟩ :=
    (k.solver.layout.binary_spec k.solver.kernels k.solver.capacity
      ((workspace_linear n).2.trans k.solver.capacity) _ rows k.solver.width Base depth).widen
        k.fits
  have level : waves ≤ d + 1 := by
    rcases depth with size | ⟨h, heights⟩
    · exact res.waveBound.trans (size.trans (Nat.le_succ d))
    · exact res.waves_le_height h heights
  have eq := k.solver.caller_frame k.scratch_safe frame
  have bit : (out.memory (k.control net)).val = 1 := by
    rw [eq (k.reserved_control net), keep (.inr rfl), onBit]
  obtain ⟨last, done, _, nextCost, result⟩ :=
    decideNext_spec wiring snap count bit (pending_of_eqOn eq ready)
      (encodes_of_eqOn (eq.mono k.reserved_fields) rows) res level
      ⟨mem, scan, out, reached, running, tickRun, rows, run, rfl⟩
  have passRun := Program.run_seq tickRun (Program.run_seq run done)
  exact ⟨_, passRun, fun _ h => (h trivial).elim,
    Usage.thenDo_mono tickCost (Usage.thenDo_mono cost nextCost),
    reached.next running passRun, result⟩

include ord wiring bound in
theorem batch_spec (X : Type v) :
    (k.batch net).FramedSpec rule (k.start net input) Set.univ
      (k.batchLimit rs.length d (Schedule.time rs net.last))
      (k.Finished net input Base X) := by
  have setup : (k.beginBatch net).FramedSpec rule (k.start net input) Set.univ
      (startLimit rs.length k.memory)
      (k.AtTest net input Base X (Schedule.time rs net.last)) := by
    obtain ⟨out, ran, frame, used, init⟩ := k.beginBatch_spec net input Base X
    exact ⟨_, ran, frame, used, .first ran, init⟩
  refine setup.seqWithin Set.Subset.rfl ?_
  intro mid initial
  have le := (Schedule.bounded (rs := rs)).trans net.last.isLt
  refine (Program.FramedSpec.whileRead (k.control net) (Fin.val_lt_of_le _ k.solver.width)
    (Invariant := k.AtTest net input Base X) (p := k.pass net) (rule := rule)
    (left := Set.univ) (body := k.passLimit rs.length d) ?_
    (fun _ _ h onBit => pass_spec ord wiring bound h onBit) le initial).map ?_
  · rintro m ⟨_, ⟨stop, _⟩ | ⟨_, t, _, eq, early, _⟩⟩
    · exact stop
    · omega
  · rintro out ⟨_, ⟨_, ⟨_, reason⟩ | ⟨one, _⟩⟩, zero⟩
    · exact reason
    · omega

include ord wiring in
/-- Every loop boundary has a witnessed invariant. This uses the universal
row bound, so reasoning about reachable depths is non-circular. -/
private theorem Reaches.state (reached : k.Reaches net input mem) (Base : Type u) (X : Type v) :
    ∃ left, k.LoopState net input Base X left mem := by
  induction reached with
  | first ran =>
    obtain ⟨_, ok, _, _, initial⟩ := k.beginBatch_spec net input Base X
    obtain rfl := Option.some.inj (ok.symm.trans ran)
    exact ⟨_, initial⟩
  | next reached active ran ih =>
    obtain ⟨left, state⟩ := ih
    cases left with
    | zero =>
      rcases state with ⟨off, _⟩ | ⟨_, t, _, count, early, _⟩
      · exact (active off).elim
      · omega
    | succ _ =>
      obtain ⟨_, ok, _, _, _, next⟩ := pass_spec ord wiring (k.bounded net input Base)
        ⟨reached, state⟩ active
      obtain rfl := Option.some.inj (ok.symm.trans ran)
      exact ⟨_, next⟩

include ord wiring in
theorem Reaches.snapshot (reached : k.Reaches net input mem)
    (running : (mem (k.control net)).val ≠ 0) (Base : Type u) :
    ∃ t table, Snapshot rs Base t table ∧
      k.solver.layout.compiler.Encodes mem (net.rows input table) := by
  obtain ⟨_, ⟨off, _⟩ | ⟨_, t, table, _, _, snap, _, code⟩⟩ :=
    reached.state ord wiring Base Unit
  · exact (running off).elim
  exact ⟨t, table, snap, code⟩

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
