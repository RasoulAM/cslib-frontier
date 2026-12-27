/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Controller

/-!
# The HM loop invariant

While running, memory represents a snapshot and the associated pending
bits. The proof counts down the remaining dependency levels. At a stop,
the words in memory already certify one of the three semantic outcomes.

## Main results

* `Kernel.beginBatch_spec` starts the loop at the blank snapshot.
* `Kernel.halt_spec` sets the stop bit without disturbing the answer.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow RoundTable

namespace Kernel

universe u v

variable {rule : WriteRule} {n b : ℕ} {rs : List Region} (k : Kernel rule n)
  (net : Wiring rs.length n b) (input : Fin n → ScopedRow n)

/-- Memories at loop boundaries, starting after initialization. A stopped
computation has no further successors. -/
inductive Reaches (k : Kernel rule n) (net : Wiring rs.length n b) (input : Fin n → ScopedRow n) :
    Memory k.memory k.width → Prop
  /-- First test of the control word. -/
  | first {out} : (k.beginBatch net).run rule (k.start net input) = some out →
      Reaches k net input out.memory
  /-- A full pass from a running state. -/
  | next {mem out} : Reaches k net input mem → (mem (k.control net)).val ≠ 0 →
      (k.pass net).run rule mem = some out → Reaches k net input out.memory

/-- A solve submitted at a running loop boundary. The scan computes the
next readiness bits without changing the equations given to the solver. -/
@[expose] def Submitted (rows : Fin n → ScopedRow n) (mid : Memory k.memory k.width) : Prop :=
  ∃ mem scan out, k.Reaches net input mem ∧ (mem (k.control net)).val ≠ 0 ∧
    (net.tick (P := k.workers) (k.flags net) k.scan k.work).run rule mem = some scan ∧
    k.solver.layout.compiler.Encodes scan.memory rows ∧
    (k.solver.program.widen k.fits).run rule scan.memory = some out ∧ out.memory = mid

/-- The solver invocation that supplied the final graph. Its input, depth
and output are retained together so that readback and cost refer to the
same invocation. -/
structure FinalPass (k : Kernel rule n) (net : Wiring rs.length n b)
    (input : Fin n → ScopedRow n) (Base : Type u) (mem : Memory k.memory k.width) where
  /-- Number of completed updates before this solve. -/
  round : ℕ
  /-- Instance slots at entry to the solver. -/
  table : ℕ → Slot b
  /-- Memory immediately after solving. -/
  mid : Memory k.memory k.width
  /-- Number of peeling waves in this call. -/
  waves : ℕ
  /-- Earlier passes solved valid batches and copied the demanded outputs. -/
  snapshot : Snapshot rs Base round table
  /-- The root job has received its final inputs. -/
  ready : Schedule.time rs net.last ≤ round + 1
  /-- The final table solves the constraints at this snapshot. -/
  solved : InferenceResult k.solver.layout Base (net.rows input table) mid waves
  /-- The solver accepted. -/
  accepts : k.solver.layout.Accepts mid
  /-- The machine actually submitted this table. -/
  submitted : k.Submitted net input (net.rows input table) mid
  /-- Only the stop bit can change after the solve. -/
  frame : Modifies {k.control net} mid mem

/-- A conclusive success leaves the entire joint answer in memory.
Only the control word changes between this solve and the final state. -/
@[expose] def Finished (Base : Type u) (X : Type v) (mem : Memory k.memory k.width) : Prop :=
  Concludes rs Base X b net.last (k.verdict net mem) ∧
    ∀ s, k.verdict net mem = .complete s → Nonempty (k.FinalPass net input Base mem)

/-- The counter is a proof parameter. Only the pending bits and control word
are stored by the scheduler. -/
@[expose] def LoopState (Base : Type u) (X : Type v) (left : ℕ)
    (mem : Memory k.memory k.width) : Prop :=
  ((mem (k.control net)).val = 0 ∧
    k.Finished net input Base X mem) ∨
  ((mem (k.control net)).val = 1 ∧ ∃ t table,
    t + left = Schedule.time rs net.last ∧ t < Schedule.time rs net.last ∧
    Snapshot rs Base t table ∧ Wiring.Pending rs t (k.flags net) mem ∧
    k.solver.layout.compiler.Encodes mem (net.rows input table))

theorem beginBatch_spec (Base : Type u) (X : Type v) :
    (k.beginBatch net).FramedSpec rule (k.start net input) Set.univ
      (startLimit rs.length k.memory)
      (k.LoopState net input Base X (Schedule.time rs net.last)) := by
  have lanes := k.capacity_solver
  have pos := net.positive
  have size := net.jobs_le
  have width := k.solver.width
  have fit := k.prefix_fits.trans width
  have one : WordRAM.Fits k.width 1 := by change 1 < _; omega
  have rows : k.solver.layout.compiler.Encodes (k.start net input)
      (net.rows input (fun _ => Slot.blank b)) :=
    k.solver.layout.compiler.encodes_input _ _ width
  have setup := (k.flags net).write_spec (show rs.length ≤ k.workers by omega)
    (fun _ => Fin.val_lt_of_le _ width)
    (fun _ => Evaluates.literal (k.start net input) one) rule
  refine setup.withFrame.seqWithin (Set.subset_univ _) ?_
  rintro mid ⟨frame, flagsSet⟩
  have set := storeWord_spec (show 1 ≤ k.workers by omega) (k.control net) 1 mid
    (Fin.val_lt_of_le _ width) one rule
  refine set.withFrame.mono (Set.subset_univ _) le_rfl ?_
  rintro out ⟨write, first⟩
  have early (j : Fin rs.length) := Schedule.positive (List.getElem?_eq_getElem j.isLt)
  refine .inr ⟨first, 0, _, Nat.zero_add _, early net.last, .initial, ?_, ?_⟩
  · intro j
    have diff : (k.flags net).cell j ≠ k.control net :=
      fun eq => k.not_flag net ⟨j, eq⟩
    rw [write (show (k.flags net).cell j ∈ ({k.control net} : Set _)ᶜ from diff), flagsSet]
    simp [early j]
  · refine encodes_of_eqOn ?_ rows
    exact (write.eqOn (Set.disjoint_singleton_left.mpr (k.fields_control net))).trans
      (frame.eqOn (k.fields_flags net).symm)

/-- Neither the compiler input nor scheduler storage contains a label
or constructor field needed to interpret the answer. -/
theorem output_lower {a : Fin k.memory}
    (h : a ∈ k.solver.layout.finish.peel.binary.descriptorCells ∪
      Set.range k.solver.layout.finish.round.graph.components.labels.cell) :
    9 * n ≤ a.val := by
  simp only [BinaryPeelingLayout.descriptorCells, Set.mem_union, Block.mem_range_cell] at h
  dsimp only [ClosedSolver.layout, workspace,
    TermRewriting.RankedTermGraph.Parallel.FinishLayout.peel, PeelControllerLayout.binary,
    BinaryPeelingLayout.contiguous, ChildRequests.Layout.components] at h
  have nonneg := Nat.zero_le (2 ^ scratchExponent n)
  omega

theorem control_safe (p : Fin (2 * n)) :
    k.control net ∉ (k.source p).cells := by
  intro h
  have le : 9 * n ≤ 8 * n := k.output_lower
    (a := k.control net) (h.imp_right fun eq => ⟨port p, Eq.symm eq⟩)
  have pos := net.positive
  omega

variable {k net input} {Base : Type u} {X : Type v} {mem out : Memory k.memory k.width}

private theorem halt_preserves (frame : Modifies {k.control net} mem out) :
    k.verdict net out = k.verdict net mem ∧
      output k.solver.layout out = output k.solver.layout mem := by
  have flag : k.solver.layout.finish.peel.flagRoot ≠ k.control net := by
    intro h
    have val : 7 * (3 * n) + 6 * (2 * n) + 0 = 8 * n := congrArg Fin.val h
    have := net.positive
    omega
  have ready : (k.flags net).cell net.last ≠ k.control net :=
    fun eq => k.not_flag net ⟨_, eq⟩
  have same : output k.solver.layout out = output k.solver.layout mem :=
    funext fun p => output_eq_of_eqOn (frame flag)
      (frame.eqOn (Set.disjoint_singleton_left.mpr (k.control_safe net p)))
  have bit : out ((k.flags net).cell net.last) = mem ((k.flags net).cell net.last) := frame ready
  exact ⟨by simp only [verdict, same, bit], same⟩

theorem FinalPass.outputs (last : k.FinalPass net input Base mem) :
    output k.solver.layout mem = output k.solver.layout last.mid :=
  (halt_preserves last.frame).2

theorem halt_spec {left : ℕ} {cost : Usage}
    (le : refreshLimit n k.memory ≤ cost)
    (reason : k.Finished net input Base X mem) :
    (k.halt net).FramedSpec rule mem Set.univ cost (k.LoopState net input Base X left) := by
  have lanes := k.capacity_solver
  have stop := storeWord_spec (show 1 ≤ k.workers by omega) (k.control net) 0 mem
    (Fin.val_lt_of_le _ k.solver.width) (WordRAM.fits_zero _) rule
  refine stop.withFrame.mono (Set.subset_univ _) ((k.halt_le net.positive).trans le) ?_
  rintro out ⟨frame, zero⟩
  have v := (halt_preserves frame).1
  refine .inl ⟨zero, ?_⟩
  rw [Finished, v]
  refine ⟨reason.1, fun s done => ?_⟩
  obtain ⟨last⟩ := reason.2 s done
  exact ⟨{ last with frame := last.frame.trans frame }⟩

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
