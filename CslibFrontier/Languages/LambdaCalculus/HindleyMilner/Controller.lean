/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchStorage
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Capacity
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Snapshot
public import CslibFrontier.Computability.PRAM.BlockWrite
public import CslibFrontier.Computability.PRAM.Control
public import CslibFrontier.Computability.PRAM.ProcessorCount

/-!
# Control of a synchronous HM batch

A single program, fixed by the wiring, starts from the blank-slot input.
A pass computes new readiness bits and solves all the jobs. Failure or
readiness of the root stops the loop. Only the intermediate successes
need the compact index and a slot-capacity check. The input contains no
solution types, readiness bits or dependency depth.

## Main definitions

* `Kernel.batch` runs the controller and its solver.
* `Kernel.verdict` reads the two status words and returns the graph on success.
* `Kernel.batchLimit` includes initialization, guards and every operation
  in a bounded number of passes.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow

namespace Kernel

variable {rule : WriteRule} {m n b : ℕ} (k : Kernel rule n) (net : Wiring m n b)

/-- Start with the unconstrained signature in every instance slot. -/
@[expose] def start (input : Fin n → ScopedRow n) : Memory k.memory k.width :=
  k.solver.layout.compiler.input (net.rows input (fun _ => Slot.blank b)) ⟨0, Nat.two_pow_pos _⟩

/-- All jobs are pending before the first pass. -/
@[expose] def beginBatch : Program k.workers :=
  (Program.stage ((k.flags net).write fun _ => .literal 1)).seq (storeWord (k.control net) 1)

/-- A shared stop instruction. The reason remains in the solver and scheduler flags. -/
@[expose] def halt : Program k.workers := storeWord (k.control net) 0

/-- Mark from all jobs' roots and publish fresh copies if they fit. -/
@[expose] def publish : Program k.workers :=
  (k.indexAll net.toDirectory).seq <|
    (k.check net).seq <| .branch (.readAt k.marking.flag) (k.halt net) (k.refresh net)

/-- Reject on solver failure. On success continue only while the root is pending. -/
@[expose] def decideNext : Program k.workers :=
  .branch (.readAt k.solver.layout.finish.peel.flagRoot) (k.halt net)
    (.branch (.readAt ((k.flags net).cell net.last)) (k.publish net) (k.halt net))

/-- One simultaneous update, with the next readiness bits computed before the solve. -/
@[expose] def pass : Program k.workers :=
  (net.tick (k.flags net) k.scan k.work).seq <|
    (k.solver.program.widen k.fits).seq (k.decideNext net)

/-- Number of jobs is a safe fuel bound. The program itself tests the control word. -/
@[expose] def batch : Program k.workers :=
  (k.beginBatch net).seq ((k.pass net).whileWithin m (.readAt (k.control net)))

/-- Read the result directly at the designated port of the final graph. -/
@[expose] def verdict (mem : Memory k.memory k.width) : Verdict :=
  match output k.solver.layout mem (net.entry net.last) with
  | none => .rejected
  | some s => if (mem ((k.flags net).cell net.last)).val = 0 then .complete s else .exhausted

/-- Cost of initializing all pending bits and the control word. -/
@[expose] def startLimit (m M : ℕ) : Usage :=
  (⟨4, 1 + m * 3, M + m * 2⟩ : Usage).thenDo ⟨4, 4, M + 2⟩

/-- Allow the reduction and copy even on a path that stops early. -/
@[expose] def publishLimit (d : ℕ) : Usage :=
  (Marking.Layout.limit (3 * n) k.memory d k.backend.limit).thenDo <|
    (reduceFlagsLimit k.memory (Nat.clog 2 (3 * n)) 13 4).thenDo <|
      (⟨3, 3, k.memory + 1⟩ : Usage).thenDo (refreshLimit n k.memory)

/-- Two status tests followed, at most, by publication. -/
@[expose] def decisionLimit (d : ℕ) : Usage :=
  let test : Usage := ⟨3, 3, k.memory + 1⟩
  test.thenDo (test.thenDo (k.publishLimit d))

/-- Composition of all per-pass bounds. -/
@[expose] def passLimit (m d : ℕ) : Usage :=
  (Wiring.tickLimit m n k.memory).thenDo <|
    (k.solver.layout.limit k.solver.kernels d (d + 1)).thenDo (k.decisionLimit d)

/-- The time parameter counts actual dependency levels, independently of the fuel. -/
@[expose] def batchLimit (m d rounds : ℕ) : Usage :=
  (startLimit m k.memory).thenDo <|
    (⟨3, 3, k.memory + 1⟩ : Usage).loopLimit (k.passLimit m d) rounds

theorem index_le {d h : ℕ} (le : h ≤ d) :
    Marking.Layout.limit (3 * n) k.memory h k.backend.limit ≤
      Marking.Layout.limit (3 * n) k.memory d k.backend.limit :=
  Usage.thenDo_mono (Usage.thenDo_mono le_rfl (Usage.thenDo_mono le_rfl
    (Usage.thenDo_mono (Usage.loopLimit_mono le_rfl le_rfl (Nat.succ_le_succ le)) le_rfl))) le_rfl

theorem halt_le (hn : 0 < n) :
    (⟨4, 4, k.memory + 2⟩ : Usage) ≤ refreshLimit n k.memory := by
  simp only [Usage.le_iff, refreshLimit]
  omega

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
