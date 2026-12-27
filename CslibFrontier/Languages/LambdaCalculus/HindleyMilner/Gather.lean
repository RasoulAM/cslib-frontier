/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.LoopState

/-!
# Gathering class labels in one PRAM stage

A finite list of requested ports is part of the static layout. After
inference each processor reads its requested label and writes a distinct
word in the former input area. Multiple ports can denote the same class.
The descriptors remain in place.

## Main results

* `Kernel.gather_spec` bounds the charge and identifies the stored labels.
* `Kernel.Finished.labels_lt` rules out invalid labels on a successful run.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow RoundTable

namespace Kernel

variable {rule : WriteRule} {n m b : ℕ} {rs : List Region} (k : Kernel rule n)
  (size : m ≤ 2 * n)

/-- Reuse the first `m` words of the compiler input. -/
@[expose] def destination : Block m k.memory :=
  ⟨0, by have := k.prefix_fits; omega⟩

/-- One read and one exclusive write per requested source position. -/
@[expose] def gather (port : Fin m → Fin (2 * n)) : Program k.workers :=
  .stage ((k.destination size).write fun i => .readAt (k.source (port i)).root)

/-- Time, work and space for the final transfer. -/
@[expose] def gatherLimit (m M : ℕ) : Usage := ⟨5, 1 + 4 * m, M + 2 * m⟩

theorem gather_spec (port : Fin m → Fin (2 * n)) (mem : Memory k.memory k.width) :
    (k.gather size port).FramedSpec rule mem (Set.range (k.destination size).cell)
      (gatherLimit m k.memory) (fun out =>
        k.solver.layout.finish.peel.binary.children out =
          k.solver.layout.finish.peel.binary.children mem ∧
        ∀ i, out ((k.destination size).cell i) = mem (k.source (port i)).root) := by
  have cap := k.capacity_solver
  have eval (i : Fin m) := Evaluates.readAt mem (k.source (port i)).root
    (Fin.val_lt_of_le _ k.solver.width)
  have stage := (k.destination size).write_spec (show m ≤ k.workers by omega)
    (fun _ => Fin.val_lt_of_le _ k.solver.width) eval rule
  rw [gatherLimit, Nat.mul_comm 4 m, Nat.mul_comm 2 m]
  refine stage.withFrame.map ?_
  rintro out ⟨frame, copied⟩
  refine ⟨?_, fun i => Subtype.ext (copied i)⟩
  apply BinaryPeelingLayout.children_eq_of_eqOn
  intro a h
  have le := k.output_lower (a := a) (.inl h)
  apply frame
  simp only [Set.mem_compl_iff, Block.mem_range_cell, destination]
  omega

variable {k} {net : Wiring rs.length n b} {input : Fin n → ScopedRow n}
  {mem : Memory k.memory k.width} {Base X : Type*} {g : Signature}

theorem Finished.labels_lt (finish : k.Finished net input Base X mem)
    (done : k.verdict net mem = .complete g) (p : Fin (2 * n)) :
    (mem (k.source p).root).val < 3 * n := by
  obtain ⟨last⟩ := finish.2 g done
  have wf := TermRewriting.RankedTermGraph.wellFounded_child (last.solved.accepts.mp last.accepts)
  obtain ⟨labels, _, _, reads, _, _⟩ := last.solved.readback_matches_principalTypes wf
  have safe : (k.source p).root ≠ k.control net :=
    fun eq => k.control_safe net p (.inr eq.symm)
  rw [last.frame safe, source, reads.1]
  exact (labels _).isLt

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
