/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Controller
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Time, work and space of a whole batch

Write `N` for the number of rows including the instance slots, `R` for
dependency levels at the root, and `D` for the maximum depth bound on the
joint solves. Both variants take `O(1 + R (D+1) log²(N+2))` steps. Work
is bounded by the number of processors times span. The live store includes
the input, scheduler, reduction scratch, compiler, solver, index and local
registers of the same execution. None of the space is multiplied by `R`.
These bounds start with the encoded table and end at the shared graph.
Generating or storing the program and expanding
the answer into a tree are outside the execution.

## Main results

* `Kernel.batch_estimate` bounds the composed program.
* `Kernel.minCrcw_batch_cost` and `Kernel.crew_batch_cost` specialize these bounds.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph

namespace Kernel

variable {rule : WriteRule} {n m d r : ℕ} (k : Kernel rule n)

/-- A certified running time with a constant setup and one charge per level. -/
@[expose] def batchTime (n d r a : ℕ) :=
  11 + r * ((d + 1) * (a * Nat.clog 2 (n + 2) ^ 2))

/-- Local store per row, reused between the solver, scatter and controller. -/
@[expose] def spaceFactor := max k.solver.spaceFactor (max k.scatterSpace 32)

/-- All bounds concern the given kernel and the same result. -/
structure BatchCost (d r time lanes words bits : ℕ) (used : Usage) : Prop where
  /-- Parallel time. -/
  span : used.time ≤ batchTime n d r time
  /-- Work on all active lanes, including control operations. -/
  work : used.work ≤ lanes * (n + 1) * batchTime n d r time
  /-- Processor count. -/
  processors : k.workers ≤ lanes * (n + 1)
  /-- Shared and local memory. -/
  space : used.liveWords ≤ words * (n + 1)
  /-- The shared memory and the local store budget also fit together. -/
  allocation : k.memory + k.spaceFactor * (n + 1) ≤ words * (n + 1)
  /-- Bits per word. -/
  width : k.width ≤ bits

/-- Per-wave time coefficient after absorbing the single logarithm for marking. -/
@[expose] def spanFactor := k.solver.spanFactor + (k.scatterTime + 120)

private theorem pass_time (m d : ℕ) :
    3 + (k.passLimit m d).time ≤
      (d + 1) * ((k.spanFactor + 1200) * Nat.clog 2 (n + 2) ^ 2) := by
  have solve := (k.solver.bounds d).1
  have index := (k.bounds.estimate (le_refl d)).1
  have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
  have small := Nat.clog_mono_right 2 (show n ≤ n + 2 by omega)
  have large := input_log_bound (n := n) (slots := 3 * n) (by omega)
  have sq : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (n + 2) ^ 2 :=
    Nat.le_self_pow (by decide) _
  have search := index.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq))
  have extra := Nat.le_mul_of_pos_left (1200 * Nat.clog 2 (n + 2) ^ 2) (show 0 < d + 1 by omega)
  dsimp only [ClosedSolver.layout, passLimit, decisionLimit, publishLimit,
    refreshLimit, Wiring.tickLimit, Usage.thenDo, reduceFlagsLimit, spanFactor]
  rw [Nat.add_mul _ 1200, Nat.add_mul k.solver.spanFactor, Nat.mul_add, Nat.mul_add]
  omega

private theorem batch_space (jobs : m ≤ n) :
    (k.batchLimit m d r).liveWords ≤ k.memory + k.spaceFactor * (n + 1) := by
  have solve := (k.solver.bounds d).2
  have index := (k.bounds.estimate (le_refl d)).2
  have flags := Nat.two_pow_clog_two_le (3 * n)
  have solver := Nat.mul_le_mul_right (n + 1)
    (le_max_left k.solver.spaceFactor (max k.scatterSpace 32))
  have scatter := Nat.mul_le_mul_right (n + 1)
    ((max_le_max_left k.scatterSpace (by decide : 18 ≤ 32)).trans
      (le_max_right k.solver.spaceFactor _))
  have controller := Nat.mul_le_mul_right (n + 1)
    ((le_max_right k.scatterSpace 32).trans (le_max_right k.solver.spaceFactor _))
  simp only [ClosedSolver.layout, batchLimit, startLimit, Usage.loopLimit, passLimit,
    decisionLimit, publishLimit, refreshLimit, Wiring.tickLimit, Usage.thenDo, reduceFlagsLimit,
    show max 4 1 = 4 by decide, max_le_iff]
  unfold spaceFactor
  omega

theorem batch_estimate {b a lanes words bits : ℕ} {net : Wiring m n b}
    {mem : Memory k.memory k.width} {out : Result k.memory k.width}
    (run : (k.batch net).run rule mem = some out)
    (cost : out.usage ≤ k.batchLimit m d r)
    (time : k.spanFactor + 1200 ≤ a) (workers : k.workers ≤ lanes * (n + 1))
    (space : k.memory + k.spaceFactor * (n + 1) ≤ words * (n + 1))
    (width : k.width ≤ bits) : k.BatchCost d r a lanes words bits out.usage := by
  have per := (k.pass_time m d).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (Nat.clog 2 (n + 2) ^ 2) time))
  have total : out.usage.time ≤ batchTime n d r a := by
    refine cost.1.trans ?_
    have := Nat.mul_le_mul_left r per
    dsimp only [batchTime, batchLimit, startLimit, Usage.thenDo, Usage.loopLimit]
    omega
  have work := (Program.work_bounds run).2
  have cap := k.capacity_solver
  rw [max_eq_right (show 1 ≤ k.workers by omega)] at work
  exact ⟨total, work.trans (Nat.mul_le_mul workers total), workers,
    cost.2.2.trans ((k.batch_space net.jobs_le).trans space), space, width⟩

variable {b : ℕ} {net : Wiring m n b}

theorem minCrcw_batch_cost {mem : Memory (minCrcw n).memory (minCrcw n).width}
    {out : Result (minCrcw n).memory (minCrcw n).width}
    (run : ((minCrcw n).batch net).run .minCrcw mem = some out)
    (cost : out.usage ≤ (minCrcw n).batchLimit m d r) :
    (minCrcw n).BatchCost d r 2989 16 145 (7 + Nat.clog 2 (n + 1)) out.usage := by
  apply (minCrcw n).batch_estimate run cost <;>
    simp only [minCrcw, spanFactor, spaceFactor, minCrcwSolver,
      show max 60 (max 18 32) = 60 by decide] <;> omega

theorem crew_batch_cost {mem : Memory (crew n).memory (crew n).width}
    {out : Result (crew n).memory (crew n).width}
    (run : ((crew n).batch net).run .crew mem = some out)
    (cost : out.usage ≤ (crew n).batchLimit m d r) :
    (crew n).BatchCost d r 302760 252 2400 (9 + 3 * Nat.clog 2 (n + 1)) out.usage := by
  apply (crew n).batch_estimate run cost _ (crew_workers n) <;>
    simp only [crew, spanFactor, spaceFactor, crewSolver,
      show max 1792 (max 2016 32) = 2016 by decide] <;> omega

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
