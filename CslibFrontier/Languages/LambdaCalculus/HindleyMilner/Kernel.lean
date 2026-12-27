/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.MarkResources
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelCREW
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelMinCRCW
import Mathlib.Tactic.Ring

/-!
# Machines for solving and indexing a table of jobs

The indexer starts after the solver's last permanent word. Its proposal
columns and sorter can reuse temporary storage. The solver runs on its
usual lanes with idle lanes added for the larger exclusive scatter.

## Main results

* `Kernel.minCrcw` and `Kernel.crew` supply the machines and their dimensions.
* `Kernel.keeps_output` shows that indexing leaves all solver outputs intact.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow PRAM.ComponentLabeling.MinimumScatter

/-- The fixed solver, its scatter backend for compaction and the resource
parameters for a table with `n` rows. -/
structure Kernel (rule : WriteRule) (n : ℕ) where
  /-- Shared words. -/
  memory : ℕ
  /-- Processors. -/
  workers : ℕ
  /-- Bits per word. -/
  width : ℕ
  /-- Number of processors used by the solver. -/
  lanes : ℕ
  /-- Supply the solver on a prefix of the processors. -/
  fits : lanes ≤ workers
  /-- The binary solver at these dimensions. -/
  solver : ClosedSolver rule n memory lanes width
  /-- Keep the compiler input and the gap before the graph free for callers. -/
  scratch_safe : Disjoint solver.kernels.scratch (callerCells n memory)
  /-- Sorting scratch beyond the proposals. -/
  extra : ℕ
  /-- Preserve the entire fixed solver workspace when indexing. -/
  capacity : workspaceWords n + Marking.words (3 * n) extra ≤ memory
  /-- Propagate marks using this minimum scatter. -/
  backend : (⟨workspaceWords n, capacity⟩ : Marking.Layout (3 * n) memory extra).Scatter
    rule workers width
  /-- Scatter time coefficient. -/
  scatterTime : ℕ
  /-- Scatter space coefficient. -/
  scatterSpace : ℕ
  /-- The bounds of this particular backend. -/
  bounds : Marking.Layout.Bounds n memory scatterTime scatterSpace backend.limit

namespace Kernel

variable {rule : WriteRule} {n : ℕ} (k : Kernel rule n)

/-- Layout used for indexing the live rows. -/
abbrev marking : Marking.Layout (3 * n) k.memory k.extra :=
  ⟨workspaceWords n, k.capacity⟩

/-- The solver leaves its tag, children and label at these addresses. -/
@[expose] def source (p : Fin (2 * n)) : Marking.Source (3 * n) k.memory :=
  ⟨k.solver.layout.finish.peel.binary, k.solver.layout.finish.round.graph.components.labels.cell
    (port p)⟩

theorem capacity_solver : 16 * (n + 1) ≤ k.workers :=
  k.solver.capacity.trans k.fits

/-- Minimum writes fit in the original solver's memory and worker count. -/
@[expose] def minCrcw (n : ℕ) : Kernel .minCrcw n where
  memory := 85 * (n + 1)
  workers := 16 * (n + 1)
  width := 7 + Nat.clog 2 (n + 1)
  lanes := 16 * (n + 1)
  fits := le_rfl
  solver := minCrcwSolver (crcwWorkspaceWords_le n) (crcwWidth n)
  scratch_safe := disjoint_callerCells fun _ h =>
    (le_tableBase n).trans (minCrcwSolver_scratch _ _ h)
  extra := 0
  capacity := (Marking.capacity n _).trans (by omega)
  backend := Marking.Layout.minCrcw _ (by omega)
  scatterTime := 13
  scatterSpace := 18
  bounds := Marking.Layout.bounds_minCrcw _ _

/-- One word width suffices for both the solver and the packed sort keys
of the exclusive scatter. -/
theorem crew_width (n : ℕ) :
    let w := 9 + 3 * Nat.clog 2 (n + 1)
    crewWordBound n (384 * (n + 1)) ≤ 2 ^ w ∧
    (proposalBound (3 * n) + 1) * Cole.padded (3 * n * 3) ≤ 2 ^ w := by
  have key : proposalBound (3 * n) + 1 ≤ 9 * (n + 1) ^ 2 := by
    unfold proposalBound
    ring_nf
    omega
  have packed := (Nat.mul_le_mul key (Marking.padded_le n)).trans
    (le_of_eq (show 9 * (n + 1) ^ 2 * (18 * (n + 1)) = 162 * (n + 1) ^ 3 by ring))
  have linear : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have padded := Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two (n + 1)) 3
  have original := crewWidth n
  dsimp only [crewWordBound] at original ⊢
  rw [Nat.add_comm 9, pow_add, Nat.mul_comm 3 (Nat.clog 2 (n + 1)), pow_mul] at original ⊢
  omega

/-- Share the sort workspace between the component solver and the larger
scatter used for marking. -/
@[expose] def crew (n : ℕ) : Kernel .crew n where
  memory := 384 * (n + 1)
  workers := max (crewWorkers n) (14 * Cole.padded (3 * n * 3))
  width := 9 + 3 * Nat.clog 2 (n + 1)
  lanes := crewWorkers n
  fits := le_max_left _ _
  solver := crewSolver ((crewWorkspaceWords_le n).trans (by omega)) (crew_width n).1
  scratch_safe := disjoint_callerCells fun _ h =>
    (le_tableBase n).trans (crewSolver_scratch _ _ h)
  extra := Cole.permutationWords (3 * n * 3)
  capacity := (Marking.capacity n _).trans (by
    rw [Cole.permutationWords_eq]
    have := Marking.padded_le n
    omega)
  backend := Marking.Layout.crew _
    (le_max_right _ _) (crew_width n).2
  scatterTime := 39096
  scatterSpace := 2016
  bounds := Marking.Layout.bounds_crew _ _ _

theorem crew_workers (n : ℕ) : (crew n).workers ≤ 252 * (n + 1) := by
  have sort := Marking.padded_le n
  have solve := crewWorkers_le n
  dsimp only [crew]
  omega

variable {k} {p : Fin (2 * n)} {mem : Memory k.memory k.width}

theorem safe (k : Kernel rule n) (p : Fin (2 * n)) :
    Disjoint k.marking.cells (k.source p).cells := by
  apply Set.disjoint_left.mpr
  intro a touched
  rw [Marking.Layout.cells, Block.mem_range_cell] at touched
  have low : workspaceWords n ≤ a.val := touched.1
  simp only [source, Marking.Source.cells, BinaryPeelingLayout.descriptorCells,
    Set.mem_union, Block.mem_range_cell,
    Set.mem_singleton_iff, Fin.ext_iff]
  dsimp only [ClosedSolver.layout, workspace,
    TermRewriting.RankedTermGraph.Parallel.FinishLayout.peel, PeelControllerLayout.binary,
    BinaryPeelingLayout.contiguous, ChildRequests.Layout.components,
    Block.cell]
  have nonneg := Nat.zero_le (2 ^ scratchExponent n)
  unfold workspaceWords tableBase at low
  omega

private theorem keeps_flag {m : Memory k.memory k.width} (frame : Modifies k.marking.cells mem m) :
    m k.solver.layout.finish.peel.flagRoot = mem k.solver.layout.finish.peel.flagRoot := by
  apply frame
  rw [Set.mem_compl_iff, Marking.Layout.cells, Block.mem_range_cell]
  intro h
  have low : workspaceWords n ≤ 7 * (3 * n) + 6 * (2 * n) + 0 := h.1
  have nonneg := Nat.zero_le (2 ^ scratchExponent n)
  unfold workspaceWords tableBase at low
  omega

/-- Reading a signature depends only on the acceptance bit, its root word,
and the descriptor columns. -/
theorem output_eq_of_eqOn {m : Memory k.memory k.width}
    (flag : m k.solver.layout.finish.peel.flagRoot = mem k.solver.layout.finish.peel.flagRoot)
    (same : Set.EqOn m mem (k.source p).cells) :
    output k.solver.layout m p = output k.solver.layout mem p := by
  have root : m (k.source p).root = mem (k.source p).root := same (.inr rfl)
  simp only [source] at root
  have desc := BinaryPeelingLayout.children_eq_of_eqOn
    (layout := k.solver.layout.finish.peel.binary) (same.mono Set.subset_union_left)
  simp only [output, InferenceLayout.Accepts, root, desc, flag]

theorem keeps_output {m : Memory k.memory k.width} (frame : Modifies k.marking.cells mem m) :
    output k.solver.layout m = output k.solver.layout mem :=
  funext fun q => output_eq_of_eqOn (keeps_flag frame) (frame.eqOn (k.safe q))

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
