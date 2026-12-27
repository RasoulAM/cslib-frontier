/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Readiness
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Refresh

/-!
# Persistent memory for a batch of HM jobs

The equation compiler reads three words per row. The readiness scan
reuses two columns of its four-word output. Each job has one persistent
bit in the gap between those columns and the solver graph. One more
word controls iteration.

## Main results

* `Kernel.index_frame` shows that indexing preserves the input and flags.
* `Kernel.tick_frame` permits solving the same rows after a readiness scan.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow

namespace Kernel

variable {rule : WriteRule} {m n b : ℕ} (k : Kernel rule n) (net : Wiring m n b)

theorem prefix_fits : 9 * n ≤ k.memory :=
  (le_tableBase n).trans ((Nat.le_add_right _ _).trans k.solver.fit)

/-- First scratch column for the readiness scan. -/
@[expose] def scan : Block n k.memory := ⟨3 * n, by have := k.prefix_fits; omega⟩

/-- Second scratch column for the readiness scan. -/
@[expose] def work : Block n k.memory := ⟨4 * n, by have := k.prefix_fits; omega⟩

theorem scan_work : Disjoint (Set.range k.scan.cell) (Set.range k.work.cell) :=
  Block.cells_disjoint_of_before (by simp only [scan, work]; omega)

/-- A nonzero bit means a dependency may still be unresolved. -/
@[expose] def flags : Block m k.memory :=
  ⟨7 * n, by have := k.prefix_fits; have := net.jobs_le; omega⟩

/-- The loop continues as long as this word is nonzero. -/
@[expose] def control : Fin k.memory :=
  ⟨8 * n, by have := net.positive; have := k.prefix_fits; omega⟩

/-- The control word is separate from the readiness bits. -/
theorem not_flag : k.control net ∉ Set.range (k.flags net).cell := by
  rw [Block.mem_range_cell]
  simp only [control, flags]
  have := net.jobs_le
  omega

theorem fields_flags :
    Disjoint (Set.range k.fields.cell) (Set.range (k.flags net).cell) :=
  Block.cells_disjoint_of_before (by simp only [fields, flags]; omega)

theorem fields_control : k.control net ∉ Set.range k.fields.cell := by
  rw [Block.mem_range_cell]
  simp only [fields, control]
  omega

theorem index_frame {mem out : Memory k.memory k.width}
    (frame : Modifies k.marking.cells mem out) :
    Set.EqOn out mem (callerCells n k.memory) := by
  apply frame.eqOn
  refine disjoint_callerCells fun a h => ?_
  rw [Marking.Layout.cells, Block.mem_range_cell] at h
  exact (le_tableBase n).trans ((Nat.le_add_right _ _).trans
    (show workspaceWords n ≤ a.val from h.1))

theorem tick_frame {mem out : Memory k.memory k.width}
    (frame : Modifies (Set.range k.scan.cell ∪ Set.range k.work.cell ∪
      Set.range (k.flags net).cell) mem out) :
    Set.EqOn out mem (Set.range k.fields.cell ∪ {k.control net}) := by
  intro a ha
  apply frame
  simp only [Set.mem_union, Block.mem_range_cell, Set.mem_singleton_iff, Fin.ext_iff,
    Set.mem_compl_iff, fields, control, scan, work, flags] at ha ⊢
  have := net.jobs_le
  omega

theorem reserved_fields : Set.range k.fields.cell ⊆ callerCells n k.memory := by
  intro a ha
  rw [Block.mem_range_cell] at ha
  exact .inl (by simp only [fields] at ha; omega)

private theorem reserved_flag (j : Fin m) : (k.flags net).cell j ∈ callerCells n k.memory := by
  have := net.jobs_le
  right
  simp only [flags, Block.cell]
  omega

theorem reserved_control : k.control net ∈ callerCells n k.memory := by
  have := net.positive
  right
  simp only [control]
  omega

variable {k net}

theorem encodes_of_eqOn {mem out : Memory k.memory k.width} {rows : Fin n → ScopedRow n}
    (frame : Set.EqOn out mem (Set.range k.fields.cell))
    (code : k.solver.layout.compiler.Encodes mem rows) :
    k.solver.layout.compiler.Encodes out rows := by
  intro i j
  rw [← k.field_cell, frame (Set.mem_range_self _), k.field_cell]
  exact code i j

theorem pending_of_eqOn {rs : List Region} {net : Wiring rs.length n b} {t : ℕ}
    {mem out : Memory k.memory k.width} (frame : Set.EqOn out mem (callerCells n k.memory))
    (pending : Wiring.Pending rs t (k.flags net) mem) :
    Wiring.Pending rs t (k.flags net) out := by
  intro j
  rw [frame (k.reserved_flag net j)]
  exact pending j

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
