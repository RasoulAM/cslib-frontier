/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Kernel
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Directory

/-!
# Publishing the results of all jobs from one solver run

Use the owner of each vertex to select a label word for the initial mask.
The joint graph has no edges between owners, so the resulting global scan
restricts to the local index of every job. The peeling count bounds all
the searches simultaneously.

## Main results

* `Kernel.indexAll_spec` verifies the two address maps for all jobs at once.
  One most general assignment still serves all the jobs.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph Marking

namespace Kernel

universe u

variable {rule : WriteRule} {m n waves : ℕ} {Base : Type u}
  (k : Kernel rule n) (d : Directory m n)

/-- The source for the result of one job. -/
@[expose] def sourceAt (j : Fin m) := k.source (d.entry j)

/-- Mark and compact the union of the graphs reachable from the job roots. -/
def indexAll : Program k.workers :=
  if m = 0 then .skip else
    k.marking.fromRoots k.solver.layout.finish.peel.binary
      (fun v => (k.sourceAt d (vertexOwner d.owner v)).root) k.backend

/-- One output for each job, viewed as a signature on the common columns. -/
abbrev view {m n : ℕ} (roots : Fin m → Fin n) (edges : Arrows n) (j : Fin m) :
    Signature :=
  ⟨n, roots j, edges⟩

/-- Facts available to every reader after a successful search. Both the
solution and the numbering agree on a single physical graph. -/
structure Indexed (Base : Type u) (mem : Memory k.memory k.width)
    (roots : Fin m → Fin (3 * n)) (edges : Arrows (3 * n))
    (keep : Fin (3 * n) → Bool) : Prop where
  /-- Every retained descriptor has an original address and a global rank. -/
  maps : k.marking.index.Maps keep mem
  /-- The shared descriptor equations have a most general solution. -/
  generic : ∃ τ : Fin (3 * n) → Mono Base (Fin (3 * n)), edges.Generic τ
  /-- The common table and all designated roots are still readable. -/
  reads : ∀ j, Source.Reads (view roots edges j) (k.sourceAt d j) mem
  /-- The two intervals for each job retain precisely its reachable descriptors. -/
  localMask : ∀ j, (d.segment j).Restricts keep (view roots edges j).mask.get
  /-- Output at the job's port matches the signature. -/
  result : ∀ j, output k.solver.layout mem (d.entry j) = some (view roots edges j)

variable {k d} {rows : Fin n → ScopedRow n} {mem : Memory k.memory k.width}
  (res : InferenceResult k.solver.layout Base rows mem waves)
  (accept : k.solver.layout.Accepts mem)
  {labels : Fin (3 * n) → Fin (3 * n)}
  (flat : k.solver.layout.finish.round.graph.components.ReadsFlatLabels mem labels)

private abbrev edgesAt (k : Kernel rule n) (mem : Memory k.memory k.width) :=
  k.solver.layout.finish.peel.binary.children mem

private abbrev startsAt (d : Directory m n) (labels : Fin (3 * n) → Fin (3 * n)) :=
  fun j => labels (port (d.entry j))

include res accept flat in
private theorem cover (d : Directory m n) (anchor : Fin m) :
    let s := view (startsAt d labels) (edgesAt k mem) anchor
    ∀ i, Marked s (fun v => v ∈ Set.range (startsAt d labels)) i →
      Wave s (fun v => v ∈ Set.range (startsAt d labels)) (waves - 1) i := by
  obtain ⟨τ, sol, small⟩ := output_small res accept
  rintro s i ⟨_, ⟨j, rfl⟩, reach⟩
  obtain ⟨g, eq, adm⟩ := (output_iff res (d.entry j) (τ (d.entry j))).mpr ⟨τ, sol, rfl⟩
  have same := Option.some.inj (eq.symm.trans (output_eq accept flat _))
  subst g
  exact ⟨_, ⟨j, rfl⟩, (Signature.layer_iff adm
    (show (τ (d.entry j)).arrowDepth ≤ waves - 1 by have := small (d.entry j); omega)).mpr reach⟩

include res flat in
private theorem seeds (part : RowPartition rows d.owner) (v : Fin (3 * n)) :
    (mem (k.sourceAt d (vertexOwner d.owner v)).root).val = v.val ↔
      v ∈ Set.range (startsAt d labels) := by
  have eq : (mem (k.sourceAt d (vertexOwner d.owner v)).root).val =
      (startsAt d labels (vertexOwner d.owner v)).val := flat.1 _
  rw [eq, Fin.val_eq_val]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨j, rfl⟩
  have inside := d.visible_owner part res j flat Signature.Reachable.root
  rw [show vertexOwner d.owner (startsAt d labels j) = j from inside]

include res flat in
private theorem restricts (part : RowPartition rows d.owner) (anchor : Fin m)
    {keep : Fin (3 * n) → Bool}
    (bits : ∀ i, keep i = true ↔ Marked (view (startsAt d labels) (edgesAt k mem) anchor)
      (fun v => v ∈ Set.range (startsAt d labels)) i) (j : Fin m) :
    (d.segment j).Restricts keep (view (startsAt d labels) (edgesAt k mem) j).mask.get := by
  intro i
  rw [Signature.mask_iff, d.contains_iff, bits]
  constructor
  · intro hit
    exact ⟨⟨_, ⟨j, rfl⟩, hit⟩, d.visible_owner part res j flat hit⟩
  · rintro ⟨⟨_, ⟨a, rfl⟩, hit⟩, belongs⟩
    have same := (d.visible_owner part res a flat hit).symm.trans belongs
    subst a
    exact hit

private theorem index_empty {k : Kernel rule 0} {d : Directory 0 0}
    {mem : Memory k.memory k.width} (waves : ℕ) (Base : Type u) :
    (k.indexAll d).FramedSpec rule mem k.marking.cells
      (Marking.Layout.limit (3 * 0) k.memory (waves - 1) k.backend.limit)
      (fun out => ∃ roots edges keep, k.Indexed d Base out roots edges keep) := by
  rw [indexAll, ite_eq_left rfl]
  refine ⟨_, Program.run_skip rule mem, Modifies.refl _ _, ?_, Fin.elim0, Fin.elim0,
    Fin.elim0, ⟨?_, ?_⟩, ⟨Fin.elim0, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, (Nat.le_add_right k.memory _).trans (le_max_right _ _)⟩
  all_goals
    intro i
    exact Fin.elim0 i

include res accept in
/-- After a successful solve, one marking loop and scan index exactly the
descriptors reachable from the jobs' result ports. An empty batch does no work. -/
theorem indexAll_spec (part : RowPartition rows d.owner) :
    (k.indexAll d).FramedSpec rule mem k.marking.cells
      (Marking.Layout.limit (3 * n) k.memory (waves - 1) k.backend.limit)
      (fun out => ∃ roots edges keep, k.Indexed d Base out roots edges keep) := by
  by_cases empty : m = 0
  · subst m
    have hn : n = 0 := Nat.eq_zero_of_not_pos fun pos => Fin.elim0 (d.owner ⟨0, pos⟩)
    subst n
    exact index_empty waves Base
  let anchor : Fin m := ⟨0, Nat.pos_of_ne_zero empty⟩
  classical
  obtain ⟨label, stored, _, desc, _⟩ := res.shared
  let roots := startsAt d label
  let edges := edgesAt k mem
  let s := view roots edges anchor
  let live (i : Fin (3 * n)) := Marked s (fun v => v ∈ Set.range roots) i
  let keep (i) := decide (live i)
  have bits : ∀ i, keep i = true ↔ live i := fun _ => decide_eq_true_iff
  have read (j) : Source.Reads (view roots edges j) (k.sourceAt d j) mem :=
    ⟨Describes.of_reads desc, stored.1 _⟩
  have answer (j) : output k.solver.layout mem (d.entry j) = some (view roots edges j) :=
    output_eq accept stored _
  have lanes := k.capacity_solver
  have pos := (d.result anchor).isLt
  have run := k.marking.fromRoots_spec (s := s) (table := k.solver.layout.finish.peel.binary)
    (starts := fun v => v ∈ Set.range roots) (d := waves - 1) (mem := mem)
    (fun v => (k.sourceAt d (vertexOwner d.owner v)).root) keep k.backend
    k.solver.width (show 3 * n * 3 ≤ k.workers by omega) (show 2 ≤ 3 * n by omega)
    ((k.safe (d.entry anchor)).mono_right Set.subset_union_left) (read anchor).1
    (seeds res stored part) (cover res accept stored d anchor)
    bits
  rw [indexAll, ite_eq_right empty]
  refine run.withFrame.map ?_
  rintro out ⟨frame, maps⟩
  refine ⟨roots, edges, keep, maps, output_generic res (answer anchor),
    fun j => Source.keep (read j) frame (k.safe (d.entry j)),
    restricts res stored part anchor bits, ?_⟩
  intro j
  rw [keeps_output frame]
  exact answer _

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
