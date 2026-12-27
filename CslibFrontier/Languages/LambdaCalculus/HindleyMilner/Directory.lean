/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Segment
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RowPartition

/-!
# Consecutive row ranges for a batch

A directory gives the owner of each row and a result port for each job.
Each owner's rows occupy one interval. Its vertices therefore occupy two
intervals, one for ports and the other for helpers. A job is independent
when every row mentions only other rows of the same job.

## Main results

* `Directory.contains_iff` recognizes a job's two vertex intervals.
* `Directory.visible_owner` puts every reachable descriptor of a job
  in those intervals, including the chosen representatives.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow

/-- A partition into consecutive jobs, with an entry point for each. -/
structure Directory (m n : ℕ) where
  /-- Row owner, also used to identify the correct seed for the marking wave. -/
  owner : Fin n → Fin m
  /-- Where the first row of this job is stored. -/
  start : Fin m → ℕ
  /-- Exclusive end of the rows. -/
  stop : Fin m → ℕ
  /-- The result is a row of the same job. -/
  result : Fin m → Fin n
  /-- Partition by intervals. -/
  interval : ∀ i j, owner i = j ↔ start j ≤ i.val ∧ i.val < stop j
  /-- The intervals lie in the table. -/
  fits : ∀ j, stop j ≤ n
  /-- A job contains its own result row. -/
  result_inside : ∀ j, owner (result j) = j

namespace Directory

variable {m n M w waves : ℕ} (d : Directory m n)

/-- Vertex ranges of a single job, given its interval of rows. -/
@[expose] def segment (j : Fin m) : Segment (3 * n) :=
  have bound := d.fits j
  have valid := (d.interval _ _).mp (d.result_inside j)
  ⟨2 * d.start j, 2 * d.stop j, 2 * n + d.start j, 2 * n + d.stop j,
    by omega, by omega, by omega, by omega⟩

theorem contains_iff (j : Fin m) (v : Fin (3 * n)) :
    (d.segment j).Contains v ↔ vertexOwner d.owner v = j := by
  obtain ⟨p | i, rfl⟩ := (vertexEquiv n).surjective v
  · obtain ⟨⟨i, k⟩, rfl⟩ := (requestEquiv n).surjective p
    change (d.segment j).Contains (port (requestEquiv n (i, k))) ↔
      vertexOwner d.owner (port (requestEquiv n (i, k))) = j
    rw [vertexOwner_port, portOwner, Equiv.symm_apply_apply, d.interval]
    simp only [Segment.Contains, segment, port_val, requestEquiv_val]
    omega
  · change (d.segment j).Contains (helper i) ↔ vertexOwner d.owner (helper i) = j
    rw [vertexOwner_helper, d.interval]
    simp only [Segment.Contains, segment, helper_val]
    have := d.fits j
    omega

/-- The port whose label will be the root of the job's inferred type. -/
@[expose] def entry (j : Fin m) := resultPort (d.result j)

variable {Base : Type*} {rows : Fin n → ScopedRow n} {layout : InferenceLayout n M}
  {mem : Memory M w} (localRows : RowPartition rows d.owner)
  (res : InferenceResult layout Base rows mem waves)

include localRows res in
theorem visible_owner (j : Fin m)
    {label : Fin (3 * n) → Fin (3 * n)}
    (flat : layout.finish.round.graph.components.ReadsFlatLabels mem label)
    {i : Fin (3 * n)} (hit : Signature.Reachable
      ⟨3 * n, label (port (d.entry j)), layout.finish.peel.binary.children mem⟩ i) :
    vertexOwner d.owner i = j := by
  rw [localRows.visible res (d.entry j) flat hit, entry, portOwner_result, d.result_inside]

-- A batch of independent type variables, one leaf per job.
private example (k : ℕ) : ∃ d : Directory k k, RowPartition (fun i => .leaf i) d.owner := by
  let leaves : Directory k k :=
    { owner := id
      start := Fin.val
      stop j := j.val + 1
      result := id
      interval i j := by simp only [id_eq, Fin.ext_iff]; omega
      fits := Fin.isLt
      result_inside _ := rfl }
  exact ⟨leaves, fun _ => rfl⟩

end Directory

end Cslib.LambdaCalculus.HindleyMilner
