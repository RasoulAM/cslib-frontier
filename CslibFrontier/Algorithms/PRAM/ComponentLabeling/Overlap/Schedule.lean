/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Snapshots
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Publish
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Worker
import CslibFrontier.Computability.PRAM.BatchParallel

/-!
# The overlapping schedule on ranked simple graphs

One barrier combines a step from every phase width with the update of
the journal. The code depends only on the edge count and schedule height.
The final journal marks the edges of the minimum spanning forest.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Overlap

open Algorithms.ChongHanLam Multigraph DyadicTables
open Segmented (mergeSteps mergeRegs rows)

variable {m n H w t : ℕ} {A : History m H} {ρ : View m H}

/-- Visit a prepared level or the publisher. -/
private def jobs (m t : ℕ) : Option (Traces m H) → List (Batch (Bank m H))
  | none => publisher m H t
  | some c => worker m c t

/-- Schedule one global barrier. -/
private def barrier (m H t : ℕ) : List (Batch (Bank m H)) :=
  ((groups H).map (Option.map (traces m))).flatMap (jobs m t)

/-- Start at the first possible active interval, then omit empty barriers. -/
def schedule (m H : ℕ) : List (List (Batch (Bank m H))) :=
  if m = 0 then [] else
    let code := (groups H).map (Option.map (traces m))
    ((List.range (duration H)).map (fun t => code.flatMap (jobs m (first H + t)))).filter
      (!·.isEmpty)

theorem schedule_length (m H : ℕ) : (schedule m H).length ≤ duration H := by
  rw [schedule]
  split
  · exact Nat.zero_le _
  · exact List.length_filter_le _ _ |>.trans (by simp)

variable (W : Width m H w)
include W

private theorem barrier_spec (V : A.Valid) (h : Snapshot A w t ρ) :
    ∃ σ, Batch.Step (rows (2 * m)) w (lanes m H) mergeSteps mergeRegs ρ (barrier m H t) σ ∧
      Snapshot A w (t + 1) σ := by
  have spec : ∀ g : Group H, Advances A w t ρ g
      (jobs m t (g.map (traces m))) := by
    rintro (_ | j)
    · exact publisher_spec W V h
    · exact worker_spec W V h j
  choose views step own done using spec
  simp only [barrier, List.flatMap_map]
  exact ⟨_, Batch.Step.parallel (groups_nodup H) mem_groups (groups_charge m H) step own,
    Snapshot.join done⟩

private theorem schedule_spec (V : A.Valid) (init : Initial m A.seed ρ) :
    ∃ σ, Batch.Run (rows (2 * m)) w (lanes m H) mergeSteps mergeRegs ρ (schedule m H) σ ∧
      ∀ e < 2 * m, σ .journal e = A.journal (2 ^ H) e := by
  rw [schedule]
  split
  · rename_i zero
    exact ⟨ρ, .nil _, fun _ he => by omega⟩
  · obtain ⟨σ, run, done⟩ := Batch.Run.invariant (n := duration H)
      (code := fun t => barrier m H (first H + t)) (inv := fun t => Snapshot A w (first H + t))
      (Snapshot.initial init) (fun _ _ _ h => barrier_spec W V h)
    exact ⟨σ, run.compact, done.journal (current_last _)⟩

variable {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n} {S : Finset (Fin m)}
  {seed : Rows} (g : Graph ends lv rv S m id)
  (root : ListPhase.Encodes m seed.pres seed.succ seed.thr ends lv rv
    (initial ends (fun e : Fin m => e.val) S (Dyadic.cap (2 ^ H) 0)))
  (hn : ∀ v, (joined ends S v).ncard < 2 ^ (2 ^ H + 1))
  (init : Initial m seed ρ)

include g root hn init

theorem forest_spec :
    ∃ σ, Batch.Run (rows (2 * m)) w (lanes m H) mergeSteps mergeRegs ρ (schedule m H) σ ∧
      ∀ e : Fin m, σ .journal e ≠ 0 ↔ e ∈ msf ends (fun j : Fin m => j.val) S := by
  obtain ⟨σ, run, done⟩ := schedule_spec W (History.graph_valid g root) init
  refine ⟨σ, run, fun e => ?_⟩
  rw [done e (by omega), History.journal, numbers, dite_eq_left e.isLt,
    ← Nat.pos_iff_ne_zero, Dyadic.lt_latest_iff]
  exact Set.ext_iff.mp (Dyadic.upTo_report_eq_msf (H := H) g.injective g.loopless g.simple hn) e

end Cslib.PRAM.ComponentLabeling.Overlap
