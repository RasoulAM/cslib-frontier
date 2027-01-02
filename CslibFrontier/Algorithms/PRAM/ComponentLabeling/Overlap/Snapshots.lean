/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Banks
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Calendar
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.History
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Leaf
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.PhaseProgram
import CslibFrontier.Computability.PRAM.BatchParallel

/-!
# Snapshots during the shared execution

Each active workspace has a remaining trace ending at the specified lists.
Once the phase has used its allotted barriers, that trace is empty. A child
can therefore read the lists directly from the workspace. At non-root leaves
only membership is ever read. All reads use the state before the barrier.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Overlap

open ListPhase DyadicTables
open Algorithms.ChongHanLam.Dyadic (cap)

variable {H m w j q t : ℕ} {A : History m H} {ρ : View m H}

/-- Mathematical contents of one list column. -/
@[expose] def column (r : Rows) : Field → ℕ → ℕ
  | .pres => r.pres
  | .succ => r.succ
  | .thr => r.thr

/-- Output columns in a phase workspace. -/
@[expose] def result (K : ℕ) : Field → Machine.Name K
  | .pres => .inl .keep
  | .succ => .inl .successor
  | .thr => .inl .limit

/-- At the root the columns are static. Otherwise read a workspace. -/
@[expose] def source (H j : ℕ) (f : Field) : Bank m H :=
  if h : j < H then .pool ⟨j, h⟩ (result (levels m ⟨j, h⟩) f) else .root f

/-- List columns agree on all physical slots. -/
@[expose] def Holds (m : ℕ) (v : Field → ℕ → ℕ) (r : Rows) : Prop :=
  ∀ f i, i < 2 * m → v f i = column r f i

/-- Only internal nodes and the root must provide successors and thresholds. -/
@[expose] def Saved (m H j : ℕ) (v : Field → ℕ → ℕ) (r : Rows) : Prop :=
  ∀ f, f = .pres ∨ j ≠ 0 ∨ j = H → ∀ i < 2 * m, v f i = column r f i

/-- Initial root and zero journal. -/
@[expose] def Initial (m : ℕ) (seed : Rows) (ρ : View m H) : Prop :=
  Holds m (ρ ∘ Bank.root) seed ∧ ∀ e < 2 * m, ρ .journal e = 0

/-- The publisher preserves the root and tracks one prefix. -/
@[expose] def Published (A : History m H) (t : ℕ) (ρ : View m H) : Prop :=
  Holds m (ρ ∘ Bank.root) A.seed ∧
    ∀ q, Current H q t → ∀ e < 2 * m, ρ .journal e = A.journal q e

/-- Number of phase barriers already passed, excluding the load. -/
@[expose] def elapsed (H j q t : ℕ) := t - (launch H j q + 1)

/-- Local program for a single node. -/
@[expose] def task (m : ℕ) (j : Fin H) (q : ℕ) : Machine.Code (levels m j) :=
  match levels m j with
  | 0 => Machine.leaf m (rounds m j)
  | R + 1 => Machine.phase m R (cap (2 ^ j.val) q)

/-- A saved suffix of a phase trace. -/
@[expose] def Progress (A : History m H) (w t : ℕ) (j : Fin H)
    (v : Machine.View (levels m j)) : Prop :=
  ∀ q, Pending H j q t → ∃ σ,
    Batch.Run (Segmented.rows (2 * m)) w (charge m (some j)) Segmented.mergeSteps
      Segmented.mergeRegs v ((task m j q).drop (elapsed H j q t)) σ ∧
      Saved m H j (σ ∘ result (levels m j)) (A.lists j q)

/-- State owned by one group. -/
@[expose] def Local (A : History m H) (w t : ℕ) (ρ : View m H) : Group H → Prop
  | none => Published A t ρ
  | some j => Progress A w t j (ρ ∘ Bank.pool j)

/-- Joint state of every group at the same time. -/
@[expose] def Snapshot (A : History m H) (w t : ℕ) (ρ : View m H) : Prop :=
  ∀ g, Local A w t ρ g

theorem Snapshot.initial (init : Initial m A.seed ρ) : Snapshot A w (first H) ρ := by
  rintro (_ | j)
  · refine ⟨init.1, fun q h e he => ?_⟩
    rw [current_first h, A.journal_zero, init.2 e he]
  · exact fun q h => (h.2.1.not_ge (first_le_launch j.isLt q)).elim

theorem Snapshot.join {views : Group H → View m H} (local' : ∀ g, Local A w t (views g) g) :
    Snapshot A w t (fun a => views (owner a) a) := by
  rintro (_ | j)
  · have p : Published A t (views none) := local' none
    exact ⟨fun f i hi => p.1 f i hi, fun q h e he => p.2 q h e he⟩
  · exact local' (some j)

theorem Snapshot.journal (h : Snapshot A w t ρ) (cur : Current H q t) :
    ∀ e < 2 * m, ρ .journal e = A.journal q e := (show Published A t ρ from h none).2 q cur

theorem Snapshot.read (h : Snapshot A w t ρ) (hj : j ≤ H) (ready : Ready H j q t) :
    Saved m H j (ρ ∘ source H j) (A.lists j q) := by
  rcases hj.eq_or_lt with rfl | lt
  · have hq := ready.1
    rw [Nat.sub_self, Nat.pow_zero] at hq
    rw [show q = 0 by omega, A.lists_root]
    intro f _ i hi
    simpa [source] using (show Published A t ρ from h none).1 f i hi
  · let k : Fin H := ⟨j, lt⟩
    have p : Progress A w t k (ρ ∘ Bank.pool k) := h (some k)
    obtain ⟨σ, run, done⟩ := p q ready.pending
    have le : (task m k q).length ≤ elapsed H j q t := by
      have := Nat.two_pow_pos j
      have enough := ready.2.1
      unfold tick at enough
      have len : (task m k q).length ≤ 26 + 35 * rounds m k := by
        rw [task, levels]
        by_cases h : k.val = 0
        · rw [ite_eq_left h]
          change (Machine.leaf m (rounds m k)).length ≤ _
          rw [Machine.leaf_length]
          omega
        · rw [ite_eq_right h]
          exact (Machine.phase_length ..).le
      apply len.trans
      rw [rounds, budget, Algorithms.ChongHanLam.Dyadic.window, elapsed]
      dsimp only [k]
      split <;> omega
    rw [← run.finish le] at done
    intro f hf i hi
    simpa only [Function.comp_apply, source, dite_eq_left lt, k] using done f hf i hi

end Cslib.PRAM.ComponentLabeling.Overlap
