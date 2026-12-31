/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.DyadicTables
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Cycles
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Calendar

/-!
# The mathematical snapshots behind a schedule

Number levels from the leaves upward, so the phase at level `j` has width
`2 ^ j`. Edge IDs are in increasing weight order. Only the root tables
and the sequence of reports determine the contents at every level.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Overlap

open Algorithms.ChongHanLam Multigraph DyadicTables
open Algorithms.ChongHanLam.Dyadic (received)

/-- Mathematical inputs to a schedule proof. -/
structure History (m H : ℕ) where
  /-- Root lists. -/
  seed : Rows
  /-- Edges reported at each stage. -/
  reports : ℕ → Set (Fin m)

namespace History

variable {n m H j q : ℕ} (A : History m H)

/-- Report numbers through the first `q` leaves. -/
@[expose] noncomputable def journal (q : ℕ) := numbers A.reports q

/-- Result of the node with width `2 ^ j` and index `q`. -/
@[expose] noncomputable def lists (j q : ℕ) : Rows :=
  rows m id A.seed A.reports (H - j) (2 ^ j) q

/-- The phase reads its parent and one prefix of the report sequence. -/
@[expose] noncomputable def args (j q : ℕ) : ListPhase.Input :=
  input m m id (H - (j + 1)) (2 ^ j) q (A.lists (j + 1) (q / 2)) (A.journal (received (2 ^ j) q))

theorem journal_zero (e : ℕ) : A.journal 0 e = 0 := by
  simp [journal, numbers, Dyadic.latest_zero]

theorem lists_root : A.lists H 0 = A.seed := by
  rw [lists, Nat.sub_self, rows_zero]

theorem lists_step (hj : j < H) (q : ℕ) : A.lists j q = save m (A.args j q) := by
  rw [lists, show H - j = H - (j + 1) + 1 by omega, rows_succ]
  simp only [args, lists, journal, Nat.pow_succ']

/-- Conditions independent of the physical layout or the word width. -/
structure Valid : Prop where
  /-- The merge pointer is a permutation preserving storage. -/
  ordered (j q : ℕ) (hj : j < H) (hq : q < 2 ^ (H - j)) :
    ∃ P : Equiv.Perm (Fin (2 * m)), ListPhase.Ordered (A.args j q) P
  /-- A leaf computes the next report numbers. -/
  publish (q : ℕ) (hq : q < 2 ^ H) (e : Fin m) :
    DyadicTables.publish id (A.lists 0 q) q (A.journal q) e = A.journal (q + 1) e

variable {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n} {S : Finset (Fin m)}
  {seed : Rows}

/-- The history of the ranked simple graph. -/
@[expose] noncomputable def graph (ends : Fin m → Sym2 (Fin n)) (S : Finset (Fin m))
    (H : ℕ) (seed : Rows) : History m H :=
  ⟨seed, Dyadic.report ends (fun e : Fin m => e.val) S H⟩

theorem graph_valid (g : Graph ends lv rv S m id)
    (root : ListPhase.Encodes m seed.pres seed.succ seed.thr ends lv rv
      (initial ends (fun e : Fin m => e.val) S (Dyadic.cap (2 ^ H) 0))) :
    (graph ends S H seed).Valid := by
  constructor
  · intro j q hj hq
    have hj' := show j + 1 ≤ H from hj
    have staged := Dyadic.isStaged_report g.injective g.loopless g.simple
      (received_le hj' (parent_index hj hq))
    have enc := encodes_rows g root (Nat.pow_sub_mul_pow 2 hj') (parent_index hj hq) staged
    let a := (graph ends S H seed).args j q
    obtain ⟨P, ptr, stored⟩ := ListPhase.Encodes.ptr_perm (a := a) enc
    exact ⟨P, fun _ _ => rfl, rfl, ptr, stored⟩
  · intro q hq e
    simpa only [graph, lists, Nat.sub_zero, Nat.pow_zero, journal, id_eq] using
      publish_eq g root hq e

end History

end Cslib.PRAM.ComponentLabeling.Overlap
