/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.Sweep

/-!
# Forest and component outputs from ranked enabled edges

Build adjacency on all enabled edges, run the overlapping schedule, then
tour the marked forest on the original lists. A skipped edge still occupies
a position in the lists, so its pointer advances without crossing the edge.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Ranked

open Multigraph Algorithms.ChongHanLam DyadicTables

variable {n m H w M P : ℕ} {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n}
  {S : Finset (Fin m)} {T : Tables (size n m H) M} {ρ : View m H} {memory : Memory M w}
  {U : Set (Fin M)}

/-- The sublayout used at the beginning and end. -/
private def forest (T : Tables (size n m H) M) : Tables (ForestLabels.size n m) M where
  block a := T.block (.inl a)
  disjoint _ _ ne := T.disjoint (mt Sum.inl.inj ne)

/-- The depth of the ordinary adjacency sort. -/
@[expose] def depth (n m : ℕ) := Nat.clog 2 (n + 2 * m)

/-- A core program for arbitrary placements of the arrays. -/
def program (T : Tables (size n m H) M) : Program P :=
  (ForestLabels.adjacency (forest T)).seq
    ((T.batches (sweep m H)).seq (ForestLabels.finish (forest T) (Nat.clog 2 (2 * m))))

/-- Schedule and the two transfers to and from it. -/
@[expose] def sweepLimit (m H M : ℕ) : Usage :=
  Segmented.traceLimit (2 + Overlap.duration H) (Overlap.lanes m H) M

/-- Cost of the ranked graph computation including adjacency and tours. -/
@[expose] def limit (n m H M : ℕ) : Usage :=
  (ForestLabels.adjacencyLimit n m M).thenDo ((sweepLimit m H M).thenDo
    (ForestLabels.finishLimit n m M (Nat.clog 2 (2 * m))))

/-- Machine requirements for the ranked graph computation. -/
structure Bounds (n m H M P w : ℕ) (S : Finset (Fin m)) : Prop where
  /-- Shared addresses. -/
  address : M ≤ 2 ^ w
  /-- Cole sorting of vertices and entries. -/
  sort : 7 * Cole.bankSize (depth n m) ≤ P
  /-- Packed vertex and entry keys. -/
  keys : n * Cole.padded (n + 2 * m) + Cole.padded (n + 2 * m) ≤ 2 ^ w
  /-- Disabled slots do not count toward the required report depth. -/
  root : min (n - 1) S.card ≤ Dyadic.cap (2 ^ H) 0
  /-- Arithmetic in the schedule. -/
  width : Overlap.Width m H w
  /-- Concurrent groups in the schedule. -/
  groups : Overlap.lanes m H ≤ P

/-- Binary marks and idempotent labels, both in the final memory. -/
@[expose] def Output (T : Tables (size n m H) M) (ends : Fin m → Sym2 (Fin n))
    (S : Finset (Fin m)) (out : Memory M w) : Prop :=
  (∀ e : Fin m, (out ((T.block (.inl .mark)).cell e)).val =
    if e ∈ msf ends (fun j : Fin m => j.val) S then 1 else 0) ∧
    ∃ lab : Fin n → Fin n,
      (∀ v, (out ((T.block (.inl .label)).cell v)).val = lab v) ∧
      (∀ v, lab (lab v) = lab v) ∧ ∀ x y, lab x = lab y ↔ Joins ends S x y

private theorem restrict (h : T.Holds ρ memory) : (forest T).Holds (ρ ∘ Sum.inl) memory :=
  fun a i => h (.inl a) i

private def extend (T : Tables (size n m H) M) (memory : Memory M w)
    (v : ForestLabels.Name → ℕ → ℕ) : View m H := Sum.elim v (T.read memory ∘ Sum.inr)

private theorem extend_spec {v : ForestLabels.Name → ℕ → ℕ} (h : (forest T).Holds v memory) :
    T.Holds (extend T memory v) memory := by
  rintro (a | a) i
  · exact h a i
  · exact T.holds_read memory (.inr a) i

private theorem preserves_marks (T : Tables (size n m H) M) :
    Disjoint (ForestLabels.finishCells (forest T)) (Set.range (T.block (.inl .mark)).cell) := by
  rw [ForestLabels.finishCells]
  repeat' first | apply Disjoint.union_left | exact T.disjoint (by simp)

variable (B : Bounds n m H M P w S) (within : ∀ a, Set.range (T.block a).cell ⊆ U)
  (g : Graph ends lv rv S m id)

include within in
private theorem contains : ForestLabels.cells (forest T) ⊆ U := by
  rw [ForestLabels.cells, ForestLabels.adjacencyCells, ForestLabels.finishCells]
  repeat' first | apply Set.union_subset | exact within _

include B within g

private theorem mark_and_label (h : T.Holds ρ memory) (input : Input lv rv S ρ)
    (hv : ρ (.inl .vert) = vert (ρ (.inl .left)) (ρ (.inl .right)))
    (links : ForestLabels.Links n m (ρ (.inl .left)) (ρ (.inl .right))
      (ρ (.inl .mark)) (ρ (.inl .links)))
    (next : ρ (.inl .nxt) = ForestLabels.nxt m (Nat.clog 2 (2 * m)) (ρ (.inl .left))
      (ρ (.inl .right)) (ρ (.inl .mark))) :
    ((T.batches (sweep m H)).seq (ForestLabels.finish (forest T) (Nat.clog 2 (2 * m))) :
      Program P).FramedSpec .crew memory U
      ((sweepLimit m H M).thenDo (ForestLabels.finishLimit n m M (Nat.clog 2 (2 * m))))
      (Output T ends S) := by
  have hr := Nat.le_pow_clog Nat.one_lt_two (2 * m)
  obtain ⟨σ, run, marks, keep⟩ := sweep_spec B.width g input hr B.root next
  have step := Tables.batches_spec B.groups B.address h run .crew (sweep_length m H)
  refine step.seqWithin (Set.iUnion₂_subset fun _ _ => Tables.targets_subset fun b _ =>
    within b.table) ?_
  intro out done
  let F := msf ends (fun j : Fin m => j.val) S
  have spanning : IsSpanningForest ends S F :=
    isSpanningForest_msf (fun j : Fin m => j.val) Fin.val_injective
  have marked (e : Fin m) : σ (.inl .mark) e ≠ 0 ↔ e ∈ F := by
    rw [marks e]
    exact Nat.one_ne_zero.ite_ne_right_iff
  have left := keep .left (by decide)
  have right := keep .right (by decide)
  rw [← left, ← right] at hv links next
  have := Cole.fieldLanes (n := n + 2 * m) (f := 2) B.sort (by decide)
  refine (ForestLabels.finish_spec (restrict done) (by omega) (by omega) B.address hr g.endpoints
    (fun e => (congrFun left _).trans (input.1 e))
    (fun e => (congrFun right _).trans (input.2.1 e)) (F := F) marked spanning.isAcyclic
    (stored := ρ (.inl .mark)) (fun e he => (input.2.2 e).2 (spanning.subset he))
    ((keep .vert (by decide)).trans hv) ?_ ((keep .nxt (by decide)).trans next)).withFrame.mono
    (Set.subset_union_right.trans (contains within)) le_rfl ?_
  · rw [← keep .links (by decide)] at links
    exact links
  rintro mem ⟨frame, lab, heq, flat, same⟩
  refine ⟨fun e => ?_, lab, heq, flat, fun x y => (same x y).trans ?_⟩
  · rw [frame.eqOn (preserves_marks T) ⟨e, rfl⟩]
    exact (done (.inl .mark) e).trans (marks e)
  · exact ⟨fun hj => hj.mono spanning.subset, fun hj => hj.of_forall spanning.joins⟩

/-- From arbitrary scratch and a ranked simple graph to both required outputs. -/
theorem program_spec (h : T.Holds ρ memory) (input : Input lv rv S ρ) :
    (program T : Program P).FramedSpec .crew memory U (limit n m H M) (Output T ends S) := by
  have bound (d : ℕ) (hd : d < 2 * m) : vert (ρ (.inl .left)) (ρ (.inl .right)) d < n :=
    (vert_eq input.1 input.2.1 ⟨d, hd⟩).trans_lt (Fin.isLt _)
  refine (ForestLabels.adjacency_spec (restrict h) B.sort B.address B.keys
    (Nat.le_pow_clog Nat.one_lt_two (2 * m)) bound).seqWithin
    (Set.subset_union_left.trans (contains within)) ?_
  rintro out ⟨σ, hs, left, right, mark, hv, links, next⟩
  apply mark_and_label B within g (extend_spec hs)
  · exact ⟨fun e => (congrFun left _).trans (input.1 e),
      fun e => (congrFun right _).trans (input.2.1 e), fun e => by
        change σ .mark e ≠ 0 ↔ _
        rw [mark]
        exact input.2.2 e⟩
  · rw [← left, ← right] at hv
    exact hv
  · rw [← left, ← right, ← mark] at links
    exact links
  · rw [← left, ← right, ← mark] at next
    exact next

end Cslib.PRAM.ComponentLabeling.Ranked
