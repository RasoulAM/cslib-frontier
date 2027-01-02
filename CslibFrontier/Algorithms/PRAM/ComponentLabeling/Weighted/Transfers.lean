/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.AllEdges
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Weighted.RecordLayout
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Weighted.Reindex

/-!
# Transferring edge records and results

Use the rank-to-record permutation to gather both endpoint columns.
The same array supplies the addresses of the scatter returning the marks.
Vertex numbers are unchanged, so the labels only need a copy.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Weighted

open Multigraph

variable {n m M P w : ℕ} {memory : Memory M w} {T : Layout n m M}
  {lv rv : Fin m → Fin n} {wt : Fin m → ℕ} {ends : Fin m → Sym2 (Fin n)}
  {p : Equiv.Perm (Fin m)}

/-- Gather both endpoint columns into rank order. -/
def arrange (T : Layout n m M) : Program P :=
  (((core T).block (.inl .left)).gather (T.block .left) (T.block .perm)).seq
    (((core T).block (.inl .right)).gather (T.block .right) (T.block .perm))

/-- The two gathers reuse their register storage. -/
@[expose] def arrangeLimit (m M : ℕ) : Usage :=
  let gather : Usage := ⟨8, 1 + m * 7, M + m * 3⟩
  gather.thenDo gather

/-- Scatter edge results and copy the vertex results. -/
def deliver (T : Layout n m M) : Program P :=
  ((T.block .mark).restore ((core T).block (.inl .mark)) (T.block .perm)).seq
    ((T.block .label).copy ((core T).block (.inl .label)))

/-- Output cost including the scatter addresses. -/
@[expose] def deliverLimit (n m M : ℕ) : Usage :=
  (⟨8, 1 + m * 7, M + m * 2⟩ : Usage).thenDo ⟨5, 1 + n * 4, M + n * 2⟩

/-- Binary greedy marks at the original slots and a flat map of all vertices. -/
@[expose] def Output (T : Layout n m M) (ends : Fin m → Sym2 (Fin n))
    (wt : Fin m → ℕ) (memory : Memory M w) : Prop :=
  (T.block .mark).Has memory (fun e : Fin m => if e ∈ msf ends wt Finset.univ then 1 else 0) ∧
    ∃ lab : Fin n → Fin n,
      (T.block .label).Has memory (fun v : Fin n => (lab v).val) ∧
      (∀ v, lab (lab v) = lab v) ∧
      ∀ a b, lab a = lab b ↔ Joins ends (Finset.univ : Finset (Fin m)) a b

variable (hm : m ≤ P) (addr : M ≤ 2 ^ w) (ids : IDs T memory p)
include hm addr ids

theorem arrange_spec (left : (T.block .left).Has memory (fun i : Fin m => (lv i).val))
    (right : (T.block .right).Has memory (fun i : Fin m => (rv i).val)) :
    (arrange T : Program P).FramedSpec .crew memory (Set.range (T.block .work).cell)
      (arrangeLimit m M) (Ranked.Endpoints (core T) (lv ∘ p) (rv ∘ p)) := by
  let a := (core T).block (.inl .left)
  let b := (core T).block (.inl .right)
  refine (Block.gather_spec (p := p) hm addr left ids a).withFrame.seqWithin
    (core_subset T _) ?_
  rintro mem ⟨frame, first⟩
  have safe := frame.mono (core_subset T _)
  have hr := right.keep safe (T.disjoint (by decide))
  have hold := Block.Has.keep ids safe (T.disjoint (by decide))
  refine (Block.gather_spec (p := p) hm addr hr hold b).withFrame.mono
    (core_subset T _) le_rfl ?_
  rintro out ⟨frame', second⟩
  exact ⟨first.keep frame' ((core T).disjoint (by simp)), second⟩

theorem deliver_spec (hn : n ≤ P) (sorted : StrictMono (wt ∘ p))
    (result : Ranked.Output (core T) (ends ∘ p) Finset.univ memory) :
    (deliver T : Program P).FramedSpec .crew memory
      (Set.range (T.block .mark).cell ∪ Set.range (T.block .label).cell)
      (deliverLimit n m M) (Output T ends wt) := by
  obtain ⟨mark, lab, label, flat, same⟩ := result
  let flag (e : Fin m) := if e ∈ msf ends wt Finset.univ then 1 else 0
  have h : ((core T).block (.inl .mark)).Has memory (flag ∘ p) := by
    intro (e : Fin m)
    exact (mark e).trans (if_congr (mem_forest p sorted e) rfl rfl)
  have labels : ((core T).block (.inl .label)).Has memory (fun v : Fin n => (lab v).val) := label
  refine (Block.restore_spec (p := p) hm addr h ids (T.block .mark)).withFrame.seq ?_
  rintro mem ⟨frame, marks⟩
  have hold := labels.keep frame ((T.disjoint (by decide : Column.mark ≠ .work)).mono_right
    (core_subset T _))
  refine (Block.copy_spec hn addr hold (T.block .label)).withFrame.map ?_
  rintro out ⟨frame', done⟩
  exact ⟨marks.keep frame' (T.disjoint (by decide)), lab, done, flat,
    fun a b => (same a b).trans (joins_perm p (by simp) a b)⟩

end Cslib.PRAM.ComponentLabeling.Weighted
