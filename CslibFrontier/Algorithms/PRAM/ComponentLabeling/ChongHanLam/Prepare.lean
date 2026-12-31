/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ChongHanLam.Records
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.AllEdges
public import CslibFrontier.Computability.PRAM.BlockTransfer
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Preparing the labeling backend

Gather both endpoint columns through the current labels. The targets
are chosen by the flags. Even disabled slots land in the same positions
as the input records, so the computation needs no compaction.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ChongHanLam

open Ranked (words packed packed_subset)

variable {n e M w P : ℕ} {layout : Layout n e M} {memory : Memory M w}
  {label : Fin n → Fin n}

/-- The workspace can be anywhere outside the four input blocks. -/
structure Separate (layout : Layout n e M) (space : Block (words n e) M) : Prop where
  /-- The label column. -/
  labels : Disjoint (Set.range space.cell) (Set.range layout.labels.cell)
  /-- The source column. -/
  left : Disjoint (Set.range space.cell) (Set.range layout.left.cell)
  /-- The target column. -/
  right : Disjoint (Set.range space.cell) (Set.range layout.right.cell)
  /-- The flag column. -/
  flags : Disjoint (Set.range space.cell) (Set.range layout.flags.cell)

variable {space : Block (words n e) M}

/-- A sufficient condition when the caller places all four blocks first. -/
theorem Separate.after (hl : layout.labels.base + n ≤ space.base)
    (ha : layout.left.base + e ≤ space.base) (hb : layout.right.base + e ≤ space.base)
    (hf : layout.flags.base + e ≤ space.base) : Separate layout space :=
  ⟨(Block.cells_disjoint_of_before hl).symm, (Block.cells_disjoint_of_before ha).symm,
    (Block.cells_disjoint_of_before hb).symm, (Block.cells_disjoint_of_before hf).symm⟩

private def dst (layout : Layout n e M) (j : Fin e) : Expr :=
  .readIndexed layout.labels.base (.select (layout.flags.atSlot j)
    (layout.right.atSlot j) (layout.left.atSlot j))

/-- Store the projected edges in the ranked workspace. -/
def prepare (layout : Layout n e M) (space : Block (words n e) M) : Program P :=
  (((packed space).block (.inl .left)).gather layout.labels layout.left).seq
    (.stage (((packed space).block (.inl .right)).write (dst layout)))

/-- The second pass reads the flag as well as the endpoint. -/
@[expose] def prepareLimit (e M : ℕ) : Usage :=
  (⟨8, 1 + e * 7, M + e * 3⟩ : Usage).thenDo ⟨11, 1 + e * 10, M + e * 3⟩

variable (dis : Separate layout space) (lanes : e ≤ P) (addr : M ≤ 2 ^ w)
    (stored : layout.labels.Has memory (fun i => (label i).val)) (ok : layout.ValidEdges memory)

include addr dis stored in
private theorem dst_eval {mem : Memory M w} (frame : Modifies (Set.range space.cell) memory mem)
    (j : Fin e) : Evaluates mem (dst layout j) (label (Records.last ok j)).val 8 2 := by
  apply (stored.keep frame dis.labels).indexed (i := Records.last ok j) (r := 5) (u := 1) addr
  have flag := Evaluates.readAt mem (layout.flags.cell j) (Fin.val_lt_of_le _ addr)
  rw [frame.eqOn dis.flags ⟨j, rfl⟩] at flag
  apply flag.select (t₂ := 2) (r₂ := 1)
  by_cases on : (memory (layout.flags.cell j)).val = 1
  · have read := Evaluates.readAt mem (layout.right.cell j) (Fin.val_lt_of_le _ addr)
    rw [frame.eqOn dis.right ⟨j, rfl⟩] at read
    rw [on, ite_eq_right Nat.one_ne_zero, Records.last, ite_eq_left on]
    exact read
  · have read := Evaluates.readAt mem (layout.left.cell j) (Fin.val_lt_of_le _ addr)
    rw [frame.eqOn dis.left ⟨j, rfl⟩] at read
    have zero : (memory (layout.flags.cell j)).val = 0 := by have := (ok j).2.2; omega
    rw [ite_eq_left zero, Records.last, ite_eq_right on]
    exact read

include dis lanes addr stored in
/-- Project both endpoints through the stored map. A disabled slot becomes a loop. -/
theorem prepare_spec :
    (prepare layout space : Program P).FramedSpec .crew memory (Set.range space.cell)
      (prepareLimit e M) (Ranked.Endpoints (packed space) (label ∘ Records.first ok)
        (label ∘ Records.last ok)) := by
  let a := (packed space).block (.inl .left)
  let b := (packed space).block (.inl .right)
  have left : layout.left.Has memory (fun i => (Records.first ok i).val) := fun _ => rfl
  refine (Block.gather_spec lanes addr stored left a).withFrame.seqWithin
    (packed_subset space _) ?_
  rintro mem ⟨frame, ha⟩
  refine (b.write_spec lanes (fun _ => Fin.val_lt_of_le _ addr)
    (dst_eval dis addr stored ok (frame.mono (packed_subset space _))) .crew).withFrame.mono
      (packed_subset space _) le_rfl ?_
  rintro out ⟨frame', hb⟩
  exact ⟨ha.keep frame' ((packed space).disjoint (by simp)), hb⟩

end Cslib.PRAM.ComponentLabeling.ChongHanLam
