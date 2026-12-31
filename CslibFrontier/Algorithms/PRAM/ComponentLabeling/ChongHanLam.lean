/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ChongHanLam.Prepare

/-!
# A logarithmic CREW component labeling backend

Accept a flat partition and all flagged edge slots, including loops and
parallel edges. The only output is the updated label column. Preparation
projects endpoints to their old representatives. Use slot numbers as
weights. Pull the result back through the old labels in one last gather.

## Main results

* `code_spec` gives the updated partition. Outside the labels and scratch,
  final memory agrees with the input.
* `backend` implements the common component labeling interface. Its scratch
  may be any region containing the supplied workspace block.
* `limit_time` and `limit_space` account for preparation, labeling and output.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ChongHanLam

open Relation
open Ranked (words bits workers packed packed_subset)

variable {n e M P w : ℕ} {layout : Layout n e M} {space : Block (words n e) M}
  {scratch : Set (Fin M)}

/-- Preparation, ranked graph machine, and a final gather into the caller's labels. -/
def code (layout : Layout n e M) (space : Block (words n e) M) : Program P :=
  ((prepare layout space).seq (Ranked.allEdges (packed space))).seq
    (layout.labels.gather ((packed space).block (.inl .label)) layout.labels)

/-- All charged phases of a labeling call. -/
@[expose] def limit (n e M : ℕ) : Usage :=
  ((prepareLimit e M).thenDo (Ranked.allLimit n e M)).thenDo
    ⟨8, 1 + n * 7, M + n * 3⟩

variable (dis : Separate layout space) (sub : Set.range space.cell ⊆ scratch)
  (hp : workers n e ≤ P) (hw : bits n e ≤ w)

include dis sub hp hw in
/-- Merge the old classes along enabled edges and return flat labels. -/
theorem code_spec {memory : Memory M w} {label : Fin n → Fin n} (addr : M ≤ 2 ^ w)
    (flat : layout.ReadsFlatLabels memory label) (ok : layout.ValidEdges memory) :
    (code layout space : Program P).FramedSpec .crew memory
      (Set.range layout.labels.cell ∪ scratch) (limit n e M)
      (fun after => ∃ next, layout.ReadsFlatLabels after next ∧
        Setoid.ker next = EqvGen.setoid
          (fun a b => label a = b ∨ layout.EnabledEdge memory a b)) := by
  obtain ⟨_, hn, he⟩ := Ranked.enough hp
  have old : layout.labels.Has memory (fun i => (label i).val) := flat.1
  have run := (prepare_spec dis he addr old ok).seqWithin (Set.Subset.refl _) fun _ input =>
    Ranked.allEdges_spec hw hp addr (packed_subset space)
      (ends := Records.ends ok label) (fun _ => rfl) input
  refine (run.withFrame.seq ?_).mono (Set.union_subset (sub.trans Set.subset_union_right)
    Set.subset_union_left) le_rfl (fun _ done => done)
  rintro mem ⟨frame, _, next, read, done, same⟩
  have h : ((packed space).block (.inl .label)).Has mem (fun i : Fin n => (next i).val) := read
  refine (Block.gather_spec hn addr h (old.keep frame dis.labels) layout.labels).map ?_
  intro out result
  obtain ⟨fixed, classes⟩ := Records.compose ok label flat.2 done same
  exact ⟨next ∘ label, ⟨result, fixed⟩, classes⟩

/-- A reusable CREW backend. The enclosing computation may share the scratch
region with other programs executed between calls. -/
@[expose] def backend (dis : Separate layout space) (sub : Set.range space.cell ⊆ scratch)
    (hp : workers n e ≤ P) (hw : bits n e ≤ w) :
    Backend layout scratch .crew P w where
  code := code layout space
  limit := limit n e M
  correct addr flat ok := code_spec dis sub hp hw addr flat ok

theorem limit_time (n e M : ℕ) :
    (limit n e M).time ≤ 629027 * Ranked.logSize n e := by
  have := Ranked.allLimit_time n e M
  have := Ranked.log_pos n e
  simp only [limit, prepareLimit, Usage.thenDo]
  omega

theorem limit_space (n e M : ℕ) :
    (limit n e M).liveWords ≤ M + Ranked.registers n e := by
  have := Ranked.allLimit_space n e M
  have := Ranked.linear_le n e
  simp only [limit, prepareLimit, Usage.thenDo, max_le_iff]
  omega

end Cslib.PRAM.ComponentLabeling.ChongHanLam
