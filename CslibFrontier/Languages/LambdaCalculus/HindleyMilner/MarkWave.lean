/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Marking
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.MarkLayout
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# A reachability wave with either write rule

Read one snapshot to fill three proposals per descriptor. A leaf's two
additional proposals both go to itself. Only the scatter step depends on
the write rule. Previous marks are preserved until the convergence test.

## Main results

* `Marking.Layout.wave_spec` advances the shortest-path layer by one and
  confines writes to the scatter workspace.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM PRAM.ComponentLabeling.MinimumScatter

namespace Marking

variable {n M P w k extra : ℕ} {s : Signature} {starts : Fin s.size → Prop}
  {rule : WriteRule} {mem : Memory M w}

/-- Negative bits of a layer. The value one must also fit as a vertex
number, as it is a potential candidate for the minimum scatter. -/
@[expose] def Layer (s : Signature) (starts : Fin s.size → Prop)
    (k : ℕ) (marks : Block s.size M) (mem : Memory M w) :=
  ∀ i, (mem (marks.cell i)).val ≤ 1 ∧ ((mem (marks.cell i)).val = 0 ↔ Wave s starts k i)

theorem Layer.keep {b : Block s.size M} {m : Memory M w} {writes : Set (Fin M)}
    (h : Layer s starts k b mem) (frame : Modifies writes mem m)
    (disj : Disjoint writes (Set.range b.cell)) : Layer s starts k b m := by
  intro i
  rw [frame.eqOn disj (Set.mem_range_self _)]
  exact h i

namespace Layout

private def destination (table : BinaryPeelingLayout n M) (p : Fin (n * 3)) : PRAM.Expr :=
  let slot := (finProdFinEquiv (m := n) (n := 3)).symm p
  let i := slot.1
  if slot.2.val = 0 then .literal i.val else
    let child := if slot.2.val = 1 then table.left else table.right
    .select (.readAt (table.tag.cell i)) (.readAt (child.cell i)) (.literal i.val)

private def bit (marks : Block n M) (i : Fin (n * 3)) : PRAM.Expr :=
  .readAt (marks.cell ((finProdFinEquiv (m := n) (n := 3)).symm i).1)

private theorem destination_eval {table : BinaryPeelingLayout s.size M} (width : M ≤ 2 ^ w)
    (desc : Describes table mem s.edges) {m : Fin s.size → Fin s.size} (i : Fin (s.size * 3)) :
    Evaluates mem (destination table i) (targetKey (proposals s m) i) 5 1 := by
  obtain ⟨⟨v, slot⟩, rfl⟩ := finProdFinEquiv.surjective i
  have here := Evaluates.literal mem (Fin.val_lt_of_le v (table.tag.length_le.trans width))
  have tag := Evaluates.readAt mem (table.tag.cell v) (Fin.val_lt_of_le _ width)
  simp only [destination, targetKey, proposals, Equiv.symm_apply_apply, Option.map_some,
    Option.getD_some, Signature.target]
  have reads := desc v
  cases eq : s.edges v with
  | none =>
    rw [eq] at reads
    rw [reads] at tag
    split
    · exact here.mono (by decide) le_rfl
    · exact tag.select (t₂ := 2) (r₂ := 1)
        (by rw [ite_eq_left rfl]; exact here.mono (by decide) le_rfl)
  | some p =>
    obtain ⟨l, r⟩ := p
    rw [eq] at reads
    obtain ⟨one, left, right⟩ := reads
    rw [one] at tag
    dsimp only
    split
    · exact here.mono (by decide) le_rfl
    · refine tag.select (t₂ := 2) (r₂ := 1) ?_
      rw [ite_eq_right (by decide)]
      split <;> simp only [← left, ← right] <;>
        exact Evaluates.readAt _ _ (Fin.val_lt_of_le _ width)

variable (l : Layout n M extra)

/-- Emit targets and candidates, then compute all minima in parallel. -/
def wave (table : BinaryPeelingLayout n M) (backend : l.Scatter rule P w) : Program P :=
  (Program.stage (l.columns.target.write (destination table))).seq
    ((Program.stage (l.columns.candidate.write (bit l.marks))).seq backend.code)

/-- Three proposals per descriptor, plus the selected scatter. -/
@[expose] def waveLimit (n M : ℕ) (cost : Usage) :=
  (⟨8, 1 + n * 3 * 7, M + n * 3 * 2⟩ : Usage).thenDo
    ((⟨5, 1 + n * 3 * 4, M + n * 3 * 2⟩ : Usage).thenDo cost)

variable (l : Layout s.size M extra)

theorem wave_spec {table : BinaryPeelingLayout s.size M} (backend : l.Scatter rule P w)
    (width : M ≤ 2 ^ w) (lanes : s.size * 3 ≤ P) (size : 2 ≤ s.size)
    (desc : Describes table mem s.edges) (ok : Layer s starts k l.marks mem) :
    (l.wave table backend).FramedSpec rule mem (Set.range l.arena.cell)
      (waveLimit s.size M backend.limit) (Layer s starts (k + 1) l.next) := by
  let m (i : Fin s.size) : Fin s.size := ⟨(mem (l.marks.cell i)).val,
    lt_of_le_of_lt (ok i).1 size⟩
  have bits : Marks s starts k m := ok
  have target : Set.range l.columns.target.cell ⊆ Set.range l.arena.cell :=
    fun _ h => l.in_arena (.inl (.inl (.inl h)))
  have candidate : Set.range l.columns.candidate.cell ⊆ Set.range l.arena.cell :=
    fun _ h => l.in_arena (.inl (.inl (.inr h)))
  obtain ⟨one, trun, frame, tcost, dest⟩ :=
    l.columns.target.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
      (destination_eval (m := m) width desc) rule
  obtain ⟨two, crun, changes, ccost, values⟩ :=
    l.columns.candidate.write_spec lanes (code := bit l.marks)
      (fun _ => Fin.val_lt_of_le _ width) (fun i => Evaluates.readAt one.memory _
        (Fin.val_lt_of_le _ width)) rule
  have reads : l.columns.Reads two.memory (proposals s m) := by
    constructor
    · intro i
      rw [changes.eqOn l.sep_columns.symm (Set.mem_range_self _), dest]
    · intro i p h
      simp only [proposals, Option.some.injEq] at h
      subst p
      rw [values, (frame.mono target).eqOn l.sep_marks.symm (Set.mem_range_self _)]
  have fits : WordRAM.Fits w s.size :=
    (show s.size < M by have := l.arena.bounds; omega).trans_le width
  obtain ⟨out, run, kept, cost, minima⟩ := backend.correct width fits reads
    (fun i => ⟨m i, covers ..⟩)
  choose next stored least using minima.minimum
  refine ⟨_, Program.run_seq trun (Program.run_seq crun run),
    (frame.mono target).trans ((changes.mono candidate).trans kept),
    Usage.thenDo_mono tcost (Usage.thenDo_mono ccost cost), ?_⟩
  intro i
  rw [stored]
  exact scatter_spec bits least i

end Layout

end Marking

end Cslib.LambdaCalculus.HindleyMilner
