/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.BlockOr
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.MarkWave
public import CslibFrontier.Computability.PRAM.Loop
import CslibFrontier.Computability.PRAM.BlockWrite
import CslibFrontier.Computability.PRAM.Control
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Stopping the reachability search at convergence

Each vertex reads a designated word. It starts marked if the word holds
its index. To search from a single root, use the same word everywhere.
Compare two successive layers using a parallel reduction to detect change.
The test reads both layers before overwriting the previous one. When
it finds no new marks, invert the bits to obtain the selection mask.

## Main results

* `Marking.Layout.step_spec` gives one iteration and its stopping test.
* `Marking.Layout.markFrom_spec` computes the union of the designated root masks.
  A bound on the number of edges needed to reach all live vertices suffices
  to bound the time spent in the loop. The program uses the graph size
  for fuel even if the supplied bound is larger.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM

namespace Marking.Layout

variable {n M P w extra k d : ℕ} {s : Signature}
  {starts : Fin s.size → Prop} {rule : WriteRule} {mem : Memory M w}
  (l : Layout n M extra)

private def changed (i : Fin n) : PRAM.Expr :=
  .less (.readAt (l.next.cell i)) (.readAt (l.marks.cell i))

/-- Propagate marks, compare old and new bits, and copy the next layer. -/
def step (table : BinaryPeelingLayout n M) (backend : l.Scatter rule P w) : Program P :=
  (l.wave table backend).seq ((reduceFlags l.flags l.changed).seq
    (.stage (l.marks.write fun i => .readAt (l.next.cell i))))

/-- Cost of one wave, a reduction on the next power of two and a copy. -/
@[expose] def stepLimit (n M : ℕ) (cost : Usage) :=
  (waveLimit n M cost).thenDo ((reduceFlagsLimit M (Nat.clog 2 n) 5 2).thenDo
    ⟨5, 1 + n * 4, M + n * 2⟩)

section

variable (l : Layout s.size M extra) {table : BinaryPeelingLayout s.size M}

private theorem changed_spec (width : M ≤ 2 ^ w) (lanes : 2 ^ Nat.clog 2 s.size ≤ P)
    (old : Layer s starts k l.marks mem) (new : Layer s starts (k + 1) l.next mem)
    (rule : WriteRule) :
    (reduceFlags l.flags l.changed : Program P).FramedSpec rule mem (Set.range l.flags.cell)
      (reduceFlagsLimit M (Nat.clog 2 s.size) 5 2)
      (fun m => (m l.flag).val = 0 ↔ ∀ i, Wave s starts (k + 1) i → Wave s starts k i) := by
  let a (i) := (mem (l.next.cell i)).val
  let b (i) := (mem (l.marks.cell i)).val
  have eval (i) : Evaluates mem (l.changed i) (if a i < b i then 1 else 0) 5 2 :=
    Evaluates.less (Evaluates.readAt _ _ (Fin.val_lt_of_le _ width))
      (Evaluates.readAt _ _ (Fin.val_lt_of_le _ width))
  refine (reduceFlags_spec l.flags lanes (Nat.le_pow_clog Nat.one_lt_two _) mem
    (l.flags.bounds.trans width) eval (fun i => by split <;> decide) rule).map ?_
  intro m h
  refine h.2.2.trans (forall_congr' fun i => ?_)
  have lo : a i ≤ 1 := (new i).1
  have hi : b i ≤ 1 := (old i).1
  rw [← (new i).2, ← (old i).2]
  change _ ↔ a i = 0 → b i = 0
  split <;> omega

theorem step_spec (backend : l.Scatter rule P w) (width : M ≤ 2 ^ w)
    (lanes : s.size * 3 ≤ P) (size : 2 ≤ s.size)
    (desc : Describes table mem s.edges) (old : Layer s starts k l.marks mem) :
    (l.step table backend).FramedSpec rule mem l.cells (stepLimit s.size M backend.limit)
      (fun m => Layer s starts (k + 1) l.marks m ∧
        ((m l.flag).val = 0 ↔ ∀ i, Wave s starts (k + 1) i → Wave s starts k i)) := by
  obtain ⟨one, ran, frame, cost, new⟩ := l.wave_spec backend width lanes size desc old
  have prev := old.keep frame l.sep_marks.symm
  have flagsFit : 2 ^ Nat.clog 2 s.size ≤ P :=
    (Nat.two_pow_clog_two_le s.size).trans (by omega)
  obtain ⟨two, test, safe, testCost, done⟩ := l.changed_spec width flagsFit prev new rule
  have sub : Set.range l.next.cell ⊆ Set.range l.arena.cell :=
    fun _ h => l.in_arena (.inr h)
  have live := new.keep safe (l.sep_flags.mono_right sub)
  have workers : s.size ≤ P := by omega
  obtain ⟨out, copy, modified, copyCost, eq⟩ := l.marks.write_spec workers
    (fun _ => Fin.val_lt_of_le _ width)
    (fun i => Evaluates.readAt two.memory (l.next.cell i) (Fin.val_lt_of_le _ width)) rule
  refine ⟨_, Program.run_seq ran (Program.run_seq test copy),
    (frame.mono l.arena_in).trans ((safe.mono l.flags_in).trans (modified.mono l.marks_in)),
    Usage.thenDo_mono cost (Usage.thenDo_mono testCost copyCost), ?_, ?_⟩
  · intro i
    rw [eq]
    exact live i
  · rw [modified.eqOn l.sep_flag_mark (show l.flag ∈ Set.range l.flags.cell from
      Set.mem_range_self _)]
    exact done

end

private def start (roots : Fin n → Fin M) (i : Fin n) : PRAM.Expr :=
  .select (.equal (.readAt (roots i)) (.literal i.val)) (.literal 0) (.literal 1)

private def invert (i : Fin n) : PRAM.Expr :=
  .equal (.readAt (l.marks.cell i)) (.literal 0)

/-- The width of the graph supplies loop fuel. The shared flag alone
determines how long the search actually runs. -/
def markFrom (table : BinaryPeelingLayout n M) (roots : Fin n → Fin M)
    (backend : l.Scatter rule P w) : Program P :=
  (Program.stage (l.marks.write (start roots))).seq <|
    (storeWord l.flag 1).seq <|
      ((l.step table backend).whileWithin (n + 1) (.readAt l.flag)).seq <|
        .stage (l.marks.write l.invert)

/-- Cost for at most `d+1` tests of closure. -/
@[expose] def markLimit (n M d : ℕ) (cost : Usage) :=
  (⟨9, 1 + n * 8, M + n * 3⟩ : Usage).thenDo <|
    (⟨4, 4, M + 2⟩ : Usage).thenDo <|
      ((⟨3, 3, M + 1⟩ : Usage).loopLimit (stepLimit n M cost) (d + 1)).thenDo
        ⟨7, 1 + n * 6, M + n * 3⟩

variable (l : Layout s.size M extra) {table : BinaryPeelingLayout s.size M}

private theorem seed (roots : Fin s.size → Fin M)
    (width : M ≤ 2 ^ w) (one : WordRAM.Fits w 1)
    (lanes : s.size ≤ P) (seeded : ∀ i, (mem (roots i)).val = i.val ↔ starts i)
    (rule : WriteRule) :
    (Program.stage (l.marks.write (start roots)) : Program P).FramedSpec rule mem l.cells
      ⟨9, 1 + s.size * 8, M + s.size * 3⟩ (Layer s starts 0 l.marks) := by
  let value (i : Fin s.size) := if (mem (roots i)).val = i.val then 0 else 1
  have eval (i) : Evaluates mem (start roots i) (value i) 6 2 := by
    have test := (Evaluates.readAt mem (roots i) (Fin.val_lt_of_le _ width)).equal
      (.literal mem (Fin.val_lt_of_le i (l.marks.length_le.trans width))) one
    apply test.select (t₂ := 1) (r₂ := 1)
    by_cases eq : (mem (roots i)).val = i.val
    · simpa [value, eq] using! Evaluates.literal mem (WordRAM.fits_zero w)
    · simpa [value, eq] using! Evaluates.literal mem one
  refine (l.marks.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
    eval rule).mono l.marks_in le_rfl ?_
  intro m h i
  rw [h, wave_zero, ← seeded]
  by_cases eq : (mem (roots i)).val = i.val <;> simp [value, eq]

/-- The current layer, the number of waves left in the proof, and the last
test of closure. The word initially contains one. -/
private def Invariant (s : Signature) (starts : Fin s.size → Prop)
    (table : BinaryPeelingLayout s.size M) (l : Layout s.size M extra)
    (d fuel : ℕ) (mem : Memory M w) : Prop :=
  Describes table mem s.edges ∧ ∃ k, k + fuel = d + 1 ∧ Layer s starts k l.marks mem ∧
    ((mem l.flag).val = 0 ↔ 0 < k ∧ ∀ i, Wave s starts k i → Wave s starts (k - 1) i)

private theorem reaches (backend : l.Scatter rule P w) (width : M ≤ 2 ^ w)
    (lanes : s.size * 3 ≤ P) (size : 2 ≤ s.size)
    (safe : Disjoint l.cells table.descriptorCells) (budget : d ≤ s.size)
    (complete : ∀ i, Marked s starts i → Wave s starts d i)
    (init : Invariant s starts table l d (d + 1) mem) :
    ((l.step table backend).whileWithin (s.size + 1) (.readAt l.flag)).FramedSpec rule mem
      l.cells ((⟨3, 3, M + 1⟩ : Usage).loopLimit (stepLimit s.size M backend.limit) (d + 1))
      (fun m => ∀ i, (m (l.marks.cell i)).val = 0 ↔ Marked s starts i) := by
  refine (Program.FramedSpec.whileRead l.flag (Fin.val_lt_of_le _ width)
    (Invariant := Invariant s starts table l d) (p := l.step table backend) (rule := rule)
    (left := l.cells) (body := stepLimit s.size M backend.limit) ?_ ?_
    (Nat.succ_le_succ budget) init).map ?_
  · rintro m ⟨_, k, eq, _, flag⟩
    have same : k = d + 1 := by omega
    subst k
    exact flag.mpr ⟨by omega, fun i h => complete i h.marked⟩
  · rintro j m ⟨desc, k, eq, marks, _⟩ _
    refine (l.step_spec backend width lanes size desc marks).withFrame.map ?_
    rintro out ⟨frame, updated, test⟩
    exact ⟨desc.keep frame safe, k + 1, by omega, updated, by simpa using test⟩
  · rintro m ⟨_, ⟨_, k, _, marks, flag⟩, done⟩ i
    obtain ⟨pos, closed⟩ := flag.mp done
    cases k with
    | zero => omega
    | succ k =>
      exact (marks i).2.trans
        ⟨Wave.marked, fun h => ((wave_stable closed).mpr h).next⟩

theorem markFrom_spec (roots : Fin s.size → Fin M) (keep : Fin s.size → Bool)
    (backend : l.Scatter rule P w)
    (width : M ≤ 2 ^ w) (lanes : s.size * 3 ≤ P)
    (size : 2 ≤ s.size)
    (safe : Disjoint l.cells table.descriptorCells) (desc : Describes table mem s.edges)
    (seeded : ∀ i, (mem (roots i)).val = i.val ↔ starts i)
    (cover : ∀ i, Marked s starts i → Wave s starts d i)
    (bits : ∀ i, keep i = true ↔ Marked s starts i) :
    (l.markFrom table roots backend).FramedSpec rule mem l.cells
      (markLimit s.size M d backend.limit)
      (fun m => ∀ i, (m (l.marks.cell i)).val = (keep i).toNat) := by
  have workers : s.size ≤ P := by omega
  have one : WordRAM.Fits w 1 := size.trans (l.marks.length_le.trans width)
  have setup := l.seed roots width one workers seeded rule
  refine setup.withFrame.seqWithin Set.Subset.rfl ?_
  rintro m ⟨frame, marks⟩
  have inFlags : l.flag ∈ Set.range l.flags.cell := Set.mem_range_self _
  have store := storeWord_spec (show 1 ≤ P by omega) l.flag 1 m
    (Fin.val_lt_of_le _ width) one rule
  refine store.withFrame.seqWithin (Set.singleton_subset_iff.mpr (l.flags_in inFlags)) ?_
  rintro mid ⟨writes, flag⟩
  have ch := writes.mono (Set.singleton_subset_iff.mpr inFlags)
  let depth := min d s.size
  have complete (i) (h : Marked s starts i) : Wave s starts depth i := by
    rcases le_total d s.size with le | le
    · simpa only [depth, min_eq_left le] using cover i h
    · simpa only [depth, min_eq_right le] using h.wave_size
  have init : Invariant s starts table l depth (depth + 1) mid :=
    ⟨desc.keep (frame.trans (ch.mono l.flags_in)) safe, 0, by omega,
      marks.keep ch l.sep_flag_mark.symm, by simp [flag]⟩
  have test := l.reaches backend width lanes size safe (min_le_right _ _) complete init
  have cost := Usage.loopLimit_mono (g := ⟨3, 3, M + 1⟩)
    (b := stepLimit s.size M backend.limit) le_rfl le_rfl (Nat.succ_le_succ (min_le_left d s.size))
  refine (test.mono Set.Subset.rfl cost (fun _ => id)).seqWithin Set.Subset.rfl ?_
  intro last complete
  have eval (i) : Evaluates last (l.invert i) (keep i).toNat 4 2 := by
    have run := (Evaluates.readAt last (l.marks.cell i) (Fin.val_lt_of_le _ width)).equal
      (.literal last (WordRAM.fits_zero w)) one
    cases eq : keep i <;> simpa [complete i, ← bits, eq] using! run
  exact (l.marks.write_spec workers (fun _ => Fin.val_lt_of_le _ width) eval rule).mono
    l.marks_in le_rfl (fun _ => id)

end Marking.Layout

end Cslib.LambdaCalculus.HindleyMilner
