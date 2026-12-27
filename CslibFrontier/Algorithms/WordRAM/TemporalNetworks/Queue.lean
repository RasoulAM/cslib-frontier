/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.NextLink
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# The unfinished links and those under way

`STNU.rounds` keeps the unfinished links and a stack of links under way. In memory, a mark is
nonzero if its link is unfinished, and the stack is an array of the answers `linkWord`, with the
last link at the end.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.pickProg_spec`: the link of the next round.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.advanceProg_spec`: the changes after a round.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_pickProg` and
  `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_advanceProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks

variable {n m : ℕ}

/-- The marks at `todoB` and the array at `stackB` hold the unfinished links and the stack. -/
structure HoldsQueue (todoB stackB : ℕ) (todo stack : List (Fin m)) (mem : ℕ → ℕ) : Prop where
  todo : todo = (List.finRange m).filter fun j : Fin m => mem (todoB + j) ≠ 0
  stack (i : ℕ) (hi : i < stack.length) : mem (stackB + i) = linkWord stack.reverse[i]?

theorem HoldsQueue.congr {todoB stackB : ℕ} {todo stack : List (Fin m)} {mem mem' : ℕ → ℕ}
    (h : HoldsQueue todoB stackB todo stack mem)
    (h₁ : ∀ j : Fin m, mem' (todoB + j) = mem (todoB + j))
    (h₂ : ∀ i < stack.length, mem' (stackB + i) = mem (stackB + i)) :
    HoldsQueue todoB stackB todo stack mem' :=
  ⟨by simpa only [h₁] using h.todo, fun i hi => (h₂ i hi).trans (h.stack i hi)⟩

/-! ### The link of the next round -/

private def predProg (depth : ℕ) : Memory.Prog ℕ :=
  if depth = 0 then pure 0 else pure (depth - 1)

private theorem realizes_predProg :
    Realizes .exact predProg WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 1)
      (fun _ _ => 0) := by
  unfold predProg
  realize
  omega

private theorem predProg_eq (depth : ℕ) : predProg depth = pure (depth - 1) := by
  unfold predProg
  split_ifs with h
  · rw [h]
  · rfl

/-- What the choice of the next link reads. -/
structure PickArgs where
  /-- The address of the marks of the unfinished links. -/
  todo : ℕ
  /-- The address of the stack. -/
  stack : ℕ
  /-- The number of links. -/
  count : ℕ
  /-- The height of the stack. -/
  depth : ℕ

/-- The four words of `PickArgs`. -/
word_enc_structure pickArgsWords : PickArgs where
  todo : wordWords,
  stack : wordWords,
  count : wordWords,
  depth : wordWords

instance : WordEncoding PickArgs := ⟨4, pickArgsWords⟩

/-- The link on top of the stack, or the first unfinished one if the stack is empty. -/
def pickProg : PickArgs → Memory.Prog ℕ
  | ⟨todo, stack, count, depth⟩ => do
    let e ← predProg depth
    let v ← Memory.read (stack + e)
    if depth = 0 then firstTodoProg (todo, count) else pure v

/-- What the machine code of `pickProg` needs. -/
def pickSafe (w : ℕ) : PickArgs → Memory.State → Prop
  | ⟨todo, stack, count, depth⟩, s => stack + (depth - 1) < s.frontier ∧ Fits w 1 ∧
      firstTodoSafe w (todo, count) s

/-- Uniform `Realizes .exact` certificate for `pickProg`. -/
theorem realizes_pickProg :
    Realizes .exact pickProg WordEncoding.encode WordEncoding.encode pickSafe (fun _ _ => 0) := by
  unfold pickProg
  realize [realizes_predProg, realizes_firstTodoProg]
  all_goals
    obtain ⟨todo, stack, count, depth⟩ := d
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hfr := hmem.frontier_fits
    try simp only [predProg_eq, client_simps]
    first | exact h₂ | exact h₃ | exact hfr.of_le h₁.le

/-- **The link of the next round** is the first one of the stack and the unfinished links. -/
theorem pickProg_spec {w todoB stackB cap : ℕ} {todo stack : List (Fin m)} {s : Memory.State}
    (h : HoldsQueue todoB stackB todo stack s.mem) (hlen : stack.length ≤ cap + 1)
    (htodo : todoB + m ≤ s.frontier) (hstack : stackB + cap < s.frontier) (hm : Fits w (m + 1)) :
    let x : PickArgs := ⟨todoB, stackB, m, stack.length⟩
    pickSafe w x s ∧
      Memory.FramedTriple w s (pickProg x) (m + 1) ∅ fun r t =>
        r = linkWord (stack ++ todo).head? ∧ t = s := by
  intro x
  obtain ⟨hsafe, hfirst⟩ := firstTodoProg_spec (w := w) (s := s) htodo hm
  refine ⟨⟨by omega, hm.of_le (by omega), hsafe⟩, ?_⟩
  unfold pickProg
  dsimp only [x]
  rw [predProg_eq]
  refine .read_bind (by omega) ?_
  cases stack with
  | nil =>
    refine hfirst.mono le_rfl fun r t ⟨hr, ht⟩ => ⟨?_, ht⟩
    rw [hr, h.todo, List.nil_append, List.head?_filter]
  | cons k l =>
    refine .pure ⟨?_, rfl⟩
    have := h.stack l.length (by simp)
    simpa using this

/-! ### After a round -/

/-- What the end of a round reads and writes. -/
structure QueueArgs where
  /-- The test for the links that block. -/
  test : BlockingArgs
  /-- The address of the stack. -/
  stack : ℕ
  /-- The number of links. -/
  count : ℕ

/-- The six words of `QueueArgs`. -/
word_enc_structure queueArgsWords : QueueArgs where
  test : blockingArgsWords,
  stack : wordWords,
  count : wordWords

instance : WordEncoding QueueArgs := ⟨6, queueArgsWords⟩

private def updateProg : (ℕ × ℕ) × (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((todo, stack), (k, e), j) =>
    if j = 0 then do
      Memory.write (todo + (k - 1)) 0
      pure e
    else do
      Memory.write (stack + e) k
      Memory.write (stack + e + 1) j
      pure (e + 2)

private def updateSafe (w : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((todo, stack), (k, e), _), s =>
    1 ≤ k ∧ todo + (k - 1) < s.frontier ∧ stack + e + 1 < s.frontier ∧ Fits w (e + 2)

private theorem realizes_updateProg :
    Realizes .exact updateProg WordEncoding.encode WordEncoding.encode updateSafe
      (fun _ _ => 0) := by
  unfold updateProg
  realize
  all_goals
    obtain ⟨⟨todo, stack⟩, ⟨k, e⟩, j⟩ := d
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    have hfr := hmem.frontier_fits
    dsimp only at *
    first | omega | exact hfr.of_le (by omega)

/-- After a round for the link with the answer `k`, put the first link that blocks it on the stack,
or finish the link if there is none. The answer is the new height of the stack. -/
def advanceProg : QueueArgs × ℕ × ℕ → Memory.Prog ℕ
  | (⟨test, stack, count⟩, k, depth) => do
    let j ← blockingProg (test, count)
    let e ← predProg depth
    updateProg ((test.todo, stack), (k, e), j)

/-- What the machine code of `advanceProg` needs. -/
def advanceSafe (w : ℕ) : QueueArgs × ℕ × ℕ → Memory.State → Prop
  | (⟨test, stack, count⟩, k, depth), s =>
    blockingSafe w (test, count) s ∧ Fits w 1 ∧
      updateSafe w ((test.todo, stack), (k, depth - 1),
        (Memory.spec 0).clientResult s (blockingProg (test, count)))
        ((Memory.spec 0).clientState s (blockingProg (test, count)))

/-- Uniform `Realizes .exact` certificate for `advanceProg`. -/
theorem realizes_advanceProg :
    Realizes .exact advanceProg WordEncoding.encode WordEncoding.encode advanceSafe
      (fun _ _ => 0) := by
  unfold advanceProg
  realize [realizes_blockingProg, realizes_predProg, realizes_updateProg]
  all_goals
    obtain ⟨⟨⟨todo, links, row, g⟩, stack, count⟩, k, depth⟩ := d
    obtain ⟨h₁, h₂, h₃⟩ := h
    try simp only [predProg_eq, client_simps]
    first | exact h₁ | exact h₂ | exact h₃

/-- **After a round** for `k`, the marks and the stack are those of `STNU.rounds`. -/
theorem advanceProg_spec {w todoB stackB cap links row : ℕ} {N : STNU (Fin n) (Fin m) ℤ}
    {d : Fin n → WithTop ℤ} {g : ℤ} {todo stack : List (Fin m)} {k : Fin m} {s : Memory.State}
    (h : HoldsQueue todoB stackB todo stack s.mem) (hk : stack = [] ∨ stack = k :: stack.tail)
    (hlen : stack.tail.length < cap)
    (hact : ∀ j : Fin m, s.mem (links + 7 * j + 1) = N.act j)
    (hrow : ∀ p : Fin n, s.mem (row + 3 * p + 2) = Signed.encodeDist (d p))
    (hts : todoB + m ≤ stackB) (hstack : stackB + cap < s.frontier)
    (hlinks : links + 7 * m ≤ s.frontier) (hrowf : row + 3 * n ≤ s.frontier)
    (hm : Fits w (m + cap + 2)) :
    let x : QueueArgs × ℕ × ℕ := (⟨⟨todoB, links, row, Signed.encode g⟩, stackB, m⟩,
      (k : ℕ) + 1, stack.length)
    let q := match todo.find? fun j => d (N.act j) < (g : WithTop ℤ) with
      | none => (todo.erase k, stack.tail)
      | some j => (todo, j :: k :: stack.tail)
    advanceSafe w x s ∧
      Memory.FramedTriple w s (advanceProg x) (3 * m + 2) (Set.Icc todoB (stackB + cap)) fun r t =>
        r = q.2.length ∧ HoldsQueue todoB stackB q.1 q.2 t.mem ∧ t.frontier = s.frontier := by
  intro x q
  have hkm := k.isLt
  obtain ⟨hsafe, hblock⟩ := blockingProg_spec (w := w) (s := s) (N := N) (d := d) (g := g)
    (todo := todoB) hact hrow (by omega) hlinks hrowf (hm.of_le (by omega))
  have hfind : ((List.finRange m).find? fun j : Fin m =>
      s.mem (todoB + j) ≠ 0 ∧ d (N.act j) < (g : WithTop ℤ)) =
      todo.find? fun j => d (N.act j) < (g : WithTop ℤ) := by
    rw [h.todo, List.find?_filter]
    simp only [Bool.decide_and, Bool.decide_eq_true]
  rw [hfind] at hblock
  obtain ⟨-, -, -, hr, hs⟩ := framedTriple_iff_realization.mp hblock
  have hdepth : stack.length - 1 = stack.tail.length := by simp
  have htail : stack.length ≤ stack.tail.length + 1 := by simp; omega
  refine ⟨⟨hsafe, hm.of_le (by omega), ?_⟩, ?_⟩
  · rw [hs]
    exact ⟨by omega, by dsimp only; omega, by omega, hm.of_le (by omega)⟩
  unfold advanceProg
  dsimp only [x]
  rw [predProg_eq]
  refine .bind_same ((hblock.frame_mono (Set.empty_subset _)).mono le_rfl fun j t ⟨hj, ht⟩ => ?_)
  subst hj ht
  -- The part of the stack under the top.
  have hunder (i : ℕ) (hi : i < stack.tail.length) :
      t.mem (stackB + i) = linkWord stack.tail.reverse[i]? := by
    rcases hk with hk | hk
    · simp [hk] at hi
    · rw [h.stack i (by omega), hk, List.reverse_cons, List.tail_cons,
        List.getElem?_append_left (by simpa using hi)]
  simp only [q]
  cases todo.find? fun j => d (N.act j) < (g : WithTop ℤ) with
  | none =>
    refine .write_bind_of_mem (c := 1) (by omega) (hm.of_le (by omega))
      (by rw [Set.mem_Icc]; omega) (.pure ⟨by omega, ⟨?_, fun i hi => ?_⟩, rfl⟩)
    · have hnd : todo.Nodup := h.todo ▸ (List.nodup_finRange m).filter _
      rw [hnd.erase_eq_filter]
      conv_lhs => rw [h.todo]
      rw [List.filter_filter]
      refine List.filter_congr fun j _ => ?_
      by_cases hjk : j = k
      · simp [hjk]
      · have : (j : ℕ) ≠ k := Fin.val_ne_of_ne hjk
        have hne : Function.update t.mem (todoB + ((k : ℕ) + 1 - 1)) 0 (todoB + j) =
            t.mem (todoB + j) := Function.update_of_ne (by omega) _ _
        simp only [hne]
        simp [hjk]
    · exact (Function.update_of_ne (by omega) _ _).trans (hunder i hi)
  | some j =>
    have hjm := j.isLt
    refine .write_bind_of_mem (c := 1) (by omega) (hm.of_le (by omega))
      (by rw [Set.mem_Icc]; omega) (.write_bind_of_mem (c := 0) (by dsimp only; omega)
        (hm.of_le (by simp only [linkWord]; omega)) (by rw [Set.mem_Icc]; omega)
        (.pure ⟨by simp, ⟨?_, fun i hi => ?_⟩, rfl⟩))
    · refine h.todo.trans (List.filter_congr fun l _ => ?_)
      have := l.isLt
      simp only [Function.update_of_ne
        (show todoB + (l : ℕ) ≠ stackB + (stack.length - 1) + 1 by omega),
        Function.update_of_ne (show todoB + (l : ℕ) ≠ stackB + (stack.length - 1) by omega)]
    · dsimp only at hi ⊢
      simp only [List.length_cons] at hi
      rcases lt_trichotomy i stack.tail.length with hi' | hi' | hi'
      · simp only [Function.update_of_ne
          (show stackB + i ≠ stackB + (stack.length - 1) + 1 by omega),
          Function.update_of_ne (show stackB + i ≠ stackB + (stack.length - 1) by omega)]
        rw [hunder i hi', List.reverse_cons, List.reverse_cons, List.append_assoc,
          List.getElem?_append_left (by simpa using hi')]
      · rw [Function.update_of_ne (by omega),
          show stackB + i = stackB + (stack.length - 1) by omega, Function.update_self, hi']
        simp [linkWord]
      · obtain rfl : i = stack.tail.length + 1 := by omega
        rw [show stackB + (stack.tail.length + 1) = stackB + (stack.length - 1) + 1 by omega,
          Function.update_self]
        simp

end Cslib.Algorithms.WordRAM.TemporalNetworks
