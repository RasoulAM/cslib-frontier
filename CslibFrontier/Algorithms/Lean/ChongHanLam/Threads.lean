/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Phase
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.ChongHanLam.Preservation

/-!
# Chong–Han–Lam threads compute the minimum spanning forest

[ChongHanLam2001] compute stage `i` of Borůvka's algorithm by thread `i`, which runs
`⌊log₂ i⌋` phases (§3.2). After phase `j` the thread has received the reports of the
threads `1` to `reach i j = i - i / 2 ^ j`, and its lists have at most
`cap i j = 2 ^ (i / 2 ^ j) - 1` entries. After the last phase it has received the reports
`1` to `i - 1` (`reach_log`), its lists have at most one entry (`cap_log`), and it reports.

`report i` is what thread `i` reports, defined by recursion on the thread: thread `i` reads
the reports of the threads before it. For distinct weights, on a graph without loops and
parallel edges, the lists of every thread satisfy the requirements of §4 after every phase,
so the reports are stages of Borůvka's algorithm, and on a finite graph the first
`⌊log₂ |V|⌋` of them are the minimum spanning forest.

This is the correctness of the paper's algorithm ([ChongHanLam2001], §4 and §5.4). It
says nothing about time or processors. Besides the deviations of the requirements and of
the phase, stated in their files, there are two here: the paper drops a merged list with
more than `c ^ 2` entries, and here the test is a parameter `bound` with
`c ^ 2 ≤ bound c`; the paper does not state that the graph has no loops and no parallel
edges. These restrictions apply to the staging theorem. The no-circuit lemma below needs
only that the received edges form a forest.

## Main definitions

* `Cslib.Algorithms.ChongHanLam.reach`, `Cslib.Algorithms.ChongHanLam.cap`: the schedule
  of a thread, the last report it has received and the length bound of its lists.
* `Cslib.Algorithms.ChongHanLam.lists`: the lists of thread `i` after each phase.
* `Cslib.Algorithms.ChongHanLam.report`: the reports of the threads.

## Main results

* `Cslib.Algorithms.ChongHanLam.requirements_report`: the lists of a thread satisfy the
  requirements after every phase.
* `Cslib.Algorithms.ChongHanLam.isStaged_report`: the reports are Borůvka stages.
* `Cslib.Algorithms.ChongHanLam.not_joins_of_mem_full_lists`: when the reports received form a
  forest, no full edge closes a circuit with the groups and the other full edges.
* `Cslib.Algorithms.ChongHanLam.upTo_report_eq_msf`: the first `⌊log₂ |V|⌋` reports are
  the minimum spanning forest.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §3.2, §4 and §5.4.
-/

public section

namespace Cslib.Algorithms.ChongHanLam

open Cslib.Multigraph

/-- The last report thread `i` has received after phase `j`: the paper's `a_j`. -/
@[expose] def reach (i j : ℕ) : ℕ := i - i / 2 ^ j

/-- The length bound on the lists of thread `i` after phase `j`. -/
@[expose] def cap (i j : ℕ) : ℕ := 2 ^ (i / 2 ^ j) - 1

/-- Before the first phase a thread has received no report. -/
@[simp] theorem reach_zero (i : ℕ) : reach i 0 = 0 := by simp [reach]

/-- The length bound of a thread is one less than a power of two. -/
theorem cap_add_one (i j : ℕ) : cap i j + 1 = 2 ^ (i / 2 ^ j) :=
  Nat.sub_add_cancel Nat.one_le_two_pow

/-- After phase `j` of thread `i`, `i / 2 ^ j` reports remain up to and including the
thread's own. -/
theorem sub_reach (i j : ℕ) : i - reach i j = i / 2 ^ j :=
  Nat.sub_sub_self (Nat.div_le_self i _)

/-- A thread receives more reports with every phase. -/
theorem reach_mono (i : ℕ) {j j' : ℕ} (h : j ≤ j') : reach i j ≤ reach i j' :=
  Nat.sub_le_sub_left
    (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (Nat.two_pow_pos j)) i

private theorem div_pow_log {i : ℕ} (hi : i ≠ 0) : i / 2 ^ Nat.log 2 i = 1 :=
  Nat.div_eq_of_lt_le (by simpa using Nat.pow_log_le_self 2 hi)
    (by simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) i)

/-- After its last phase, thread `i` has received the reports `1` to `i - 1`. -/
theorem reach_log (i : ℕ) : reach i (Nat.log 2 i) = i - 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  · rw [reach, div_pow_log hi.ne']

/-- After its last phase, the lists of a thread have at most one entry. -/
theorem cap_log {i : ℕ} (hi : i ≠ 0) : cap i (Nat.log 2 i) = 1 := by
  rw [cap, div_pow_log hi]
  rfl

variable {V E W : Type*} [LinearOrder W]

section Definitions

variable (ends : E → Sym2 V) (w : E → W) (S : Finset E) (bound : ℕ → ℕ)

/-- The lists of thread `i` after phase `j`, given the reports `B`. Phase `j + 1` receives
the reports `reach i j + 1` to `reach i (j + 1)`, drops the merged lists with more than
`bound (cap i j)` entries and cuts the lists to `cap i (j + 1)` entries. The paper has
`bound c = c ^ 2`. -/
noncomputable def lists (B : ℕ → Set E) (i : ℕ) : ℕ → State V E W
  | 0 => initial ends w S (cap i 0)
  | j + 1 => step ends w (lists B i j) (between B (reach i j) (reach i (j + 1)))
      (bound (cap i j)) (cap i (j + 1))

/-- What thread `i` of [ChongHanLam2001] reports: the edges stored below the threshold of
their list after the last phase, where the thread receives the reports of the threads
before it (`report_eq`). -/
noncomputable def report (i : ℕ) : Set E :=
  output w (lists ends w S bound (fun k => if _ : k < i then report k else ∅) i (Nat.log 2 i))
termination_by i

end Definitions

variable {ends : E → Sym2 V} {w : E → W} {S : Finset E} {bound : ℕ → ℕ}

/-- Before the first phase, the lists of thread `i` are the lists of Phase 0. -/
theorem lists_zero (B : ℕ → Set E) (i : ℕ) :
    lists ends w S bound B i 0 = initial ends w S (cap i 0) := by
  rw [lists]

/-- Phase `j + 1` of thread `i` is one phase on the lists after phase `j`. -/
theorem lists_succ (B : ℕ → Set E) (i j : ℕ) :
    lists ends w S bound B i (j + 1) =
      step ends w (lists ends w S bound B i j) (between B (reach i j) (reach i (j + 1)))
        (bound (cap i j)) (cap i (j + 1)) := by
  rw [lists]

/-- The lists of thread `i` after phase `j` depend only on the reports `1` to
`reach i j`. -/
theorem lists_congr {B B' : ℕ → Set E} (i : ℕ) {j : ℕ}
    (h : ∀ k, 0 < k → k ≤ reach i j → B k = B' k) :
    lists ends w S bound B i j = lists ends w S bound B' i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [lists, ih fun k h0 hk => h k h0 (hk.trans (reach_mono i j.le_succ)),
      between_congr fun k hak hkb => h k (Nat.zero_lt_of_lt hak) hkb]

/-- Thread `i` reports the edges stored below the threshold of their list after its last
phase, where the phases receive the reports of the threads. -/
theorem report_eq (i : ℕ) :
    report ends w S bound i =
      output w (lists ends w S bound (report ends w S bound) i (Nat.log 2 i)) := by
  rw [report, lists_congr i fun k h0 hk => ?_]
  have hlt : k < i := by
    rw [reach_log] at hk
    omega
  simp only [hlt, ↓reduceDIte]

/-- The lists of thread `i` satisfy the requirements after phase `j`, when the reports the
thread has received by then are Borůvka stages. -/
private theorem requirements_lists (hw : Function.Injective w)
    (hloop : ∀ e ∈ S, ¬(ends e).IsDiag) (hpar : Set.InjOn ends S)
    (hb : ∀ c, c ^ 2 ≤ bound c) {B : ℕ → Set E} (i j : ℕ)
    (hB : IsStaged ends w S B (reach i j)) :
    Requirements ends w S (2 ^ i) (upTo B (reach i j)) (cap i j)
      (lists ends w S bound B i j) := by
  induction j with
  | zero =>
    rw [reach_zero, upTo_zero]
    exact requirements_initial hw hloop hpar (by rw [cap_add_one]; simp)
  | succ j ih =>
    have hle := reach_mono i j.le_succ
    have h := hB.requirements_step (i := i) (m := bound (cap i j)) hw hle
      (by rw [sub_reach]; exact ih (hB.mono hle)) (by rw [sub_reach]; exact hb _)
    rwa [sub_reach] at h

/-- **The threads compute Borůvka stages.** On a graph without loops and parallel edges
and with distinct weights, the reports of the first `n` threads are stages of
[ChongHanLam2001], procedure Iterative-MST, when the length test has `c ^ 2 ≤ bound c`. -/
theorem isStaged_report (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) (hb : ∀ c, c ^ 2 ≤ bound c) (n : ℕ) :
    IsStaged ends w S (report ends w S bound) n := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    have hreach : reach (n + 1) (Nat.log 2 (n + 1)) = n := reach_log (n + 1)
    have hreq := requirements_lists (bound := bound) hw hloop hpar hb (n + 1)
      (Nat.log 2 (n + 1)) (hreach ▸ ih)
    rw [hreach, cap_log n.succ_ne_zero] at hreq
    exact hreq.isStaged_succ ih (report_eq (n + 1))

/-- **The lists of a thread satisfy the requirements.** On a graph without loops and
parallel edges and with distinct weights, when the length test has `c ^ 2 ≤ bound c`,
after phase `j` of thread `i` the lists satisfy R1 to R5 for the forest of the reports `1`
to `reach i j`, with length bound `cap i j` ([ChongHanLam2001], §4 and §5). Thread `i`
stops after phase `⌊log₂ i⌋`; the statement holds for every `j`. -/
theorem requirements_report (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) (hb : ∀ c, c ^ 2 ≤ bound c) (i j : ℕ) :
    Requirements ends w S (2 ^ i) (upTo (report ends w S bound) (reach i j)) (cap i j)
      (lists ends w S bound (report ends w S bound) i j) :=
  requirements_lists hw hloop hpar hb i j (isStaged_report hw hloop hpar hb _)

/-- **The minimum spanning forest by concurrent threads.** On a finite graph without loops
and parallel edges and with distinct weights, the reports of the first `n` threads are the
minimum spanning forest once `2 ^ (n + 1)` exceeds the number of vertices, when the length
test has `c ^ 2 ≤ bound c` ([ChongHanLam2001], §2, §4 and §5.4). -/
theorem upTo_report_eq_msf [Finite V] (hw : Function.Injective w)
    (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) (hb : ∀ c, c ^ 2 ≤ bound c) {n : ℕ}
    (hn : Nat.card V < 2 ^ (n + 1)) : upTo (report ends w S bound) n = msf ends w S :=
  (isStaged_report hw hloop hpar hb n).upTo_eq_msf hw hn

/-- **No circuit in a phase.** Suppose the reports received through the next phase form a
forest. No full edge of that phase closes a circuit with the current groups and the other
full edges. Reports may repeat edges. -/
theorem not_joins_of_mem_full_lists {B : ℕ → Set E} {i j : ℕ}
    (hf : IsAcyclic ends (upTo B (reach i (j + 1)))) {e : E}
    (he : e ∈ full ends (lists ends w S bound B i j)
      (between B (reach i j) (reach i (j + 1))))
    {x y : V} (hxy : ends e = s(x, y)) :
    ¬Joins ends ((lists ends w S bound B i j).group ∪
      full ends (lists ends w S bound B i j)
        (between B (reach i j) (reach i (j + 1))) \ {e}) x y := by
  have hgroup (k : ℕ) : (lists ends w S bound B i k).group ⊆ upTo B (reach i k) := by
    induction k with
    | zero =>
      rw [lists_zero, group_initial]
      exact Set.empty_subset _
    | succ k ih =>
      rw [lists_succ, ← upTo_union_between B (reach_mono i k.le_succ)]
      exact Set.union_subset_union ih (fun _ hg => hg.1)
  -- If the edge had already joined its endpoints, the last cleanup could not have
  -- retained both entries.
  have hnot : e ∉ (lists ends w S bound B i j).group := by
    cases j with
    | zero =>
      rw [lists_zero, group_initial]
      exact Set.notMem_empty _
    | succ k =>
      rw [lists_succ] at he ⊢
      obtain ⟨-, hx, hy⟩ := (mem_full_iff hxy).1 he
      obtain ⟨-, -, ht, -⟩ := mem_darts_step.1 hx
      obtain ⟨hy', hs, -⟩ := mem_darts_step.1 hy
      exact fun hg => (mem_cleanedList.1 (mem_truncatedList.1 ht).1).2
        ⟨y, hxy, hy', hs.1, Or.inl (Joins.of_mem hg hxy)⟩
  have ha := hf.mono (hgroup (j + 1))
  rw [lists_succ] at ha
  refine fun hj => isAcyclic_iff.1 ha e (Or.inr he) x y hxy (hj.mono ?_)
  rintro f (hg | ⟨hg, hne⟩)
  · exact ⟨Or.inl hg, fun h => hnot (h ▸ hg)⟩
  · exact ⟨Or.inr hg, hne⟩

end Cslib.Algorithms.ChongHanLam
