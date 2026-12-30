/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Senders
public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Child

/-!
# Terms for the exclusive routing stage

Each lane starts at a cut in a child sample, walks to a candidate, and
tests the upper endpoint of its pivot interval. The payload is the other
cut stored at that pivot. A key need not be in the previous working list
to receive its payload.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links

variable {D R h s i w : ℕ} {A : Layout D R} {S : Image}

/-- A working key holds its cuts in both child samples. -/
@[expose] def cuts (A : Layout D R) (s : ℕ) (b : Bool) : Matrix
  | 0, _ => 0
  | h + 1, i =>
    if A.key i ∈ A.work (h + 1) s (A.node (h + 1) i)
    then cut (child A h s i b) (A.key i) else 0

namespace Route

/-- A pivot needs nonzero rank in the current working list. -/
private def enable (h : ℕ) (j : Sender D) : TableTerm (Column R) :=
  val (.work .rank) (h + 1) j.slot

/-- First key beyond the pivot in the parent list. -/
private def limit (h : ℕ) (j : Sender D) : TableTerm (Column R) :=
  val (.work .link) (h + 1) j.slot

/-- Child cut stored at the pivot. -/
private def pivotCut (h : ℕ) (j : Sender D) (b : Bool) : TableTerm (Column R) :=
  val (.cut b) (h + 1) j.slot

/-- The candidate found within four links of the stored cut. -/
private def candidate (h : ℕ) (j : Sender D) : TableTerm (Column R) :=
  Probe.skip D (col (.sent .link) h) j.offset
    (childNext D h j.slot j.side (pivotCut h j j.side))

/-- The candidate itself serves as the nonzero test if the interval admits it. -/
private def guard (h : ℕ) (j : Sender D) : TableTerm (Column R) :=
  let p := limit h j
  let x := candidate h j
  .ite (enable h j) (.ite p (.ite (.lt x p) x (.lit 0)) x) (.lit 0)

/-- Store the opposite cut at the candidate slot. -/
def job (h : ℕ) (j : Sender D) : TableStore (Column R) :=
  ⟨guard h j, .bin .mod (candidate h j) (.lit D), pivotCut h j (!j.side)⟩

/-- The portion of a snapshot read by a routing lane. -/
structure Ready (S : Image) (A : Layout D R) (s : ℕ) : Prop where
  /-- The geometry. -/
  fixed : Fixed S A
  /-- Working keys, used as pivots. -/
  work : Stores S .work A fun h => A.work h s
  /-- Samples sent to the next level. -/
  sent : Stores S .sent A fun h => A.sent h s
  /-- A pivot's two cuts. -/
  stored : ∀ b, S (.cut b) = cuts A s b

variable (W : Width D w) (H : Ready S A s) (hh : h < R) {j : Sender D}

include W H hh

private theorem enable_eval (j : Sender D) :
    ∃ x, Computes D R w S (enable h j) x ∧ (x ≠ 0 ↔ j.Enabled A h s) :=
  ⟨_, H.work.val W hh j.slot.isLt .rank, count_ne_zero⟩

private theorem limit_eval (en : j.Enabled A h s) :
    Computes D R w S (limit h j)
      (next (A.work (h + 1) s (A.node (h + 1) j.slot)) (A.key j.slot)) :=
  (H.work.val W hh j.slot.isLt .link).congr (ite_eq_left en)

private theorem pivotCut_eval (en : j.Enabled A h s) (b : Bool) :
    Computes D R w S (pivotCut h j b) (cut (child A h s j.slot b) (A.key j.slot)) :=
  (val_eval W S (.cut b) hh j.slot.isLt).congr (by rw [H.stored, cuts]; exact ite_eq_left en)

private theorem candidate_eval (en : j.Enabled A h s) :
    Computes D R w S (candidate h j) (j.candidate A h s) :=
  Probe.skip_eval W (Nat.zero_lt_of_lt j.slot.isLt) (child_link H.sent hh j.slot.isLt j.side)
    (childNext_eval W H.fixed H.sent hh j.slot.isLt
      (pivotCut_eval W H hh en j.side) (fun nz => cut_mem nz)) _

theorem guard_eval (j : Sender D) :
    ∃ x, Computes D R w S (job h j).test x ∧ (x ≠ 0 ↔ j.Selected A h s) := by
  obtain ⟨e, test, iff⟩ := enable_eval W H hh j
  simp only [job, guard]
  by_cases en : j.Enabled A h s
  · have p := limit_eval W H hh en
    have x := candidate_eval W H hh en
    have ht := iff.2 en
    by_cases endp : next (A.work (h + 1) s (A.node (h + 1) j.slot)) (A.key j.slot) = 0
    · exact ⟨_, test.yes ht (p.no endp x), by simp [Sender.Selected, en, owns, endp]⟩
    by_cases lt : j.candidate A h s <
        next (A.work (h + 1) s (A.node (h + 1) j.slot)) (A.key j.slot)
    · exact ⟨_, test.yes ht (p.yes endp ((x.lt p).yes (by simp [lt]) x)),
        by simp [Sender.Selected, en, owns, endp, lt]⟩
    exact ⟨_, test.yes ht (p.yes endp ((x.lt p).no (ite_eq_right lt) (.lit (WordRAM.fits_zero w)))),
      by simp [Sender.Selected, owns, endp, lt]⟩
  · exact ⟨_, test.no (not_not.1 (mt iff.1 en)) (.lit (WordRAM.fits_zero w)),
      by simp [Sender.Selected, en]⟩

theorem index_eval (sel : j.Selected A h s) :
    Computes D R w S (job h j).index (j.candidate A h s % D) :=
  (candidate_eval W H hh sel.1).bin (op := .mod) (.lit W.size)
    (W.index (Sender.destination sel hh).1)

theorem payload_eval (sel : j.Selected A h s) :
    Computes D R w S (job h j).data (Sender.seed A h s (j.candidate A h s % D)) :=
  (pivotCut_eval W H hh sel.1 (!j.side)).congr (Sender.payload_eq sel hh).symm

omit W H hh in
theorem job_bound (h : ℕ) (j : Sender D) :
    (job h j : TableStore (Column R)).Bounded mergeSteps mergeRegs := by
  have offsets : j.offset.val = 0 ∨ j.offset.val = 1 ∨ j.offset.val = 2 ∨ j.offset.val = 3 :=
    by omega
  rcases offsets with e | e | e | e <;> cases eq : j.side <;>
    simp only [TableStore.Bounded, TableTerm.unconditional, TableTerm.offsetSteps,
      job, guard, enable, limit, candidate, e, eq, childNext,
      childHead, pivotCut, Probe.start, Probe.skip, Probe.read, val, TableTerm.steps,
      TableTerm.registers, ↓reduceIte, Bool.false_eq_true] <;> decide

end Route

end Cslib.PRAM.Segmented
