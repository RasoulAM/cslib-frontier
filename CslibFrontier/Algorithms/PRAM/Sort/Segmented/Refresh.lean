/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Cross
import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Sampling

/-!
# Refreshing child cuts

The old and new samples need not be nested. To find a new cut we first
move back to the last new sample at or below the old cut. At most four
new sample links then lead to the desired cut.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links

variable {D R h s i w x : ℕ} {A : Layout D R} {S : Image} {n : Node}
  {p : TableTerm (Column R)}

/-- The cut in the old sample is the key itself on its own side. -/
private def prior (b c : Bool) (h i : ℕ) : TableTerm (Column R) :=
  if b = c then val .key h i else val .cross (h + 1) i

/-- The new working cut at an old sample key. At a leaf the list never changes. -/
private def workCut (D h : ℕ) (p : TableTerm (Column R)) : TableTerm (Column R) :=
  if h = 0 then p else .ite p (.max (Probe.read D (col (.cut false) h) p)
    (Probe.read D (col (.cut true) h) p)) (.lit 0)

/-- Back up from that working cut to the new sample. -/
private def rewind (D s h : ℕ) (p : TableTerm (Column R)) : TableTerm (Column R) :=
  let cut := workCut D h p
  if stride h (s + 1) = 1 then cut else probeSample (D := D) (s + 1) h .back cut

/-- The key from which to advance in the new sample. -/
@[expose] def starts (A : Layout D R) (s : ℕ) (b : Bool) : Matrix
  | 0, _ => 0
  | h + 1, i => if A.key i ∈ A.work (h + 1) (s + 1) (A.node (h + 1) i)
    then cut (child A h (s + 1) i b) (cut (child A h s i b) (A.key i)) else 0

/-- New starting cuts at the keys of the new working list. -/
def startTerm (D s : ℕ) (b : Bool) : ℕ → ℕ → TableTerm (Column R)
  | 0, _ => .lit 0
  | h + 1, i => .ite (val (.work .rank) (h + 1) i)
      (bySide h i fun c => rewind D s h (prior b c h i)) (.lit 0)

/-- The final forward search in the new sample. -/
def refreshTerm (D : ℕ) (b : Bool) : ℕ → ℕ → TableTerm (Column R)
  | 0, _ => .lit 0
  | h + 1, i => .ite (val (.work .rank) (h + 1) i)
      (walkChild D h i b 4 (val (.cut b) (h + 1) i)) (.lit 0)

variable (W : Width D w) (G : Fixed S A) (C : S .cross (h + 1) = crosses A s (h + 1))
  (K : ∀ b, S (.cut b) = cuts A s b) (U : Stores S .work A fun h => A.work h (s + 1))

include W G C in
private theorem prior_eval (hh : h < R) (hi : i < D)
    (hx : A.key i ∈ A.sent h s (A.node h i)) (b : Bool) :
    Computes D R w S (prior b (A.side h i) h i) (cut (child A h s i b) (A.key i)) := by
  unfold prior
  by_cases he : b = A.side h i
  · rw [ite_eq_left he, he, child, A.node_eq, cut_self hx]
    exact (val_eval W S _ hh.le hi).congr (by rw [G.key])
  · have eq : b = !(A.side h i) := by revert he; cases b <;> cases A.side h i <;> decide
    rw [ite_eq_right he, eq]
    exact readCross W C hh hi hx

include K in
private theorem cut_reads (hn : n.Fits R (h + 1)) (b : Bool) :
    Reads D (view S) (col (.cut b) (h + 1) : Column R)
      (A.sent (h + 1) s n) (cut (A.sent h s (n.child b))) := by
  intro x hx
  obtain ⟨_, he, eq⟩ := A.key_of_mem hn (A.sent_all _ _ _ hx)
  rw [lookup S _ hn.height, K, cuts, child, he, eq, ite_eq_left (A.sent_sub _ _ _ hx)]

include W K in
private theorem workCut_eval (hn : n.Fits R h) (pos : 0 < D)
    (hp : Computes D R w S p x) (hx : x ≠ 0 → x ∈ A.sent h s n) :
    Computes D R w S (workCut D h p) (cut (A.work h (s + 1) n) x) := by
  cases h with
  | zero =>
    by_cases he : x = 0
    · subst x; rw [cut_zero]; exact hp
    have mem := A.sent_sub _ _ _ (hx he)
    rw [A.work_done _ _ (Nat.zero_le s)] at mem
    rw [A.work_done _ _ (Nat.zero_le _), cut_self mem]
    exact hp
  | succ h =>
    rw [workCut, ite_eq_right (Nat.succ_ne_zero _)]
    by_cases he : x = 0
    · rw [he, cut_zero]
      exact hp.no he (.lit (WordRAM.fits_zero w))
    rw [A.work_step _ _ _ false, cut_union]
    exact hp.yes he (TableTerm.Computes.max
      (Probe.read_eval W pos (cut_reads K hn false) hp (hx he))
      (Probe.read_eval W pos (cut_reads K hn true) hp (hx he)))

include W K U in
private theorem rewind_eval (hn : n.Fits R h) (pos : 0 < D)
    (hp : Computes D R w S p x) (hx : x ≠ 0 → x ∈ A.sent h s n) :
    Computes D R w S (rewind D s h p) (cut (A.sent h (s + 1) n) x) := by
  have e := workCut_eval W K hn pos hp hx
  rw [rewind]
  dsimp only
  split
  · rename_i one
    rwa [A.sent_of_stride_one _ one]
  refine (Probe.scan_eval W pos (U.back hn (A.work_sub ..)) (U.rank hn (A.work_sub ..))
    (fun _ _ he => cut_mem he) (stride_pos h (s + 1)) (stride_le_four h (s + 1)) e
    (fun he => cut_mem he) 4).congr ?_
  exact (cut_sample _ _ _ (stride_le_four h (s + 1))).symm

private theorem start_cost (D R s h i : ℕ) (b : Bool) :
    (startTerm D s b h i : TableTerm (Column R)).steps ≤ mergeSteps ∧
      (startTerm D s b h i : TableTerm (Column R)).registers ≤ mergeRegs := by
  cases h with
  | zero => simp [startTerm, TableTerm.steps, TableTerm.registers]
  | succ h =>
    by_cases hz : h = 0 <;> cases b <;> by_cases hs : stride h (s + 1) = 1 <;>
      simp only [startTerm, rewind, hs, ↓reduceIte] <;>
      simp only [workCut, hz, probeSample, Probe.scan, Probe.read, val,
        prior, bySide, TableTerm.max, TableTerm.steps, TableTerm.registers, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false] <;> decide

include W G K U in
theorem startTerm_eval (C : S .cross h = crosses A s h) (hh : h ≤ R) (hi : i < D) (b : Bool) :
    Produces D R w S (startTerm D s b h i) (starts A s b h i) := by
  refine ⟨?_, start_cost D R s h i b⟩
  cases h with
  | zero => exact .lit (WordRAM.fits_zero w)
  | succ h =>
    have test := U.val W hh hi .rank
    rw [startTerm, starts]
    split
    · rename_i hx
      have e := prior_eval W G C hh hi ((A.active_iff hi hh).1 hx) b
      refine test.yes (count_ne_zero.2 hx) (bySide_eval W G (Nat.le_of_lt hh) hi ?_)
      exact rewind_eval W K U ((A.node_fits hi hh).child b)
          (Nat.zero_lt_of_lt hi) e (fun he => cut_mem he)
    · rename_i hx
      exact test.no (not_not.1 (mt count_ne_zero.1 hx)) (.lit (WordRAM.fits_zero w))

private theorem refresh_cost (D R h i : ℕ) (b : Bool) :
    (refreshTerm D b h i : TableTerm (Column R)).steps ≤ mergeSteps ∧
      (refreshTerm D b h i : TableTerm (Column R)).registers ≤ mergeRegs := by
  cases h <;> cases b <;>
    simp only [refreshTerm, walkChild, childNext, childHead, Probe.start,
      Probe.read, Probe.advance, TableTerm.steps, TableTerm.registers, val, ↓reduceIte,
      Bool.false_eq_true] <;> decide

include W G U in
private theorem refreshTerm_eval (F : Stores S .sent A fun h => A.sent h (s + 1))
    (T : ∀ b, S (.cut b) = starts A s b) (hh : h ≤ R) (hi : i < D) (b : Bool) :
    Produces D R w S (refreshTerm D b h i) (cuts A (s + 1) b h i) := by
  refine ⟨?_, refresh_cost D R h i b⟩
  cases h with
  | zero => exact .lit (WordRAM.fits_zero w)
  | succ h =>
    have test := U.val W hh hi .rank
    rw [refreshTerm, cuts]
    split
    · rename_i hx
      have p := val_eval W S (.cut b) hh hi
      rw [T, starts, ite_eq_left hx] at p
      have hd := A.sent_density ((A.node_fits hi hh).child b) s
      exact test.yes (count_ne_zero.2 hx)
        ((walkChild_eval W G F hh hi (b := b) p (fun he => cut_mem he) 4).congr
          (refresh hd (A.key i)))
    · rename_i hx
      exact test.no (not_not.1 (mt count_ne_zero.1 hx)) (.lit (WordRAM.fits_zero w))

/-- Replace both starting cuts in place after forming the new samples. -/
theorem refresh_spec (W : Width D w) (A : Layout D R) (s : ℕ) :
    Stage D R w (image A (working A (s + 1)) (samples A (s + 1)) (starts A s) 0)
      (both D R .cut (refreshTerm D))
      (image A (working A (s + 1)) (samples A (s + 1)) (cuts A (s + 1)) 0) := by
  refine both_spec W (fun _ _ he => Field.cut.inj he) ?_ ?_
  · intro a ha
    cases a <;> first | rfl | exact (ha _ rfl).elim
  · exact fun b _ hh _ hi => refreshTerm_eval W (fixed_image ..) (s := s)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hh hi b

end Cslib.PRAM.Segmented
