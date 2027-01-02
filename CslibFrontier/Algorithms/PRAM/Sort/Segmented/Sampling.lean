/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Columns

/-!
# Sampling all linked lists in one barrier

Cole's stride at a given height and stage is a program constant. The counts
determine which entries to transmit. From each of them, four link probes
suffice to identify both neighbors in the sample. At stride one the
sample is the working list and no probes are emitted.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links
open WordRAM (Fits)

variable {D R h s w i : ℕ} {A : Layout D R} {S : Image}

/-- The count in the sample, with zero on all other rows. -/
private def sampleCount (s h i : ℕ) : TableTerm (Column R) :=
  let r := val (.work .rank) h i
  let d := TableTerm.lit (stride h s)
  .ite (.bin .mod r d) (.lit 0) (.bin .div r d)

/-- Look for a selected key along either link column. -/
@[expose] def probeSample {D : ℕ} (s h : ℕ) (p : Part) (e : TableTerm (Column R)) :
    TableTerm (Column R) :=
  Probe.scan D (col (.work p) h) (col (.work .rank) h) (stride h s) 4 e

/-- All four fields of the sample depend only on the working list. -/
def sampleTerm (D s : ℕ) (p : Part) (h i : ℕ) : TableTerm (Column R) :=
  if stride h s = 1 then val (.work p) h i else
  match p with
  | .head => probeSample (D := D) s h .link (val (.work .head) h i)
  | .rank => sampleCount s h i
  | .back | .link => .ite (sampleCount s h i)
      (probeSample (D := D) s h p (val (.work p) h i)) (.lit 0)

variable (W : Width D w) (U : Stores S .work A fun h => A.work h s)
  (hh : h ≤ R) (hi : i < D)

include W U hh hi

private theorem sampleCount_eval :
    Computes D R w S (sampleCount s h i) (count (A.sent h s (A.node h i)) (A.key i)) := by
  let B := A.work h s (A.node h i)
  let r := count B (A.key i)
  have hr : Computes D R w S (val (.work .rank) h i) r := U.val W hh hi .rank
  have fit : Fits w r := W.count_fit (A.node_fits hi hh) (A.work_sub ..) _
  have hd := W.four.of_le (stride_le_four h s)
  have test := hr.bin (op := .mod) (.lit hd) (fit.of_le (Nat.mod_le _ _))
  change Computes D R w S _ (count (sample B _ (stride_pos h s)) _)
  rw [count_sample]
  split
  · rename_i he
    exact test.no he (hr.bin (op := .div) (.lit hd) (fit.of_le (Nat.div_le_self _ _)))
  · rename_i he
    exact test.yes he (.lit (WordRAM.fits_zero w))

private theorem next_sample_eval {e : TableTerm (Column R)} {x : ℕ}
    (hp : Computes D R w S e (next (A.work h s (A.node h i)) x)) :
    Computes D R w S (probeSample (D := D) s h .link e) (next (A.sent h s (A.node h i)) x) := by
  have hn := A.node_fits hi hh
  refine (Probe.scan_eval W (Nat.zero_lt_of_lt hi) (U.link hn (A.work_sub ..))
    (U.rank hn (A.work_sub ..)) (fun _ _ he => (next_mem he).1)
    (stride_pos h s) (stride_le_four h s) hp (fun he => (next_mem he).1) 4).congr ?_
  exact (next_sample _ _ _ (stride_le_four h s)).symm

private theorem prev_sample_eval {e : TableTerm (Column R)} {x : ℕ}
    (hp : Computes D R w S e (prev (A.work h s (A.node h i)) x)) :
    Computes D R w S (probeSample (D := D) s h .back e) (prev (A.sent h s (A.node h i)) x) := by
  have hn := A.node_fits hi hh
  refine (Probe.scan_eval W (Nat.zero_lt_of_lt hi) (U.back hn (A.work_sub ..))
    (U.rank hn (A.work_sub ..)) (fun _ _ he => cut_mem he)
    (stride_pos h s) (stride_le_four h s) hp (fun he => cut_mem he) 4).congr ?_
  exact (prev_sample _ _ _ (stride_le_four h s)).symm

theorem sampleTerm_eval (p : Part) :
    Produces D R w S (sampleTerm D s p h i) (samples A s p h i) := by
  unfold sampleTerm
  split
  · rename_i one
    simp only [samples, bank, A.sent_of_stride_one _ one]
    exact ⟨U.val W hh hi p, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  refine ⟨?_, ?_⟩
  · have test := sampleCount_eval W U hh hi
    cases p with
    | head => exact next_sample_eval W U hh hi (x := 0) (U.val W hh hi .head)
    | rank => exact test
    | back =>
      simp only [samples, bank, part]
      split
      · rename_i hx
        have mem := A.sent_sub _ _ _ hx
        exact test.yes (count_ne_zero.2 hx) (prev_sample_eval W U hh hi (x := A.key i)
          ((U.val W hh hi .back).congr (ite_eq_left mem)))
      · rename_i hx
        exact test.no (not_not.1 (mt count_ne_zero.1 hx)) (.lit (WordRAM.fits_zero w))
    | link =>
      simp only [samples, bank, part]
      split
      · rename_i hx
        have mem := A.sent_sub _ _ _ hx
        exact test.yes (count_ne_zero.2 hx) (next_sample_eval W U hh hi (x := A.key i)
          ((U.val W hh hi .link).congr (ite_eq_left mem)))
      · rename_i hx
        exact test.no (not_not.1 (mt count_ne_zero.1 hx)) (.lit (WordRAM.fits_zero w))
  · cases p <;>
      simp only [TableTerm.steps, TableTerm.registers, sampleCount, probeSample, Probe.scan,
        Probe.read, val] <;> decide

end Cslib.PRAM.Segmented
