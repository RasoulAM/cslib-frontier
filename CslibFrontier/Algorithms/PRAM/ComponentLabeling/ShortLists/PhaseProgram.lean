/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Workspace
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Identify
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Readout
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Tests
import CslibFrontier.Computability.PRAM.BatchDoubling

/-!
# A complete short-list phase

After the two sorts we need just one more window fold. Each retained
entry links to a surviving upper neighbor or wraps to the first slot.
The phase takes `26 + 35 * R` barriers, including the shared geometry pass.
The number of columns is linear in the doubling depth `R`.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase.Machine

variable {m R w : ℕ} {a : Input} {P : Equiv.Perm (Fin (2 * m))}

/-- No slot can have index at least `2 * m`, even if the cap is larger than a word. -/
private def withinCap (m cap i : ℕ) : Term (R + 1) :=
  (read .index i).lt (.lit (min cap (2 * m)))

/-- Weight crossing the cap, or the top weight. -/
private def rejected (m cap i : ℕ) : Term (R + 1) :=
  .ite (either (read .drop i) (withinCap m cap i)) (.lit m) (.lit (i / 2))

/-- Each slot contributes its new constraint and its old threshold. -/
private def bound (m cap i : ℕ) : Term (R + 1) :=
  .min (read .thr i) (rejected m cap i)

/-- Membership in the retained prefix. -/
private def keep (m cap i : ℕ) : Term (R + 1) :=
  flag (both (read .pres i) (both (read .kept i) (both (.eq (read .drop i) (.lit 0))
    (both (withinCap m cap i) (.lt (.lit (i / 2)) (read .boundary i))))))

/-- Link to the next surviving slot or wrap around. -/
private def successor (m i : ℕ) : Term (R + 1) :=
  let x := read .after i
  let j := slot m x
  let next := .ite (both x (.get (.inl .keep) j)) j (read .first i)
  .ite (read .keep i) next (.lit i)

/-- Clear thresholds at unused slots. -/
private def limit (i : ℕ) : Term (R + 1) :=
  .ite (read .keep i) (read .boundary i) (.lit 0)

/-- The whole phase, parameterized only by slot count, depth and cap. -/
def phase (m R cap : ℕ) : Code (R + 1) :=
  identify m R ++ clean m R ++ fold m R .boundary TableTerm.min (read .ptr) (bound m cap) ++
    assign m .keep (keep m cap) ++ assign m .successor (successor m) ++ assign m .limit limit

theorem phase_length (m R cap : ℕ) : (phase m R cap).length = 26 + 35 * R := by
  simp only [phase, List.length_append, identify_length, clean_length, length_fold, length_assign]
  omega

variable (W : Width m a.R w) (H : Ordered a P)
include W

private theorem withinCap_eval {k i : ℕ} {ρ : View (a.R + 1)} (G : Good m a k ρ)
    (hi : i < 2 * m) (ready : Cell.index.level ≤ k) :
    Test m w ρ (withinCap m a.cap i) (a.index m i < a.cap) := by
  have rank : a.index m i < 2 * m := Algorithms.Cole.Segmented.Segments.ordinal_lt hi
  have fit := W.localSize.size.of_le (min_le_right a.cap _)
  exact (Test.lt (G.read_eval W.localSize .index hi ready) (.lit fit)).cong
    (lt_min_iff.trans (and_iff_left rank))

private theorem bound_eval {ρ : View (a.R + 1)} (G : Good m a 10 ρ) {i : ℕ} (hi : i < 2 * m) :
    Eval m w ρ (bound m a.cap i) (min (a.thr i) (a.rejected m i)) := by
  have skip : Test m w ρ _ (¬ (a.drop m i = 0 ∧ a.cap ≤ a.index m i)) :=
    (Test.or W.localSize.one (.nz (G.read_eval W.localSize .drop hi (by decide)))
      (withinCap_eval W G hi (by decide))).cong (by simp only [value, not_and_or, not_le])
  have r : Eval m w ρ (rejected m a.cap i) (a.rejected m i) :=
    (skip.choose (.lit (W.localSize.size.of_le (show m ≤ 2 * m by omega)))
      (.lit (W.localSize.index (show i / 2 < 2 * m by omega)))).congr (ite_not ..)
  exact (G.read_eval W.localSize .thr hi (by decide)).min r

include H in
private theorem boundary_spec : Advances (K := a.R + 1) m w a 10 11
    (fold m a.R .boundary TableTerm.min (read .ptr) (bound m a.cap)) := by
  refine minimum_spec (f := a.ptr) (v := fun i => min (a.thr i) (a.rejected m i))
    W.localSize
    (by intro d; cases d <;> decide) (by decide) (fun _ hi => H.ptr_lt hi) ?_ rfl
  intro ρ G i hi
  refine ⟨G.read_row W.localSize .ptr hi (by decide), bound_eval W G hi, ?_⟩
  simp only [bound, TableTerm.min, rejected, either, withinCap, read,
    TableTerm.steps, TableTerm.registers]
  decide

private theorem keep_spec :
    Advances (K := a.R + 1) m w a 11 12 (assign m .keep (keep m a.cap)) := by
  refine assign_spec W.localSize (by intro d; cases d <;> decide) ?_
  intro ρ G i hi
  have cut := withinCap_eval W G hi (by decide)
  have under := Test.lt (.lit (W.localSize.index (show i / 2 < 2 * m by omega)))
    (G.read_eval W.localSize .boundary hi (by decide))
  have clean := Test.zero W.localSize.one (G.read_eval W.localSize .drop hi (by decide))
  have test := Test.and (.nz (G.read_eval W.localSize .pres hi (by decide)))
    (Test.and (.nz (G.read_eval W.localSize .kept hi (by decide)))
      (Test.and clean (Test.and cut under)))
  refine ⟨Test.word W.localSize.one test, ?_⟩
  simp only [keep, withinCap, both, flag, read, TableTerm.steps, TableTerm.registers]
  decide

omit W in
private theorem wrap {i j n k : ℕ} (lt : j < n) (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (if q then j else k) else i) =
      (if p then (if (if q then j else n) < n then (if q then j else n) else k) else i) := by
  by_cases h : q <;> simp [h, lt]

private theorem successor_spec :
    Advances (K := a.R + 1) m w a 12 13 (assign m .successor (successor m)) := by
  refine assign_spec W.localSize (by intro d; cases d <;> decide) ?_
  intro ρ G i hi
  have x := G.read_eval W.localSize .after hi (by decide)
  have lt := Nat.mod_lt (value m a .after i) (Nat.zero_lt_of_lt hi)
  have j := slot_eval W.localSize.size x lt
  have test := Test.and (.nz x) (.nz (G.get .keep j lt (by decide)))
  have next := test.choose j (G.read_eval W.localSize .first hi (by decide))
  refine ⟨((Test.nz (G.read_eval W.localSize .keep hi (by decide))).choose next
    (.lit (W.localSize.index hi))).congr ?_, ?_⟩
  · exact wrap lt (a.keep m i ≠ 0) (value m a .after i ≠ 0 ∧
      a.keep m (value m a .after i % (2 * m)) ≠ 0)
  · simp only [successor, slot, both, read, TableTerm.steps, TableTerm.registers]
    decide

private theorem limit_spec : Advances (K := a.R + 1) m w a 13 14 (assign m .limit limit) := by
  refine assign_spec W.localSize (by intro d; cases d <;> decide) ?_
  intro ρ G i hi
  exact ⟨(Test.nz (G.read_eval W.localSize .keep hi (by decide))).choose
    (G.read_eval W.localSize .boundary hi (by decide)) (.lit (WordRAM.fits_zero w)),
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

include H in
private theorem phase_spec : Advances m w a 0 14 (phase m a.R a.cap) :=
  identify_spec W.localSize H |>.then_run (clean_spec W H) |>.then_run (boundary_spec W H)
    |>.then_run (keep_spec W) |>.then_run (successor_spec W) |>.then_run (limit_spec W)

omit W in
/-- Recover the three output columns from arbitrary scratch contents.
Only the packed keys constrain word width. With no slots, zero bits suffice. -/
theorem phase_outputs {ρ : View (a.R + 1)} (keys : (2 ^ a.R + (2 * m + 1)) * (2 * m) ≤ 2 ^ w)
    (H : Ordered a P) (start : Inputs m a ρ) :
    ∃ σ, Runs m w ρ (phase m a.R a.cap) σ ∧ ∀ i < 2 * m,
      σ (.inl .keep) i = a.pres' i ∧ σ (.inl .successor) i = a.succ' m i ∧
        σ (.inl .limit) i = if a.pres' i ≠ 0 then a.nthr i else 0 := by
  let b := {a with thr := ρ (.inl .thr)}
  obtain ⟨ord, good⟩ := start.ready H
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let u := a.R + 4
    have big := Nat.lt_two_pow_self (n := u)
    have width : Width 0 a.R u := by
      refine ⟨?_, Nat.pow_lt_pow_right Nat.one_lt_two (by unfold u; omega), by simp⟩
      exact lt_of_le_of_lt (by unfold u; omega) big
    obtain ⟨σ, run, _⟩ := phase_spec (a := b) width ord ρ good
    exact ⟨σ, run.of_zero_lanes, fun _ hi => by omega⟩
  obtain ⟨σ, run, done⟩ := phase_spec (a := b) (.of_keys hm keys) ord ρ good
  refine ⟨σ, run, fun i hi => ?_⟩
  rw [done .keep (by decide) i hi, done .successor (by decide) i hi, done .limit (by decide) i hi]
  exact H.outputs_of_thresholds start.thr hi

end Cslib.PRAM.ComponentLabeling.ListPhase.Machine
