/-
Copyright (c) 2026 Christian Reitwiessner, Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Cslib.Computability.Machines.Turing.MultiTape.Space.Basic
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Foundations.Order.RelSeries

/-!
# Space bounds and work-tape windows

Every work head visits the cell it starts on. Conversely, confining the heads to a fixed
interval bounds the number of cells they can visit.

## Main definitions

* `Turing.MultiTapeNTM.RunPath.InWindow`: all head positions lie in `[-s, s]`.

## Main results

* `Turing.MultiTapeNTM.RunPath.InWindow.space_le`: each tape contributes at most `2 * s + 1`.
* `Turing.MultiTapeNTM.RunPath.InWindow.smash`: joining paths preserves a common window.
* `Turing.MultiTapeNTM.RunPath.inWindow_of_space_le`: space bounds confine heads starting at zero.
* `Turing.MultiTapeNTM.RunPath.le_space`: a run path visits at least `k` cells.
* `Turing.MultiTapeNTM.RunsInSpace.le`: a space bound is at least the number of work tapes.
-/

public section

namespace Turing.MultiTapeNTM

variable {k : ℕ} {State Symbol : Type*} {input : List Symbol}
variable {ntm : MultiTapeNTM k Symbol State}

namespace RunPath

/-- Every work head visits at least the cell it starts on, so a path visits at least `k` cells. -/
lemma le_space (p : ntm.RunPath input) : k ≤ p.space :=
  calc k = ∑ _ : Fin k, 1 := by rw [← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_fin]
    _ ≤ p.space := Finset.sum_le_sum fun _ _ =>
      Finset.card_pos.mpr (Finset.univ_nonempty.image _)

/-- Every head stays within the window `[-s, s]` along the path. -/
@[expose] def InWindow (p : ntm.RunPath input) (s : ℕ) : Prop :=
  ∀ c ∈ p, ∀ i, c.workTapePos i ∈ window s

/-- A path whose heads stay within `[-s, s]` visits at most `2 * s + 1` cells on each tape. -/
lemma InWindow.space_le {p : ntm.RunPath input} {s : ℕ} (h : p.InWindow s) :
    p.space ≤ k * (2 * s + 1) := by
  simpa using p.space_le_sum_card h

/-- Joining two paths whose heads stay within `[-s, s]` keeps them there. -/
lemma InWindow.smash {p q : ntm.RunPath input} {h : p.last = q.head} {s : ℕ}
    (hp : p.InWindow s) (hq : q.InWindow s) : InWindow (p.smash q h) s :=
  fun _ hc =>
    (Cslib.ForMathlib.RelSeries.mem_or_mem_of_mem_smash hc).elim (hp _) (hq _)

/-- A path that starts with every head at cell `0` and visits at most `s` cells keeps its heads
within `[-s, s]`. -/
lemma inWindow_of_space_le {p : ntm.RunPath input} {s : ℕ} (h0 : ∀ i, p.head.workTapePos i = 0)
    (hs : p.space ≤ s) : p.InWindow s := fun c hc i => by
  have hz := p.natAbs_le_spaceUsedByTape_of_mem_visited
    ((p.mem_visitedByTapeHead (i := i)).mpr ⟨c, hc, rfl⟩)
  rw [h0, sub_zero] at hz
  exact mem_window.mpr <| hz.trans <|
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs

end RunPath

/-- A space bound leaves room for every work tape: already the computation path that has not
moved yet visits one cell per tape. -/
lemma RunsInSpace.le {s : ℕ} (h : ntm.RunsInSpace input s) : k ≤ s :=
  RunPath.le_space _ |>.trans <| h ⟨RelSeries.singleton _ (ntm.initCfg input), rfl⟩

end Turing.MultiTapeNTM
