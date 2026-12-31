/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Workspace
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Identify
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Tests
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Winner
import CslibFrontier.Computability.PRAM.BatchDoubling

/-!
# Report-only short-list phases

A leaf has no child to consume its successor or threshold columns.
After classification, reuse the segment column for a single minimum
and write just the membership flags. The leaf never invokes the sorter.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase.Machine

open Cslib.ForMathlib.Nat (pairSwap pairSwap_lt_two_mul)

variable {m R w i : ℕ} {a : Input} {P : Equiv.Perm (Fin (2 * m))}

/-- Each slot proposes its own odd key and the local even cutoff. -/
private def offer (m i : ℕ) : Term R :=
  let j := pairSwap i
  let inside := both (read .pres j) (both (read .kept j) (.eq (read .lead i) (read .lead j)))
  .min (.ite inside (.lit (4 * m)) (.lit (2 * i + 1)))
    (.bin .mul (.min (read .thr i) (.lit m)) (.lit 4))

/-- Accept the minimum only at its own slot in a kept list. -/
private def win (i : ℕ) : Term R :=
  flag (both (read .pres i) (both (read .kept i) (.eq (read .group i) (.lit (2 * i + 1)))))

/-- A capacity-one phase specialized to membership queries. -/
def leaf (m R : ℕ) : Code 0 :=
  classify m R ++ fold m R .group TableTerm.min (read .ptr) (offer m) ++ assign m .keep win

theorem leaf_length (m R : ℕ) : (leaf m R).length = 7 + 3 * R := by
  simp only [leaf, List.length_append, classify_length, length_fold, length_assign]
  omega

private theorem leaf_narrow (m R : ℕ) : Narrow m (leaf m R) := by
  unfold leaf
  exact ((classify_narrow (K := 0) m R).append (fold_narrow _ _ _ _ _ _)).append
    (assign_narrow _ _ _)

variable {ρ : View 0}

section
variable (W : PRAM.Segmented.Width (2 * m) w) (top : WordRAM.Fits w (4 * m))
include W top

private theorem offer_eval (G : Good m a 5 ρ) (hi : i < 2 * m) :
    Row m w ρ (offer m i) (a.payload m i) := by
  have hj := pairSwap_lt_two_mul hi
  have inside : Test m w ρ _ (a.internal i) :=
    Test.and (.nz (G.read_eval W .pres hj (by decide)))
      (Test.and (.nz (G.read_eval W .kept hj (by decide)))
        (Test.eq W.one (G.read_eval W .lead hi (by decide))
          (G.read_eval W .lead hj (by decide))))
  have cut : Eval m w ρ _ (min (a.thr i) m) :=
    (G.read_eval W .thr hi (by decide)).min (.lit (top.of_le (by omega)))
  refine ⟨(inside.choose (.lit top) (.lit (top.of_le (by omega)))).min
    (cut.bin (op := .mul) (.lit (top.of_le (by omega))) (top.of_le ?_)), ?_⟩
  · change min (a.thr i) m * 4 ≤ 4 * m
    omega
  · simp only [offer, TableTerm.min, both, read, TableTerm.steps, TableTerm.registers]
    decide

private theorem win_eval (G : Good m a 5 ρ) (score : ρ (.inl .group) = a.score m)
    (hi : i < 2 * m) : Row m w ρ (win i) (a.winner m i) := by
  have idx : Eval m w ρ (.lit i) i := .lit (W.index hi)
  have x := (idx.get (a := .inl .group) hi).congr (congrFun score i)
  have test := Test.and (.nz (G.read_eval W .pres hi (by decide)))
    (Test.and (.nz (G.read_eval W .kept hi (by decide)))
      (Test.eq W.one x (.lit (top.of_le (show 2 * i + 1 ≤ 4 * m by omega)))))
  exact ⟨Test.word W.one test, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

private theorem run_leaf (H : Ordered a P) (hc : a.cap = 1) (start : Good m a 0 ρ) :
    ∃ σ, Runs m w ρ (leaf m a.R) σ ∧ ∀ i < 2 * m, σ (.inl .keep) i = a.pres' i := by
  obtain ⟨σ, run, post⟩ := classify_spec W H ρ start
  obtain ⟨τ, more, good, score⟩ :=
    minimum_at (c := .group) (v := a.payload m) (p := read .ptr) (e := offer m) (f := a.ptr)
      W (by decide) (fun _ => H.ptr_lt)
      (fun _ G _ hi => ⟨G.read_row W .ptr hi (by decide), offer_eval W top G hi⟩) σ post
  refine ⟨_, (run.append more).append (assign_run (c := .keep) (e := win) (v := a.winner m)
    W (fun _ hi => win_eval W top good score hi)), fun i hi => ?_⟩
  rw [Function.update_self, H.winner_eq hi hc]

end

/-- The odd slot codes and even cutoffs fit whenever the sentinel `4 * m` does.
A leaf needs two lanes per entry and no storage for the sorter. -/
theorem leaf_outputs (top : WordRAM.Fits w (4 * m)) (H : Ordered a P) (hc : a.cap = 1)
    (start : Inputs m a ρ) :
    ∃ σ, Batch.Run (Segmented.rows (2 * m)) w (2 * (2 * m)) Segmented.mergeSteps
      Segmented.mergeRegs ρ (leaf m a.R) σ ∧ ∀ i < 2 * m, σ (.inl .keep) i = a.pres' i := by
  obtain ⟨ord, good⟩ := start.ready H
  suffices ∃ σ, Runs m w ρ (leaf m a.R) σ ∧ ∀ i < 2 * m,
      σ (.inl .keep) i = ({a with thr := ρ (.inl .thr)} : Input).pres' i by
    obtain ⟨σ, run, done⟩ := this
    exact ⟨σ, run.recount (leaf_narrow m a.R), fun i hi =>
      (done i hi).trans ((ord.keep_eq hi).symm.trans (H.outputs_of_thresholds start.thr hi).1)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨σ, run, done⟩ := run_leaf (w := 3) ⟨by decide, by decide⟩ (by decide) ord hc good
    exact ⟨σ, run.of_zero_lanes, done⟩
  exact run_leaf ⟨top.of_le (by omega), top.of_le (by omega)⟩ top ord hc good

end Cslib.PRAM.ComponentLabeling.ListPhase.Machine
