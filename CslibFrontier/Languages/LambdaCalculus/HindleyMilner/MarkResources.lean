/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.MarkIndex
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelResources
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ColeProposals
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Cost of indexing a solved region

There are three type vertices per input row and three proposals per
vertex. One wave costs a scatter and a logarithmic flag reduction. The
final prefix sum and compaction are paid for once. They can use the space
previously needed for proposals.

## Main results

* `Marking.Layout.Bounds.estimate` bounds the time and live words for
  marking and indexing, with room for one extra status test.
* `Marking.Layout.bounds_minCrcw` and `Marking.Layout.bounds_crew`
  instantiate the two scatter implementations.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph PRAM.ComponentLabeling.MinimumScatter

namespace Marking

variable {n M w P : ℕ}

/-- The propagation workspace fits alongside the fixed solver table. -/
theorem capacity (n extra : ℕ) :
    workspaceWords n + words (3 * n) extra ≤ 81 * (n + 1) + extra := by
  have size := (workspace_linear n).1
  have flags := Nat.two_pow_clog_two_le (3 * n)
  unfold words
  omega

/-- There are at most eighteen padded proposals per input row, allowing
one extra row to cover empty arrays. -/
theorem padded_le (n : ℕ) : Cole.padded (3 * n * 3) ≤ 18 * (n + 1) :=
  (Nat.two_pow_clog_two_le _).trans (by omega)

namespace Layout

/-- Time coefficient of the logarithmic scatter and linear storage
coefficient for local registers. -/
structure Bounds (n M a b : ℕ) (cost : Usage) : Prop where
  /-- Time for a single scatter. -/
  time : cost.time ≤ a * Nat.clog 2 (n + 2)
  /-- Live words, including the address space. -/
  space : cost.liveWords ≤ M + b * (n + 1)

theorem Bounds.estimate {a b d h : ℕ} {cost : Usage} (ok : Bounds n M a b cost)
    (le : h ≤ d) :
    let used := limit (3 * n) M h cost
    3 + used.time ≤ (d + 1) * ((a + 120) * Nat.clog 2 (n + 2)) ∧
    max (M + 1) used.liveWords ≤ M + max b 18 * (n + 1) := by
  have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
  have log := input_log_bound (n := n) (slots := 3 * n) (by omega)
  have time := ok.time
  have step : 3 + (stepLimit (3 * n) M cost).time ≤ (a + 45) * Nat.clog 2 (n + 2) := by
    rw [Nat.add_mul]
    dsimp only [stepLimit, waveLimit, reduceFlagsLimit, Usage.thenDo]
    omega
  constructor
  · have waves := Nat.mul_le_mul (Nat.succ_le_succ le) step
    have once := Nat.le_mul_of_pos_left (75 * Nat.clog 2 (n + 2)) (Nat.succ_pos d)
    simp only [Nat.succ_eq_add_one] at waves once
    rw [show a + 120 = a + 45 + 75 by omega, Nat.add_mul (a + 45), Nat.mul_add]
    dsimp only [limit, markLimit, LiveIndex.limit, Usage.thenDo, Usage.loopLimit]
    omega
  · have space := ok.space.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (n + 1) (le_max_left b 18)) M)
    have extra := Nat.mul_le_mul_right (n + 1) (le_max_right b 18)
    have flags := Nat.two_pow_clog_two_le (3 * n)
    dsimp only [limit, markLimit, stepLimit, waveLimit, reduceFlagsLimit, LiveIndex.limit,
      Usage.thenDo, Usage.loopLimit]
    simp only [max_le_iff, show max 2 1 = 2 by decide]
    omega

/-- Minimum writes over the proposal columns. -/
def minCrcw (l : Layout (3 * n) M 0) (lanes : 3 * n * 3 ≤ P) :
    l.Scatter .minCrcw P w :=
  Backend.crcw l.columns l.next lanes (Set.Subset.trans Set.subset_union_right l.in_arena)

theorem bounds_minCrcw (l : Layout (3 * n) M 0) (lanes : 3 * n * 3 ≤ P) :
    Bounds n M 13 18 (l.minCrcw (w := w) lanes).limit := by
  have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
  rw [minCrcw, Backend.crcw_limit]
  exact ⟨Nat.le_mul_of_pos_right _ pos, Nat.add_le_add_left (by omega) _⟩

/-- Sort the proposals by target and candidate before an exclusive scatter. -/
def crew (l : Layout (3 * n) M (Cole.permutationWords (3 * n * 3)))
    (sort : 14 * Cole.padded (3 * n * 3) ≤ P)
    (width : (proposalBound (3 * n) + 1) * Cole.padded (3 * n * 3) ≤ 2 ^ w) :
    l.Scatter .crew P w :=
  Backend.crew l.next (coleProposalSorter l.columns l.scratch l.sep_columns l.sep_scratch
    (by rw [Cole.bankSize, Nat.pow_succ]; unfold Cole.padded at sort; omega) width)
    ((Nat.le_pow_clog Nat.one_lt_two _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 14)).trans sort)) l.in_arena

private theorem sort_space (n M : ℕ) :
    (Cole.recordLimit (3 * n * 3) 2 M 11 3).liveWords ≤ M + 2016 * (n + 1) := by
  have padded := padded_le n
  apply Cole.recordLimit_space
  · omega
  · rw [Cole.bankSize, Nat.pow_succ]
    change 56 * (Cole.padded (3 * n * 3) * 2) ≤ _
    omega
  · omega

private theorem sort_depth (n : ℕ) :
    Nat.clog 2 (3 * n * 3) ≤ 3 * Nat.clog 2 (n + 2) := by
  have h := input_log_bound (n := n) (slots := 8 * n) le_rfl
  have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
  have size := Nat.le_pow_clog Nat.one_lt_two (8 * n)
  apply le_trans (b := Nat.clog 2 (8 * n) + 1) _ (by omega)
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_succ]
  omega

theorem bounds_crew (l : Layout (3 * n) M (Cole.permutationWords (3 * n * 3)))
    (sort : 14 * Cole.padded (3 * n * 3) ≤ P)
    (width : (proposalBound (3 * n) + 1) * Cole.padded (3 * n * 3) ≤ 2 ^ w) :
    Bounds n M 39096 2016 (l.crew sort width).limit := by
  have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
  rw [crew, Backend.crew_limit, coleProposalSorter_limit]
  constructor
  · change (Cole.recordLimit (3 * n * 3) 2 M 11 3).time + 14 ≤ _
    have log := sort_depth n
    rw [Cole.recordLimit_time]
    omega
  · exact max_le (sort_space n M) (Nat.add_le_add_left (by omega) _)

end Layout

end Marking

end Cslib.LambdaCalculus.HindleyMilner
