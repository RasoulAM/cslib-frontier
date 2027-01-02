/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelCREW
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.OpenResources
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.Storage
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelOpen
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ChongHanLam
import CslibFrontier.Computability.PRAM.ProcessorCount
import Mathlib.Tactic.Ring

/-!
# Logarithmic time per unit of principal depth on a CREW PRAM

Use the Chong–Han–Lam component machine twice in the cost estimate, for
initialization and for the progress step of a unification round. Publication
and labeling reuse the same scratch region. A final publication checks the
rigid atoms for open inputs. No program parameter depends on the typing.

* `closedSolver` and `openSolver` both have logarithmic exponent one.
* `workers_le`, `shared_le` and `bits_le` relate the machine dimensions
  to any upper bound on the row count, including the unshared input size.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph.CHL

open PRAM PRAM.ComponentLabeling TermRewriting.RankedTermGraph.Parallel

variable {n N : ℕ}

/-- One pool for the compiler, both publications and labeling. -/
@[expose] def workers (n : ℕ) :=
  max (crewWorkers n) (Ranked.workers (3 * n) (2 * n))

/-- Place the labeling workspace after the fixed descriptor columns.
The publisher can reuse it. -/
@[expose] def shared (n : ℕ) :=
  max (crewWorkspaceWords n) (workspaceWords n + Ranked.words (3 * n) (2 * n))

/-- The labeler's word width also suffices for the packed publication keys. -/
@[expose] def bits (n : ℕ) := Ranked.bits (3 * n) (2 * n)

private theorem log_bound (n : ℕ) :
    Ranked.logSize (3 * n) (2 * n) ≤ 2 * Nat.clog 2 (n + 2) := by
  cases n with
  | zero => decide
  | succ n => exact input_log_bound (by omega)

theorem bits_le (h : n ≤ N) : bits n ≤ 9 * Nat.clog 2 (N + 2) := by
  have := log_bound n
  have := Nat.clog_mono_right 2 (Nat.add_le_add_right h 2)
  by_cases zero : N = 0
  · subst N
    obtain rfl : n = 0 := by omega
    decide
  have : 2 ≤ Nat.clog 2 (N + 2) :=
    (by decide : 2 ≤ Nat.clog 2 3).trans (Nat.clog_mono_right 2 (by omega))
  have : Nat.clog 2 (Ranked.logSize (3 * n) (2 * n)) ≤ Ranked.logSize (3 * n) (2 * n) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold bits Ranked.bits
  omega

private theorem scale (h : n ≤ N) (a : ℕ) :
    a * (3 * n + 2 * n + 2) * Ranked.logSize (3 * n) (2 * n) ≤
      (a * 10) * Nat.clog 2 (N + 2) * (n + 1) := by
  calc
    _ ≤ a * (5 * (n + 1)) * (2 * Nat.clog 2 (N + 2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) ((log_bound n).trans
        (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (Nat.add_le_add_right h 2))))
    _ = _ := by ring

theorem workers_le (h : n ≤ N) : workers n ≤ 300 * Nat.clog 2 (N + 2) * (n + 1) := by
  refine max_le ((crewWorkers_le n).trans ?_)
    ((Ranked.workers_le _ _).trans (scale h 30))
  have hp : 1 ≤ Nat.clog 2 (N + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  exact Nat.mul_le_mul_right _ (by omega)

theorem shared_le (h : n ≤ N) : shared n ≤ 1861 * Nat.clog 2 (N + 2) * (n + 1) := by
  have hp : 1 ≤ Nat.clog 2 (N + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  have label := (Ranked.words_le _ _).trans (scale h 181)
  have fixed := (workspace_linear n).1
  have pub := crewWorkspaceWords_le n
  have lo := Nat.le_mul_of_pos_left (n + 1) hp
  simp only [shared, Nat.mul_assoc] at label ⊢
  omega

private theorem width (n : ℕ) : crewWordBound n (shared n) ≤ 2 ^ bits n := by
  refine max_le (Ranked.address_le (n := 3 * n) (m := 2 * n) le_rfl ?_) ?_
  · have label := Ranked.words_le (3 * n) (2 * n)
    have fixed := (workspace_linear n).1
    have pub := crewWorkspaceWords_le n
    have lo := Nat.le_mul_of_pos_right (3 * n + 2 * n + 2)
      (Ranked.log_pos (3 * n) (2 * n))
    simp only [shared, Nat.mul_assoc] at label ⊢
    omega
  · let L := Ranked.logSize (3 * n) (2 * n)
    have size : 3 * n + 2 * n + 2 ≤ 2 ^ L := Ranked.size_le ..
    have pad : Cole.padded (8 * n) ≤ 2 ^ (L + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow (by rw [Nat.pow_succ]; omega))
    have key : 2 * (MinimumScatter.proposalBound (3 * n) + 1) ≤ (2 ^ L) ^ 2 := by
      refine le_trans ?_ (Nat.pow_le_pow_left size 2)
      unfold MinimumScatter.proposalBound
      ring_nf
      omega
    apply (Nat.mul_le_mul_left _ pad).trans
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm _ 2]
    apply (Nat.mul_le_mul_right _ key).trans
    rw [← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold bits Ranked.bits; dsimp [L]; omega)

theorem fit (n : ℕ) : workspaceWords n ≤ shared n :=
  crewWorkspace_fixedFits (le_max_left ..)

private abbrev layout (n : ℕ) := workspace n (shared n) (fit n)

private def block (n : ℕ) : Block (Ranked.words (3 * n) (2 * n)) (shared n) :=
  ⟨workspaceWords n, le_max_right ..⟩

private theorem separate (n : ℕ) :
    ChongHanLam.Separate (layout n).finish.round.graph.components (block n) := by
  have := Nat.two_pow_pos (scratchExponent n)
  apply ChongHanLam.Separate.after <;>
    simp only [block, layout, workspace, workspaceWords, tableBase,
      ChildRequests.Layout.components] <;> omega

private theorem inside (n : ℕ) :
    Set.range (block n).cell ⊆ atomScratch n (shared n) := by
  rintro _ ⟨i, rfl⟩
  exact Nat.le_add_right _ _

private theorem safe (n : ℕ) :
    Disjoint (atomScratch n (shared n)) (layout n).finish.round.live := by
  refine Set.disjoint_left.mpr fun a ha live => ?_
  have := (RoundLayout.live_bounds live).2
  simp only [layout, workspace] at this
  change workspaceWords n ≤ a.val at ha
  unfold workspaceWords tableBase at ha
  omega

/-- The CREW anchor publisher with extra idle lanes for the larger processor pool. -/
def publisher (n : ℕ) :
    Publisher (workspace n (shared n) (fit n)).finish.round.graph
      (atomScratch n (shared n)) .crew (workers n) (bits n) :=
  let pub := crewAtomPublisher (le_max_left ..) (width n)
  have hp : crewWorkers n ≤ workers n := le_max_left ..
  ⟨pub.code.widen hp, pub.limit, fun addr labs tags => (pub.correct addr labs tags).widen hp⟩

private theorem publication (n : ℕ) :
    (publisher n).limit.time ≤ 26098 * Nat.clog 2 (n + 2) ∧
      (publisher n).limit.liveWords ≤ shared n + 1792 * (n + 1) :=
  (openCrewSolver (le_max_left ..) (width n)).bounds

/-- Every nontrivial step uses exclusive writes. The same publisher
selects constructors during saturation and checks atom pins at the end. -/
def kernels (n : ℕ) :
    (workspace n (shared n) (fit n)).finish.round.Kernels .crew (workers n) (bits n) where
  scratch := atomScratch n (shared n)
  safe := safe n
  publisher := publisher n
  labeling := ChongHanLam.backend (separate n) (inside n) (le_max_right ..) le_rfl

private theorem publication_space (n : ℕ) :
    (publisher n).limit.liveWords ≤ shared n + 1792 * Nat.clog 2 (n + 2) * (n + 1) := by
  have hp : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  exact (publication n).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

private theorem bounds (n d : ℕ) :
    let cost := (layout n).limit (kernels n) d (d + 1)
    cost.time ≤ (d + 1) * (1284592 * Nat.clog 2 (n + 2)) ∧
      cost.liveWords ≤ shared n + 1792 * Nat.clog 2 (n + 2) * (n + 1) := by
  let pub := (publisher n).limit
  have le : (kernels n).publisher.limit ≤ publicationLimit (3 * n) (shared n) pub := by
    change pub ≤ _
    simp only [publicationLimit, Usage.le_iff]
    omega
  have call : (kernels n).labeling.limit = ChongHanLam.limit (3 * n) (2 * n) (shared n) := rfl
  have used := (layout n).limit_estimate (kernels n) le call.le (workspace_exponent _) d
  have hp : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  refine ⟨used.1.trans (Nat.mul_le_mul_left _ ?_), used.2.2.trans
    (max_le ?_ (max_le ?_ (publication_space n)))⟩
  · have := ChongHanLam.limit_time (3 * n) (2 * n) (shared n)
    have := log_bound n
    have : pub.time ≤ 26098 * Nat.clog 2 (n + 2) := (publication n).1
    omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · exact (ChongHanLam.limit_space (3 * n) (2 * n) (shared n)).trans
      (Nat.add_le_add_left (((Ranked.registers_le _ _).trans (scale le_rfl 120)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) _)

/-- The binary solver for closed inputs, with one logarithm per iteration. -/
@[expose] def closedSolver (n : ℕ) : ClosedSolver .crew n (shared n) (workers n) (bits n) 1 where
  fit := fit n
  width := by exact (le_max_left ..).trans (width n)
  capacity := (le_max_left ..).trans (le_max_left ..)
  kernels := kernels n
  spanFactor := 1284592
  spaceFactor := 1792 * Nat.clog 2 (n + 2)
  bounds d := by simpa only [pow_one] using bounds n d

/-- Scratch avoids the input rows and the caller's spare columns. -/
theorem scratch (n : ℕ) :
    Disjoint (closedSolver n).kernels.scratch (callerCells n (shared n)) := by
  refine disjoint_callerCells fun a h => (le_tableBase n).trans ?_
  exact (Nat.le_add_right ..).trans (show workspaceWords n ≤ a.val from h)

/-- The open solver uses the same kernels and dimensions. It checks rigid
atoms once more in the final quotient. -/
@[expose] def openSolver (n : ℕ) : OpenSolver .crew n (shared n) (workers n) (bits n) 1 where
  binary := closedSolver n
  publish := publisher n
  publishFactor := 26098
  bounds := by exact ⟨(publication n).1, publication_space n⟩

/-- Peak words, including registers and the final status reduction. -/
theorem live_le (h : n ≤ N) :
    shared n + max (closedSolver n).spaceFactor 48 * (n + 1) ≤
      3653 * Nat.clog 2 (N + 2) * (n + 1) := by
  have hp : 1 ≤ Nat.clog 2 (N + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  have base := shared_le h
  have reg := Nat.mul_le_mul_right (n + 1) (show max (closedSolver n).spaceFactor 48 ≤
      1792 * Nat.clog 2 (N + 2) by
    have := Nat.clog_mono_right 2 (Nat.add_le_add_right h 2)
    simp only [closedSolver]
    omega)
  simp only [Nat.mul_assoc] at base reg ⊢
  omega

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph.CHL
