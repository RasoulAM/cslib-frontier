/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Hierarchy
import CslibFrontier.Foundations.Semantics.LTS.Temporal

/-!
# Separating Obstruction-Freedom from Lock-Freedom: Racing Claim-and-Verify Protocol

Original minimal two-step shared-register claim-and-verify protocol (`racingClaimSystem`) isolating
two-thread contention livelock ([HerlihyLuchangcoMoir2003], §1, pp. 1–2): obstruction-free for
arbitrary process sets (`racingClaimSystem_isObstructionFree`), yet not lock-free whenever at least
two processes exist (`racingClaimSystem_not_isLockFree`).

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.ClaimPhase`,
  `Cslib.Distributed.ConcurrentObjects.RacingClaimState`,
  `Cslib.Distributed.ConcurrentObjects.racingClaimStep`,
  `Cslib.Distributed.ConcurrentObjects.racingClaimSystem`: shared-register claim-and-verify state
  machine and `ProgressSystem` instance.

## Main results

* `Cslib.Distributed.ConcurrentObjects.racingClaimSystem_isObstructionFree`,
  `Cslib.Distributed.ConcurrentObjects.racingClaimSystem_not_isLockFree`,
  `Cslib.Distributed.ConcurrentObjects.exists_obstructionFree_not_lockFree`: strict separation of
  obstruction-freedom from lock-freedom.

## References

* [M. Herlihy, V. Luchangco, M. Moir, *Obstruction-Free Synchronization: Double-Ended Queues as an
  Example*][HerlihyLuchangcoMoir2003]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

/-- Local execution phase of a process in the original minimal shared-register claim-and-verify
witness isolating two-thread contention livelock ([HerlihyLuchangcoMoir2003], §1, pp. 1–2). -/
inductive ClaimPhase where
  /-- No pending operation. -/
  | idle
  /-- Ready to write own process ID into the shared `owner` register. -/
  | writeClaim
  /-- Wrote own ID into `owner`; ready to verify `owner = some p` and complete if uncontested, or
  retry from `writeClaim` if overwritten by a concurrent process. -/
  | verifyClaim
  deriving @[expose] DecidableEq

/-- Global configuration of the racing shared-register claim-and-verify protocol over `P`. -/
@[ext]
structure RacingClaimState (P : Type*) where
  /-- Shared atomic register recording the last process to execute `writeClaim`. -/
  owner : Option P
  /-- Per-process local control phase. -/
  threads : P → ClaimPhase

/-- Single implementation step of process `p` in the racing claim-and-verify protocol, returning
`(nextState, completed)`. -/
@[expose]
def racingClaimStep {P : Type*} [DecidableEq P]
    (s : RacingClaimState P) (p : P) : RacingClaimState P × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .writeClaim =>
    ({ owner := some p, threads := Function.update s.threads p .verifyClaim }, false)
  | .verifyClaim =>
    if s.owner = some p then
      ({ s with threads := Function.update s.threads p .idle }, true)
    else
      ({ s with threads := Function.update s.threads p .writeClaim }, false)

private theorem racingClaimStep_threads_of_ne {P : Type*} [DecidableEq P]
    (s : RacingClaimState P) {p q : P} (hqp : q ≠ p) :
    (racingClaimStep s p).1.threads q = s.threads q := by
  unfold racingClaimStep
  split <;> (try split) <;> simp only [Function.update_of_ne hqp]

/-- Original minimal shared-register claim-and-verify system (isolating the two-thread livelock
mechanism discussed in [HerlihyLuchangcoMoir2003], §1, pp. 1–2): an active process writes its ID to
`owner` (`writeClaim`) and completes on the next step (`verifyClaim`) iff no other process overwrote
`owner` in between; otherwise it retries from `writeClaim`. -/
@[expose]
def racingClaimSystem (P : Type*) [DecidableEq P] : ProgressSystem P where
  State := RacingClaimState P
  init := { owner := none, threads := fun _ => .idle }
  Active s p := s.threads p ≠ .idle
  Invoke s p s' :=
    s.threads p = .idle ∧ s' = { s with threads := Function.update s.threads p .writeClaim }
  step := racingClaimStep
  invoke_only_idle := fun ⟨hp, _⟩ hact => hact hp
  active_after_invoke := fun ⟨_, h⟩ => h ▸ by simp
  invoke_frame_active := fun ⟨_, h⟩ hqp => h ▸ by simp [Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hfalse
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | writeClaim =>
      simp only [racingClaimStep, htp, ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    | verifyClaim =>
      simp only [racingClaimStep, htp] at hfalse ⊢
      split_ifs at hfalse ⊢
      simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p hact htrue
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | writeClaim => exact Bool.noConfusion (by simpa only [racingClaimStep, htp] using htrue)
    | verifyClaim =>
      simp only [racingClaimStep, htp] at htrue ⊢
      split_ifs at htrue ⊢
      simp only [ne_eq, Function.update_self, not_true_eq_false, not_false_eq_true]
  step_frame_active := fun _ hqp => by simp only [ne_eq, racingClaimStep_threads_of_ne _ hqp]

/-- Original obstruction-freedom proof for `racingClaimSystem` (illustrating
[HerlihyLuchangcoMoir2003], §1, p. 1): from any state, any active process `p` completes within at
most 3 solo steps (`k ∈ {0, 1, 2}`). -/
theorem racingClaimSystem_isObstructionFree (P : Type*) [DecidableEq P] :
    (racingClaimSystem P).IsObstructionFree := by
  intro s _ p hact
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | writeClaim =>
    refine ⟨1, ?_⟩
    dsimp only [ProgressSystem.soloIter, racingClaimSystem, racingClaimStep]
    simp only [htp, Function.update_self, ↓reduceIte]
  | verifyClaim =>
    by_cases ho : s.owner = some p
    · refine ⟨0, ?_⟩
      dsimp only [ProgressSystem.soloIter, racingClaimSystem, racingClaimStep]
      simp only [htp, ho, ↓reduceIte]
    · refine ⟨2, ?_⟩
      dsimp only [ProgressSystem.soloIter, racingClaimSystem, racingClaimStep]
      simp only [htp, ho, ↓reduceIte, Function.update_self]

/-- Original two-thread livelock witness over `[Nontrivial P]` (illustrating
[HerlihyLuchangcoMoir2003], §1, pp. 1–2): `racingClaimSystem P` is **not lock-free** because two
active processes alternating `writeClaim` and `verifyClaim` out of phase overwrite each other's
claim on every cycle so neither operation ever completes. -/
theorem racingClaimSystem_not_isLockFree (P : Type*) [DecidableEq P] [Nontrivial P] :
    ¬ (racingClaimSystem P).IsLockFree := by
  obtain ⟨p₀, p₁, hne⟩ := exists_pair_ne P
  intro hlf
  -- Reach `{ owner := some p₀, p₀ := .verifyClaim, p₁ := .writeClaim }` in 3 steps from `init`,
  -- then repeat the 4-step livelock cycle forever:
  -- `r = 0`: `p₁` writes `some p₁` (`writeClaim → verifyClaim`)
  -- `r = 1`: `p₀` sees `some p₁ ≠ some p₀` (`verifyClaim → writeClaim`)
  -- `r = 2`: `p₀` writes `some p₀` (`writeClaim → verifyClaim`)
  -- `r = 3`: `p₁` sees `some p₀ ≠ some p₁` (`verifyClaim → writeClaim`)
  let mkThreads := ProgressSystem.twoThreads ClaimPhase.idle p₀ p₁
  let c₀ : RacingClaimState P :=
    { owner := some p₀, threads := mkThreads .verifyClaim .writeClaim }
  let c₁ : RacingClaimState P :=
    { owner := some p₁, threads := mkThreads .verifyClaim .verifyClaim }
  let c₂ : RacingClaimState P :=
    { owner := some p₁, threads := mkThreads .writeClaim .verifyClaim }
  let c₃ : RacingClaimState P :=
    { owner := some p₀, threads := mkThreads .verifyClaim .verifyClaim }
  let labels : List (StepLabel P) :=
    [.exec p₁ false, .exec p₀ false, .exec p₀ false, .exec p₁ false]
  let hlabels : labels ≠ [] := List.cons_ne_nil _ _
  let s₁ : RacingClaimState P :=
    { owner := none, threads := Function.update (fun _ : P => ClaimPhase.idle) p₀ .writeClaim }
  let s₂ : RacingClaimState P :=
    { owner := none, threads := mkThreads .writeClaim .writeClaim }
  have hr₁ : (racingClaimSystem P).Reachable s₁ :=
    (ProgressSystem.Reachable.init _).step (lbl := .invoke p₀) ⟨rfl, rfl⟩
  have hr₂ : (racingClaimSystem P).Reachable s₂ :=
    hr₁.step (lbl := .invoke p₁) ⟨by simp only [s₁, Function.update_of_ne hne.symm], rfl⟩
  have hr₃ : (racingClaimSystem P).Reachable c₀ :=
    hr₂.step (lbl := .exec p₀ false) (by
      simp only [ProgressSystem.lts, racingClaimSystem, racingClaimStep, s₂, c₀, mkThreads,
        ProgressSystem.twoThreads_fst hne, ne_eq, reduceCtorEq, not_false_eq_true,
        ProgressSystem.update_twoThreads_fst hne, and_self])
  have hcyc : (racingClaimSystem P).lts.Execution c₀ labels c₀ [c₀, c₁, c₂, c₃, c₀] := by
    refine .stepL ?_ (.stepL ?_ (.stepL ?_ (.stepL ?_ (.refl _)))) <;>
      simp [ProgressSystem.lts, racingClaimSystem, racingClaimStep, c₀, c₁, c₂, c₃, mkThreads,
        ProgressSystem.twoThreads_fst hne, ProgressSystem.twoThreads_snd,
        ProgressSystem.update_twoThreads_fst hne, ProgressSystem.update_twoThreads_snd,
        hne, hne.symm]
  let exec : (racingClaimSystem P).InfiniteExec :=
    { states := ωSequence.cycle [c₀, c₁, c₂, c₃] (List.cons_ne_nil _ _)
      labels := ωSequence.cycle labels hlabels
      reachable_zero := hr₃
      valid := LTS.OmegaExecution.cycle hlabels hcyc }
  have hexec_all : ∀ M, ∃ n ≥ M, (exec.labels n).isExec = true := fun M =>
    ⟨M, Nat.le_refl M, by
      have hm : exec.labels M ∈ labels := ωSequence.cycle_mem labels hlabels M
      simp only [labels, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> simp [h]⟩
  obtain ⟨n, _, hc⟩ := hlf exec hexec_all 0
  have hm : exec.labels n ∈ labels := ωSequence.cycle_mem labels hlabels n
  simp only [labels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h <;> simp [h] at hc

/-- Original concrete `ProgressSystem` separation of obstruction-freedom from lock-freedom
(illustrating [HerlihyLuchangcoMoir2003], §1, pp. 1–2): there exists a finite-process
concurrent-object transition system that is obstruction-free yet not lock-free. -/
theorem exists_obstructionFree_not_lockFree :
    ∃ sys : ProgressSystem Bool, sys.IsObstructionFree ∧ ¬ sys.IsLockFree :=
  ⟨racingClaimSystem Bool,
    racingClaimSystem_isObstructionFree Bool,
    racingClaimSystem_not_isLockFree Bool⟩

end Cslib.Distributed.ConcurrentObjects
