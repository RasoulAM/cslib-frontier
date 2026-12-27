/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Hierarchy
import CslibFrontier.Foundations.Data.OmegaSequence.Cycle

/-!
# Separating Lock-Freedom from Wait-Freedom: Two-Step `CAS` Counter

Original two-step optimistic `CAS` fetch-and-increment counter model (`casCounterSystem`)
illustrating `CAS`-loop starvation ([MoirShavit2007], §1.1.3, p. 1-6): lock-free over finite
process sets (`casCounterSystem_isLockFree`), yet not wait-free whenever at least two processes
exist (`casCounterSystem_not_isWaitFree`).

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.CASCounterPhase`,
  `Cslib.Distributed.ConcurrentObjects.CASCounterState`,
  `Cslib.Distributed.ConcurrentObjects.casCounterStep`,
  `Cslib.Distributed.ConcurrentObjects.casCounterSystem`: two-step optimistic `CAS` counter state
  machine and `ProgressSystem` instance.

## Main results

* `Cslib.Distributed.ConcurrentObjects.casCounterSystem_isLockFree`,
  `Cslib.Distributed.ConcurrentObjects.casCounterSystem_not_isWaitFree`,
  `Cslib.Distributed.ConcurrentObjects.exists_lockFree_not_waitFree`: strict separation of
  lock-freedom from wait-freedom.

## References

* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

/-- Local execution phase of a process in the two-step `CAS` fetch-and-increment counter
([MoirShavit2007], §1.1.3, p. 1-6). -/
inductive CASCounterPhase where
  /-- No pending operation. -/
  | idle
  /-- Ready to read the current value of the shared counter. -/
  | readCounter
  /-- Read `expected` from the shared counter; ready to execute `CAS(&counter, expected,
  expected + 1)`, retrying from `readCounter` on failure. -/
  | tryCAS (expected : ℕ)
  deriving @[expose] DecidableEq

/-- Global configuration of the two-step `CAS` fetch-and-increment counter over processes `P`. -/
@[ext]
structure CASCounterState (P : Type*) where
  /-- Shared `CAS` register holding the current counter value. -/
  counter : ℕ
  /-- Per-process local control phase. -/
  threads : P → CASCounterPhase

namespace CASCounterPhase

/-- Bounded solo-progress rank when `counter` is unchanged across non-completing steps. -/
private def rank (counter : ℕ) : CASCounterPhase → ℕ
  | .idle => 0
  | .tryCAS expected => if expected = counter then 1 else 3
  | .readCounter => 2

end CASCounterPhase

/-- Single implementation step of process `p` in the two-step `CAS` fetch-and-increment counter,
returning `(nextState, completed)`. -/
@[expose]
def casCounterStep {P : Type*} [DecidableEq P]
    (s : CASCounterState P) (p : P) : CASCounterState P × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .readCounter =>
    ({ s with threads := Function.update s.threads p (.tryCAS s.counter) }, false)
  | .tryCAS expected =>
    if s.counter = expected then
      ({ counter := expected + 1, threads := Function.update s.threads p .idle }, true)
    else
      ({ s with threads := Function.update s.threads p .readCounter }, false)

private theorem casCounterStep_threads_of_ne {P : Type*} [DecidableEq P]
    (s : CASCounterState P) {p q : P} (hqp : q ≠ p) :
    (casCounterStep s p).1.threads q = s.threads q := by
  unfold casCounterStep
  split <;> (try split) <;> simp only [Function.update_of_ne hqp]

/-- Original two-step optimistic `CAS` fetch-and-increment counter model (illustrating the `CAS`
retry-loop starvation mechanism discussed in [MoirShavit2007], §1.1.3, p. 1-6):
each operation reads `c := counter` in one step and attempts `CAS(&counter, c, c + 1)` in the next,
retrying from `readCounter` whenever a concurrent `CAS` has modified `counter`. -/
@[expose]
def casCounterSystem (P : Type*) [DecidableEq P] : ProgressSystem P where
  State := CASCounterState P
  init := { counter := 0, threads := fun _ => .idle }
  Active s p := s.threads p ≠ .idle
  Invoke s p s' :=
    s.threads p = .idle ∧ s' = { s with threads := Function.update s.threads p .readCounter }
  step := casCounterStep
  invoke_only_idle := fun ⟨hp, _⟩ hact => hact hp
  active_after_invoke := fun ⟨_, h⟩ => h ▸ by simp
  invoke_frame_active := fun ⟨_, h⟩ hqp => h ▸ by simp [Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hfalse
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | readCounter =>
      simp only [casCounterStep, htp, ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    | tryCAS exp =>
      simp only [casCounterStep, htp] at hfalse ⊢
      split_ifs at hfalse ⊢
      simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p hact htrue
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | readCounter => exact Bool.noConfusion (by simpa only [casCounterStep, htp] using htrue)
    | tryCAS exp =>
      simp only [casCounterStep, htp] at htrue ⊢
      split_ifs at htrue ⊢
      simp only [ne_eq, Function.update_self, not_true_eq_false, not_false_eq_true]
  step_frame_active := fun _ hqp => by simp only [ne_eq, casCounterStep_threads_of_ne _ hqp]

/-- Original lock-freedom proof for `casCounterSystem` over finitely many processes (`[Finite P]`,
illustrating [MoirShavit2007], §1.1.3, p. 1-6). -/
theorem casCounterSystem_isLockFree (P : Type*) [DecidableEq P] [Finite P] :
    (casCounterSystem P).IsLockFree := by
  refine ProgressSystem.isLockFree_of_bounded_shared_changes
    (sys := casCounterSystem P)
    (shared := CASCounterState.counter)
    (Committed := fun _ _ => False)
    (rank := fun s p => CASCounterPhase.rank s.counter (s.threads p))
    ?_ (fun _ _ _ h => h) (fun _ h => False.elim h) ?_ ?_
  · intro s p hact hfalse hsh_ne
    exfalso
    cases htp : s.threads p with
    | idle => exact hact htp
    | readCounter =>
      simp only [casCounterSystem, casCounterStep, htp] at hsh_ne
      exact hsh_ne rfl
    | tryCAS exp =>
      simp only [casCounterSystem, casCounterStep, htp] at hfalse hsh_ne
      split_ifs at hfalse hsh_ne
      exact hsh_ne rfl
  · intro s p hact hfalse _
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | readCounter =>
      simp only [casCounterSystem, casCounterStep, htp, Function.update_self, CASCounterPhase.rank,
        ↓reduceIte]
      omega
    | tryCAS exp =>
      simp only [casCounterSystem, casCounterStep, htp] at hfalse ⊢
      by_cases hc : s.counter = exp
      · simp only [hc, ↓reduceIte] at hfalse
        exact Bool.noConfusion hfalse
      · have hne : exp ≠ s.counter := Ne.symm hc
        simp only [hc, ↓reduceIte, Function.update_self, CASCounterPhase.rank, hne]
        omega
  · intro s p q _ _ hsh_eq hqp
    dsimp only [casCounterSystem] at hsh_eq ⊢
    rw [hsh_eq, casCounterStep_threads_of_ne s hqp]

/-- Original `CAS`-starvation witness over `[Nontrivial P]` (illustrating [MoirShavit2007], §1.1.3,
p. 1-6): `casCounterSystem P` is **not wait-free** because a fast process repeatedly invoking,
reading, and succeeding at `CAS` starves a slow process whose `CAS` continually sees a stale
counter value and retries forever. -/
theorem casCounterSystem_not_isWaitFree (P : Type*) [DecidableEq P] [Nontrivial P] :
    ¬ (casCounterSystem P).IsWaitFree := by
  obtain ⟨slow, fast, hne⟩ := exists_pair_ne P
  intro hwf
  -- Periodic 5-step starvation schedule:
  -- `r = 0`: `slow` steps (`readCounter → tryCAS k`)
  -- `r = 1`: `fast` invokes (`idle → readCounter`)
  -- `r = 2`: `fast` steps (`readCounter → tryCAS k`)
  -- `r = 3`: `fast` steps and completes (`tryCAS k → idle`, `counter := k + 1`)
  -- `r = 4`: `slow` steps and fails `CAS` (`tryCAS k → readCounter`)
  let mkThreads := ProgressSystem.twoThreads CASCounterPhase.idle slow fast
  let stateAt (n : ℕ) : CASCounterState P :=
    let k := n / 5
    match n % 5 with
    | 0 => { counter := k, threads := mkThreads .readCounter .idle }
    | 1 => { counter := k, threads := mkThreads (.tryCAS k) .idle }
    | 2 => { counter := k, threads := mkThreads (.tryCAS k) .readCounter }
    | 3 => { counter := k, threads := mkThreads (.tryCAS k) (.tryCAS k) }
    | _ => { counter := k + 1, threads := mkThreads (.tryCAS k) .idle }
  let labels : List (StepLabel P) :=
    [.exec slow false, .invoke fast, .exec fast false, .exec fast true, .exec slow false]
  let hlabels : labels ≠ [] := List.cons_ne_nil _ _
  let labelAt := ωSequence.cycle labels hlabels
  have hreach₀ : (casCounterSystem P).Reachable (stateAt 0) :=
    (ProgressSystem.Reachable.init _).step (lbl := .invoke slow)
      ⟨rfl, by
        simp only [stateAt, Nat.zero_mod, Nat.zero_div, mkThreads, casCounterSystem,
          ProgressSystem.twoThreads_snd_eq_dflt hne]⟩
  have hvalid : ∀ n, (casCounterSystem P).lts.Tr (stateAt n) (labelAt n) (stateAt (n + 1)) := by
    intro n
    have hmod_cases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hmod_cases with hm | hm | hm | hm | hm
    · have hdiv : (n + 1) / 5 = n / 5 := by omega
      have hm' : (n + 1) % 5 = 1 := by omega
      simp [stateAt, labelAt, labels, hm, hm', hdiv, ProgressSystem.lts, casCounterSystem,
        casCounterStep, mkThreads, ProgressSystem.twoThreads_fst hne,
        ProgressSystem.update_twoThreads_fst hne]
    · have hdiv : (n + 1) / 5 = n / 5 := by omega
      have hm' : (n + 1) % 5 = 2 := by omega
      simp [stateAt, labelAt, labels, hm, hm', hdiv, ProgressSystem.lts, casCounterSystem,
        mkThreads, ProgressSystem.twoThreads_snd, ProgressSystem.update_twoThreads_snd]
    · have hdiv : (n + 1) / 5 = n / 5 := by omega
      have hm' : (n + 1) % 5 = 3 := by omega
      simp [stateAt, labelAt, labels, hm, hm', hdiv, ProgressSystem.lts, casCounterSystem,
        casCounterStep, mkThreads, ProgressSystem.twoThreads_snd,
        ProgressSystem.update_twoThreads_snd]
    · have hdiv : (n + 1) / 5 = n / 5 := by omega
      have hm' : (n + 1) % 5 = 4 := by omega
      simp [stateAt, labelAt, labels, hm, hm', hdiv, ProgressSystem.lts, casCounterSystem,
        casCounterStep, mkThreads, ProgressSystem.twoThreads_snd,
        ProgressSystem.update_twoThreads_snd]
    · have hdiv : (n + 1) / 5 = n / 5 + 1 := by omega
      have hm' : (n + 1) % 5 = 0 := by omega
      simp [stateAt, labelAt, labels, hm, hm', hdiv, ProgressSystem.lts, casCounterSystem,
        casCounterStep, mkThreads, ProgressSystem.twoThreads_fst hne,
        ProgressSystem.update_twoThreads_fst hne]
  let exec : (casCounterSystem P).InfiniteExec :=
    { states := stateAt
      labels := labelAt
      reachable_zero := hreach₀
      valid := hvalid }
  have hact₀ : (casCounterSystem P).Active (exec.states 0) slow := by
    simp only [exec, stateAt, Nat.zero_mod, casCounterSystem, mkThreads,
      ProgressSystem.twoThreads_fst hne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hinf_slow : ∀ M ≥ 0, ∃ n ≥ M,
      (exec.labels n).isExec = true ∧ (exec.labels n).proc = slow := fun M _ =>
    let ⟨n, hn, h⟩ := ωSequence.exists_ge_cycle_eq labels hlabels (i := 0) (by simp [labels]) M
    ⟨n, hn, by simp [exec, labelAt, h, labels]⟩
  obtain ⟨n, _, hdone⟩ := hwf exec slow 0 hact₀ hinf_slow
  have hm : exec.labels n ∈ labels := ωSequence.cycle_mem labels hlabels n
  simp only [labels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h <;> simp [h, hne.symm] at hdone

/-- Original concrete `ProgressSystem` separation of lock-freedom from wait-freedom (illustrating
[MoirShavit2007], §1.1.3, p. 1-6): there exists a finite-process concurrent-object transition
system that is lock-free yet not wait-free. -/
theorem exists_lockFree_not_waitFree :
    ∃ sys : ProgressSystem Bool, sys.IsLockFree ∧ ¬ sys.IsWaitFree :=
  ⟨casCounterSystem Bool, casCounterSystem_isLockFree Bool, casCounterSystem_not_isWaitFree Bool⟩

end Cslib.Distributed.ConcurrentObjects
