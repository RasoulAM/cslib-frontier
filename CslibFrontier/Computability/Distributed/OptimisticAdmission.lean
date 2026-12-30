/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Optimistic admission over an append-only log

A worker reads a mutable reference and a coherent log. A positive read saves just the revision
and the number of conflicting records for that revision. An attempt compares these two fields
atomically at use and consumes the worker's ticket even on failure. Other workers and log writers
can interleave freely. An accepted attempt is an output at that instant, not a persistent right.

This original model assumes immutable revision identities, append-only evidence and unbounded
counters. Returning to a previous revision is allowed. A lost ticket models a worker restart.

## Main results

* `safe_iff` characterizes sound conflict classifiers by a single-record preservation law.
* `frequently_admits` derives recurring success from separate read and attempt scheduling after
  interference ceases for one worker and revision. Unrelated writes may continue forever.
-/

public section

namespace Cslib.Distributed.OptimisticAdmission

open Filter

variable {R P W : Type*}

/-- Read-time decision and the records that require revalidation of that decision. -/
structure Gate (R P : Type*) where
  /-- Eligibility on a revision and a newest-first log. -/
  check : R → List P → Bool
  /-- Does appending this record advance the revision's conflict counter? -/
  conflicts : R → P → Bool

/-- A positive read binds a revision and a generation of its evidence. -/
structure Ticket (R : Type*) where
  /-- Immutable identity sampled through the branch reference. -/
  revision : R
  /-- The number of conflicting publications observed at the read. -/
  generation : ℕ
  deriving @[expose] DecidableEq

/-- Public revision and log, with a private ticket slot per worker. -/
structure State (R P W : Type*) where
  /-- Current value of the reference. -/
  head : R
  /-- Immutable records in reverse publication order. -/
  log : List P
  /-- An empty slot conveys no authority. -/
  slot : W → Option (Ticket R)

/-- An arbitrary initial log with no outstanding reads. -/
@[expose] def start (r : R) (xs : List P) : State R P W := ⟨r, xs, fun _ => none⟩

/-- Labels are inputs. Even a failed attempt is schedulable. -/
inductive Event (R P W : Type*) where
  /-- Retarget the branch, possibly back to an earlier revision. -/
  | move (r : R)
  /-- Publish one immutable record. -/
  | post (p : P)
  /-- Refresh one worker's slot, clearing it on a negative read. -/
  | observe (w : W)
  /-- Try admission and consume the ticket. -/
  | attempt (w : W)
  /-- Lose the local observation without attempting admission. -/
  | reset (w : W)

variable (g : Gate R P)

/-- An uncounted record cannot invalidate a positive check. -/
@[expose] def Preserves : Prop :=
  ∀ r xs p, g.check r xs = true → g.conflicts r p = false → g.check r (p :: xs) = true

/-- Current comparison key, computable without rerunning the eligibility check. -/
@[expose] def stamp (s : State R P W) : Ticket R :=
  ⟨s.head, s.log.countP (g.conflicts s.head)⟩

/-- Success output of an attempt by `w`, evaluated in the pre-state. -/
@[expose] def Admits (s : State R P W) (w : W) : Prop := s.slot w = some (stamp g s)

variable [DecidableEq W]

/-- The state effect of an attempt is the same on both outcomes. -/
@[expose] def machine : FLTS (State R P W) (Event R P W) where
  tr s
    | .move r => { s with head := r }
    | .post p => { s with log := p :: s.log }
    | .observe w =>
      let ticket := if g.check s.head s.log then some (stamp g s) else none
      { s with slot := Function.update s.slot w ticket }
    | .attempt w | .reset w => { s with slot := Function.update s.slot w none }

private def Valid (s : State R P W) : Prop :=
  ∀ w t, s.slot w = some t →
    t.generation ≤ s.log.countP (g.conflicts t.revision) ∧
    (t.generation = s.log.countP (g.conflicts t.revision) → g.check t.revision s.log = true)

private theorem valid_step (hg : Preserves g) (s : State R P W) (hs : Valid g s)
    (e : Event R P W) : Valid g ((machine g).tr s e) := by
  intro w t ht
  cases e with
  | move => exact hs w t ht
  | post p =>
    obtain ⟨hle, heq⟩ := hs w t ht
    change t.generation ≤ (p :: s.log).countP (g.conflicts t.revision) ∧
      (t.generation = (p :: s.log).countP (g.conflicts t.revision) →
        g.check t.revision (p :: s.log) = true)
    by_cases h : g.conflicts t.revision p = true
    · rw [List.countP_cons_of_pos h]
      exact ⟨Nat.le_succ_of_le hle, fun h' => False.elim (by omega)⟩
    · rw [List.countP_cons_of_neg h]
      exact ⟨hle, fun h' => hg _ _ _ (heq h') (Bool.eq_false_iff.mpr h)⟩
  | observe v =>
    by_cases hw : w = v
    · subst v
      by_cases h : g.check s.head s.log = true
      · simp only [machine, Function.update_self, h, ↓reduceIte, Option.some.injEq] at ht
        subst t
        exact ⟨le_rfl, fun _ => h⟩
      · simp [machine, h] at ht
    · exact hs w t (by simpa [machine, hw] using ht)
  | attempt v | reset v =>
    by_cases hw : w = v
    · simp [machine, hw] at ht
    · exact hs w t (by simpa [machine, hw] using ht)

/-- All interleavings are safe for worker `w` iff every eligibility-destroying publication
is counted. Necessity uses only an observation and one intervening publication. -/
theorem safe_iff (w : W) :
    (∀ r xs (es : List (Event R P W)),
      let s := (machine g).mtr (start r xs) es
      Admits g s w → g.check s.head s.log = true) ↔ Preserves g := by
  constructor
  · intro h r xs p hok hskip
    apply h r xs [.observe w, .post p]
    simp [Admits, FLTS.mtr, machine, start, stamp, hok, hskip]
  · intro hg r xs es s h
    have hv : Valid g s := by
      apply List.foldlRecOn es (machine g).tr (motive := Valid g)
      · simp [Valid, start]
      · exact fun a ha e _ => valid_step g hg a ha e
    exact (hv w (stamp g s) h).2 rfl

/-- Interference is relative to one revision and worker. Competing attempts are harmless. -/
@[expose] def Quiet (r : R) (w : W) : Event R P W → Prop
  | .move v => v = r
  | .post p => g.conflicts r p = false
  | .reset v => v ≠ w
  | .observe _ | .attempt _ => True

private theorem quiet_step (hg : Preserves g) {r : R} {w : W} {s : State R P W}
    {e : Event R P W} (hq : Quiet g r w e) (hr : s.head = r) (hok : g.check r s.log = true) :
    let t := (machine g).tr s e
    t.head = r ∧ g.check r t.log = true ∧
      (e = .observe w ∨ (Admits g s w ∧ e ≠ .attempt w) → Admits g t w) := by
  subst r
  cases e with
  | move v =>
    change v = s.head at hq
    subst v
    exact ⟨rfl, hok, fun h => (h.resolve_left (by simp)).1⟩
  | post p =>
    change g.conflicts s.head p = false at hq
    refine ⟨rfl, hg _ _ _ hok hq, fun h => ?_⟩
    simpa [Admits, stamp, machine, hq] using (h.resolve_left (by simp)).1
  | observe v =>
    refine ⟨rfl, hok, fun h => ?_⟩
    by_cases hw : w = v
    · simp [Admits, machine, stamp, hw, hok]
    · simpa [Admits, machine, stamp, hw] using (h.resolve_left (by simp [Ne.symm hw])).1
  | attempt v =>
    refine ⟨rfl, hok, fun h => ?_⟩
    obtain ⟨ha, hn⟩ := h.resolve_left (by simp)
    have hw : w ≠ v := fun h => hn (by rw [h])
    simpa [Admits, machine, stamp, hw] using ha
  | reset v =>
    change v ≠ w at hq
    refine ⟨rfl, hok, fun h => ?_⟩
    simpa [Admits, machine, stamp, Ne.symm hq] using (h.resolve_left (by simp)).1

/-- After a single positive check and the last interference, recurring observations and
attempts by the same worker yield recurring successful attempts. Neither scheduling hypothesis
requires the worker to have a ticket. There is no bound on the delay between actions. -/
theorem frequently_admits (hg : Preserves g) {w : W} {n : ℕ}
    {ss : ωSequence (State R P W)} {es : ωSequence (Event R P W)}
    (run : (machine g).toLTS.OmegaExecution ss es)
    (hok : g.check (ss n).head (ss n).log = true)
    (hq : ∀ i ≥ n, Quiet g (ss n).head w (es i))
    (reads : ∃ᶠ i in atTop, es i = .observe w)
    (tries : ∃ᶠ i in atTop, es i = .attempt w) :
    ∃ᶠ i in atTop, es i = .attempt w ∧ Admits g (ss i) w := by
  have step (i : ℕ) : (machine g).tr (ss i) (es i) = ss (i + 1) := run i
  have ready (i : ℕ) (hi : n ≤ i) :
      (ss i).head = (ss n).head ∧ g.check (ss n).head (ss i).log = true := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨rfl, hok⟩
    | succ k hk ih =>
      have h := quiet_step g hg (hq k hk) ih.1 ih.2
      rw [← step k]
      exact ⟨h.1, h.2.1⟩
  refine frequently_atTop.mpr fun k => ?_
  obtain ⟨a, ha, read⟩ := frequently_atTop.mp reads (max n k)
  obtain ⟨b, hb, attempt⟩ := frequently_atTop.mp tries (a + 1)
  by_contra no
  have saved (i : ℕ) (hi : a + 1 ≤ i) : Admits g (ss i) w := by
    induction i, hi using Nat.le_induction with
    | base =>
      have h := ready a (by omega)
      rw [← step a]
      exact (quiet_step g hg (hq a (by omega)) h.1 h.2).2.2 (.inl read)
    | succ j hj ih =>
      have h := ready j (by omega)
      rw [← step j]
      exact (quiet_step g hg (hq j (by omega)) h.1 h.2).2.2
        (.inr ⟨ih, fun he => no ⟨j, by omega, he, ih⟩⟩)
  exact no ⟨b, by omega, attempt, saved b hb⟩

end Cslib.Distributed.OptimisticAdmission
