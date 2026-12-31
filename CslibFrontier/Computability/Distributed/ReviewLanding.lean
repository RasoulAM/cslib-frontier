/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ReviewAdmission
import Mathlib.Order.Filter.Finite

/-!
# Resolving substantive objections through landing

This proposed protocol for one contribution extends the whole-review model. Participants follow
their roles. Publication is inclusion in an authoritative newest-first log. A worker can be
delayed indefinitely between observing this log and acting. Queue entry grants no final right.
Workers processing the queued contribution use the optimistic machine for the final review gate.
The first successful attempt ends this instance. Later inputs to the machine are ignored.

Each request remains an obligation across changes of head. Only the original objector or a
maintainer can close it. A closure identifies an occurrence by the number of records preceding
it in publication order. A closure grants no approval. Approval alone closes no concern.

## Main results

* `pending_eq_nil_iff` relates the executable scan to separate later witnesses for every occurrence.
* `landing_evidence` extracts those witnesses and current approval at the first successful attempt.
* `eventually_lands` needs a stable candidate, a response for each remaining concern, positive
  review, and recurring service. It allows continued publication of approvals and closures.

The stamp comparison must be serialized with publication at the irreversible decision. This is
a specification, not a guarantee of any GitHub API. CI and dependencies are separate.
-/

public section

namespace Cslib.Distributed.ReviewLanding

open OptimisticAdmission ReviewAdmission Filter

/-- Fixed roles and an explicit choice of how a recorded resolution applies to a candidate. -/
structure Policy (R A : Type*) where
  /-- Authoring context, excluded from independent approval. -/
  author : A
  /-- Authenticated maintainer role for this instance. -/
  maintainer : A → Bool
  /-- Whether a closure recorded for the first revision applies to the second one. -/
  applies : R → R → Bool

/-- A review or an explicit resolution. Publication order determines which came first. -/
inductive Entry (R A : Type*) where
  /-- A trusted whole verdict, with requests representing substantive objections. -/
  | verdict (v : Review R A)
  /-- A separate decision about the request at position `index`, recorded for `revision`. -/
  | close (index : ℕ) (actor : A) (revision : R)

/-- An occurrence has a stable zero-based position in the append-only history. -/
structure Concern (A : Type*) where
  /-- Number of records published before this request. -/
  index : ℕ
  /-- Context that raised this request. -/
  objector : A

variable {R A W : Type*}

/-- Only a substantive request opens a concern. -/
@[expose] def objector : Entry R A → Option A
  | .verdict ⟨_, a, _, .request⟩ => some a
  | _ => none

variable (p : Policy R A) [DecidableEq A]

/-- A closure must target the occurrence, have authority and apply to the candidate. -/
@[expose] def resolves (r : R) (q : Concern A) : Entry R A → Bool
  | .close index actor revision =>
    decide (q.index = index) && (decide (actor = q.objector) || p.maintainer actor) &&
      p.applies revision r
  | .verdict _ => false

/-- Scan oldest first. Extending the log does not renumber earlier concerns. -/
@[expose] def pending (r : R) : List (Entry R A) → List (Concern A)
  | [] => []
  | a :: xs =>
    match objector a with
    | some b => ⟨xs.length, b⟩ :: pending r xs
    | none => (pending r xs).filter fun q => !resolves p r q a

private theorem not_request {a : Entry R A} {q : Concern A} {r : R}
    (h : resolves p r q a = true) : objector a = none := by
  cases a with
  | verdict => simp [resolves] at h
  | close => rfl

private theorem pending_iff (r : R) (c : Concern A) (xs : List (Entry R A)) :
    c ∈ pending p r xs ↔
      ∃ newer q older, xs = newer ++ q :: older ∧ objector q = some c.objector ∧
        c.index = older.length ∧ ∀ a ∈ newer, resolves p r c a = false := by
  induction xs with
  | nil => simp [pending]
  | cons a xs ih =>
    have step : c ∈ pending p r (a :: xs) ↔
        (objector a = some c.objector ∧ c.index = xs.length) ∨
        (c ∈ pending p r xs ∧ resolves p r c a = false) := by
      cases ha : objector a with
      | none => simp [pending, ha]
      | some b =>
        have no : resolves p r c a = false :=
          Bool.eq_false_iff.mpr fun h => by
            rw [not_request p h] at ha
            contradiction
        cases c
        simp [pending, ha, no, and_comm, eq_comm]
    rw [step, ih]
    constructor
    · rintro (⟨ho, hi⟩ | ⟨⟨newer, q, older, rfl, ho, hi, no⟩, hn⟩)
      · exact ⟨[], a, xs, rfl, ho, hi, by simp⟩
      · exact ⟨a :: newer, q, older, rfl, ho, hi, by simpa using And.intro hn no⟩
    · rintro ⟨_ | ⟨b, newer⟩, q, older, he, ho, hi, no⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact .inl ⟨ho, hi⟩
      · obtain ⟨rfl, hx⟩ := List.cons.inj he
        exact .inr ⟨⟨newer, q, older, hx, ho, hi, fun x hm => no x (by simp [hm])⟩,
          no a (by simp)⟩

/-- The scan is empty exactly when every occurrence has a resolution published after it. -/
theorem pending_eq_nil_iff (r : R) (xs : List (Entry R A)) :
    pending p r xs = [] ↔
      ∀ newer q older b, xs = newer ++ q :: older → objector q = some b →
        ∃ a ∈ newer, resolves p r ⟨older.length, b⟩ a = true := by
  constructor
  · intro h newer q older b he hq
    by_contra no
    have hm := (pending_iff p r ⟨older.length, b⟩ xs).mpr
      ⟨newer, q, older, he, hq, rfl, fun a ha => Bool.eq_false_iff.mpr fun hr => no ⟨a, ha, hr⟩⟩
    simp [h] at hm
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨i, b⟩ hc
    obtain ⟨newer, q, older, he, ho, hi, no⟩ := (pending_iff p r ⟨i, b⟩ xs).mp hc
    change i = older.length at hi
    subst i
    obtain ⟨a, ha, hr⟩ := h newer q older b he ho
    exact Bool.eq_false_iff.mp (no a ha) hr

variable [DecidableEq R]

/-- Project to the original whole-review model. Closure creates no review evidence. -/
@[expose] def review? : Entry R A → Option (Review R A)
  | .verdict v => some v
  | .close .. => none

private theorem keep_review {r : R} {xs : List (Entry R A)} {a : Entry R A}
    (h : objector a = none)
    (ok : eligible p.author r (xs.filterMap review?) = true) :
    eligible p.author r ((a :: xs).filterMap review?) = true := by
  cases a with
  | close => exact ok
  | verdict v =>
    apply ReviewAdmission.preserves p.author r _ v ok
    cases v with
    | mk rev reviewer posted verdict =>
      cases verdict with
      | request => contradiction
      | approve => simp [gate, objects]

/-- Count every request on the contribution, including those submitted on earlier heads. -/
@[expose] def landingGate : Gate R (Entry R A) where
  check r xs := eligible p.author r (xs.filterMap review?) && (pending p r xs).isEmpty
  conflicts _ a := (objector a).isSome

/-- Neither a closure nor an approval creates an obligation. -/
theorem preserves : Preserves (landingGate p) := by
  intro r xs a ok hp
  simp only [landingGate, Bool.and_eq_true, List.isEmpty_iff, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at ok hp ⊢
  exact ⟨keep_review p hp ok.1, by simp [pending, hp, ok.2]⟩

variable {ss : ωSequence (State R (Entry R A) W)} {es : ωSequence (Event R (Entry R A) W)}

/-- The queued instance ends at the first successful attempt by any worker.
The infinite stream represents the available schedule, including unused inputs. -/
@[expose] def LandsAt (states : ωSequence (State R (Entry R A) W))
    (events : ωSequence (Event R (Entry R A) W)) (i : ℕ) : Prop :=
  IsLeast {j | ∃ w, events j = .attempt w ∧
    Admits (landingGate p) (states j) w} i

variable [DecidableEq W]

/-- Every substantive objection published before landing has a later applicable resolution
in the log at landing. The current head also has its own independent approval. -/
theorem landing_evidence {r : R} {xs : List (Entry R A)} {i : ℕ}
    (init : ss 0 = start r xs)
    (run : (machine (landingGate p)).toLTS.OmegaExecution ss es)
    (land : LandsAt p ss es i) :
    eligible p.author (ss i).head ((ss i).log.filterMap review?) = true ∧
      ∀ newer q older b, (ss i).log = newer ++ q :: older → objector q = some b →
        ∃ actor revision, Entry.close older.length actor revision ∈ newer ∧
          (actor = b ∨ p.maintainer actor = true) ∧ p.applies revision (ss i).head = true := by
  have reached : (machine (landingGate p)).mtr (start r xs) (es.take i) = ss i := by
    clear land
    induction i with
    | zero => exact init.symm
    | succ i ih =>
      rw [ωSequence.take_succ', FLTS.mtr_concat_eq, ih]
      exact run i
  obtain ⟨w, _, ha⟩ := land.1
  have h := (safe_iff (landingGate p) w).mpr (preserves p) r xs (es.take i)
  rw [reached] at h
  have ok := h ha
  simp only [landingGate, Bool.and_eq_true, List.isEmpty_iff,
    pending_eq_nil_iff] at ok
  refine ⟨ok.1, fun newer q older b he ho => ?_⟩
  obtain ⟨a, hm, hr⟩ := ok.2 newer q older b he ho
  cases a with
  | verdict => contradiction
  | close index actor rev =>
    simp only [resolves, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨rfl, auth⟩, applies⟩ := hr
    exact ⟨actor, rev, hm, auth, applies⟩

private theorem quiet_window {w : W} {n i j : ℕ}
    (run : (machine (landingGate p)).toLTS.OmegaExecution ss es)
    (stable : ∀ k ≥ n, Quiet (landingGate p) (ss n).head w (es k))
    (hi : n ≤ i) (hj : i ≤ j) :
    (ss j).head = (ss i).head ∧
      (eligible p.author (ss n).head ((ss i).log.filterMap review?) = true →
        eligible p.author (ss n).head ((ss j).log.filterMap review?) = true) ∧
      pending p (ss n).head (ss j).log ⊆
        pending p (ss n).head (ss i).log := by
  -- Moves may restore the stable head, so track that head from the start of the window.
  have head (k) (hk : n ≤ k) : (ss k).head = (ss n).head := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have step : (machine (landingGate p)).tr (ss k) (es k) = ss (k + 1) := run k
      have h := stable k hk
      rw [← step]
      cases he : es k with
      | move v =>
        rw [he] at h
        exact h
      | _ => exact ih
  refine ⟨(head j (hi.trans hj)).trans (head i hi).symm, ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact ⟨id, List.Subset.refl _⟩
  | succ k hk ih =>
    have step : (machine (landingGate p)).tr (ss k) (es k) = ss (k + 1) := run k
    have h := stable k (hi.trans hk)
    rw [← step]
    cases he : es k with
    | post a =>
      rw [he] at h
      change (objector a).isSome = false at h
      rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
      simp only [machine, pending, h]
      exact ⟨fun ha => keep_review p h (ih.1 ha),
        fun _ hq => ih.2 (List.mem_filter.mp hq).1⟩
    | _ => exact ih

/-- After the last interference, finitely many pending concerns can receive answers at
unrelated, unbounded times. An approval may already exist. Once all are present, separate
recurring reads and attempts by one worker suffice for some worker to land. -/
theorem eventually_lands {n : ℕ} {w : W}
    (run : (machine (landingGate p)).toLTS.OmegaExecution ss es)
    (stable : ∀ i ≥ n, Quiet (landingGate p) (ss n).head w (es i))
    (review : ∃ i ≥ n, eligible p.author (ss n).head ((ss i).log.filterMap review?) = true)
    (responses : ∀ q ∈ pending p (ss n).head (ss n).log,
      ∃ i ≥ n, ∃ a, es i = .post a ∧ resolves p (ss n).head q a = true)
    (reads : ∃ᶠ i in atTop, es i = .observe w)
    (tries : ∃ᶠ i in atTop, es i = .attempt w) :
    ∃ i, LandsAt p ss es i := by
  classical
  let left (i : ℕ) := pending p (ss n).head (ss i).log
  have cleared : ∀ᶠ j in atTop, ∀ q ∈ {q | q ∈ left n}, q ∉ left j := by
    apply (eventually_all_finite (left n).finite_toSet).mpr
    intro q hq
    obtain ⟨i, hi, a, post, ok⟩ := responses q hq
    have step : (machine (landingGate p)).tr (ss i) (es i) = ss (i + 1) := run i
    have gone : q ∉ left (i + 1) := by
      simp [left, ← step, post, machine, pending, not_request p ok, ok]
    exact eventually_atTop.mpr ⟨i + 1, fun j hj h =>
      gone ((quiet_window p run stable (Nat.le_succ_of_le hi) hj).2.2 h)⟩
  obtain ⟨i, hi, ok⟩ := review
  obtain ⟨j, no, hj⟩ := (cleared.and (eventually_ge_atTop i)).exists
  have hn := hi.trans hj
  have win := quiet_window p run stable le_rfl hn
  have empty : left j = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun q hq => no q (win.2.2 hq) hq
  have ready : (landingGate p).check (ss j).head (ss j).log = true := by
    rw [win.1]
    have kept := (quiet_window p run stable hi hj).2.1 ok
    exact Bool.and_eq_true_iff.mpr ⟨kept, by
      change (left j).isEmpty = true
      rw [empty]
      rfl⟩
  have hits := frequently_admits _ (preserves p) run ready
    (fun k hk => by
      rw [win.1]
      exact stable k (hn.trans hk)) reads tries
  obtain ⟨k, hk, ha⟩ := hits.exists
  have ex : ∃ i, ∃ v, es i = .attempt v ∧ Admits (landingGate p) (ss i) v :=
    ⟨k, w, hk, ha⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩

-- Objector and maintainer can each close the concern after a revision change.
-- Independent approval, even with supersession, cannot do that work by itself.
private example :
    let p : Policy ℕ ℕ := ⟨0, (· == 3), (· == ·)⟩
    let g := landingGate p
    let q := Entry.verdict (Review.mk 7 1 1 .request)
    let a := Entry.verdict (Review.mk 8 2 2 (.approve [1]))
    g.check 8 [a, q] = false ∧ g.check 8 [.close 0 2 8, a, q] = false ∧
      g.check 8 [.close 0 1 8, a, q] = true ∧ g.check 8 [.close 0 3 8, a, q] = true ∧
      g.check 8 [.close 0 3 7, a, q] = false ∧ g.check 8 [.close 0 3 8, q] = false := by
  decide

-- A decision only covers the specified prior occurrence. Two identical entries have
-- different positions. A decision about a future position has no effect.
private example :
    let g := landingGate (Policy.mk (0 : ℕ) (fun _ => false) (· == ·))
    let q := Entry.verdict (Review.mk 7 1 1 .request)
    let a := Entry.verdict (Review.mk 7 2 2 (.approve [1]))
    g.check 7 [a, .close 0 1 7, q, q] = false ∧
      g.check 7 [a, .close 1 1 7, .close 0 1 7, q, q] = true ∧
      g.check 7 [a, q, .close 1 1 7] = false := by decide

-- A worker already has a ticket when a concern is published. Its first attempt fails.
-- The objector approves and closes, then the worker takes a fresh observation and lands.
private example :
    let p : Policy ℕ ℕ := ⟨0, (· == 3), (· == ·)⟩
    let g := landingGate p
    let init := start (W := Unit) 7 [Entry.verdict (Review.mk 7 1 0 (.approve []))]
    let es : ωSequence (Event ℕ (Entry ℕ ℕ) Unit) := ⟨fun i => match i with
      | 0 => .observe ()
      | 1 => .post (.verdict ⟨7, 2, 1, .request⟩)
      | 2 => .attempt ()
      | 3 => .post (.verdict ⟨7, 2, 2, .approve []⟩)
      | 4 => .post (.close 1 2 7)
      | _ => if i % 2 = 1 then .observe () else .attempt ()⟩
    let ss : ωSequence (State ℕ (Entry ℕ ℕ) Unit) :=
      ⟨fun i => (machine g).mtr init (es.take i)⟩
    (machine g).toLTS.OmegaExecution ss es ∧ ss 0 = init ∧
      Admits g (ss 1) () ∧ ¬ Admits g (ss 2) () ∧ LandsAt p ss es 6 := by
  intro p g init es ss
  have blocked : ¬ Admits g (ss 2) () := by
    simp only [Admits]
    decide
  refine ⟨fun i => ?_, rfl, rfl, blocked, ⟨(), rfl, rfl⟩, ?_⟩
  · exact (show (machine g).tr (ss i) (es i) = ss (i + 1) by
      simp only [ss, ωSequence.get_fun, ωSequence.take_succ', FLTS.mtr_concat_eq])
  · rintro j ⟨⟨⟩, he, hj⟩
    by_contra! h
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

end Cslib.Distributed.ReviewLanding
