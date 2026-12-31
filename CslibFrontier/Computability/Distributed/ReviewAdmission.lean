/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.OptimisticAdmission

/-!
# Revision-indexed review admission

An original model of the labelled, trusted, complete whole-review fragment of Frontier's
`scripts/queue_pr.py` at `74bbbffee9a7e714640a1d5ef5ad0f82dd3de82b`. Compare
`review_record_check` (strictly later responses) and `read_record` (positive evidence).
Revision identities are resolved, context identifiers are authenticated and a different
context from the author represents an independent reviewer. These are input assumptions.
The parser, edited posts, restack chains and external queue are outside this model.

The comparison at use includes an objection counter. This is a proposed discipline.
The existing enqueue request names only the head in this projection.

## Main results

* `preserves` proves that counting just the objections on the selected revision suffices.
* `evidence_of_admits` extracts a non-author approval and a witness for every objection from
  the current log after arbitrary concurrent updates.
* `must_count_objection` proves pointwise necessity among classifiers independent of history.
-/

public section

namespace Cslib.Distributed.ReviewAdmission

open OptimisticAdmission

/-- A normalized labelled verdict. A listed override records an explicit reason already
checked by the parser. -/
inductive Verdict (A : Type*) where
  /-- Approval, with the reviewers whose requests it explicitly supersedes. -/
  | approve (overrides : List A)
  /-- A substantive objection. -/
  | request

/-- One trusted whole review. Publication order can differ from timestamp order. -/
structure Review (R A : Type*) where
  /-- Resolved revision identity. -/
  revision : R
  /-- Reviewing context, distinct from an account login. -/
  reviewer : A
  /-- Submission time in a shared unit. Ties do not count as later. -/
  posted : ℕ
  /-- Normalized decision. -/
  verdict : Verdict A

variable {R A W : Type*} [DecidableEq R] [DecidableEq A] (author : A)

/-- A positive, non-author verdict on this exact revision. -/
@[expose] def approves (r : R) (a : Review R A) : Bool :=
  decide (a.revision = r ∧ a.reviewer ≠ author) &&
    match a.verdict with
    | .approve _ => true
    | .request => false

/-- Only objections on the selected revision invalidate tickets. -/
@[expose] def objects (r : R) (q : Review R A) : Bool :=
  decide (q.revision = r) &&
    match q.verdict with
    | .approve _ => false
    | .request => true

/-- A strictly later approval by the objector or an explicit override. -/
@[expose] def answers (r : R) (q a : Review R A) : Bool :=
  approves author r a && decide (q.posted < a.posted) &&
    match a.verdict with
    | .approve ids => decide (a.reviewer = q.reviewer ∨ q.reviewer ∈ ids)
    | .request => false

/-- Require positive evidence and check every objection separately. -/
@[expose] def eligible (r : R) (xs : List (Review R A)) : Bool :=
  xs.any (approves author r) &&
    xs.all fun q => !objects r q || xs.any (answers author r q)

/-- Optimistic admission with a counter of objections per revision. -/
@[expose] def gate : Gate R (Review R A) := ⟨eligible author, objects⟩

private theorem eligible_iff (r : R) (xs : List (Review R A)) :
    eligible author r xs = true ↔
      (∃ a ∈ xs, approves author r a = true) ∧
      ∀ q ∈ xs, objects r q = true → ∃ a ∈ xs, answers author r q a = true := by
  simp [eligible, or_iff_not_imp_left]

/-- Every uncounted publication preserves all old witnesses and creates no new obligation. -/
theorem preserves : Preserves (gate (R := R) author) := by
  intro r xs p h hp
  obtain ⟨⟨a, ha, ok⟩, clear⟩ := (eligible_iff author r xs).mp h
  refine (eligible_iff author r _).mpr ⟨⟨a, List.mem_cons_of_mem _ ha, ok⟩, ?_⟩
  intro q hq obj
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd obj (Bool.eq_false_iff.mp hp)
  obtain ⟨b, hb, later⟩ := clear q hq obj
  exact ⟨b, List.mem_cons_of_mem _ hb, later⟩

/-- At the comparison point, every admitted attempt has an approval and a clearing witness
for each applicable objection, even if the worker has been delayed across other attempts. -/
theorem evidence_of_admits [DecidableEq W] (w : W) (r : R) (xs : List (Review R A))
    (es : List (Event R (Review R A) W)) :
    let s := (machine (gate author)).mtr (start r xs) es
    Admits (gate author) s w →
      (∃ a ∈ s.log, approves author s.head a = true) ∧
      ∀ q ∈ s.log, objects s.head q = true → ∃ a ∈ s.log, answers author s.head q a = true := by
  intro s h
  exact (eligible_iff author _ _).mp ((safe_iff (gate author) w).mpr (preserves author) r xs es h)

/-- Every classifier satisfying the preservation law must count every current objection
when a non-author exists. A simultaneous approval witnesses necessity even at time zero. -/
theorem must_count_objection (f : R → Review R A → Bool)
    (hf : Preserves ⟨eligible author, f⟩) {other : A} (hne : other ≠ author)
    (r : R) (q : Review R A) (hq : objects r q = true) : f r q = true := by
  let a : Review R A := ⟨r, other, q.posted, .approve []⟩
  have ok : eligible author r [a] = true := by simp [eligible, a, approves, objects, hne]
  by_contra h
  have added : eligible author r [q, a] = true := hf r [a] q ok (Bool.eq_false_iff.mpr h)
  have := ((eligible_iff author r _).mp added).2 q List.mem_cons_self hq
  simp [answers, a] at this

-- Positive read, same-head objection, then the comparison at use. With no counted records
-- the stale ticket passes even though the current eligibility check fails.
private example :
    let weak : Gate ℕ (Review ℕ ℕ) := ⟨eligible 0, fun _ _ => false⟩
    let s := start (W := ℕ) 7 [Review.mk 7 1 1 (.approve [])]
    let es := [Event.observe 3, .post (Review.mk 7 2 2 .request)]
    let t := (machine weak).mtr s es
    Admits weak t 3 ∧ eligible 0 t.head t.log = false ∧
      ¬ Admits (gate 0) ((machine (gate 0)).mtr s es) 3 := by
  simp only [Admits]
  decide

-- A positive, non-author review at one revision cannot authorize a new revision.
-- The old observation remains in the slot even after the move.
private example :
    let s := start (W := ℕ) 7 [Review.mk 7 1 1 (.approve [])]
    let t := (machine (gate 0)).mtr s [.observe 3, .move 8]
    (t.slot 3).isSome = true ∧ ¬ Admits (gate 0) t 3 ∧ eligible 0 t.head t.log = false := by
  simp only [Admits]
  decide

-- Author approval, tied timestamps, wrong reviewer and incomplete supersession all fail.
private example :
    let q := Review.mk 7 1 2 .request
    let p := Review.mk 7 2 2 .request
    eligible 0 7 [⟨7, 0, 3, .approve []⟩] = false ∧
    eligible 0 7 [⟨7, 1, 2, .approve []⟩, q] = false ∧
    eligible 0 7 [⟨7, 2, 3, .approve []⟩, q] = false ∧
    eligible 0 7 [⟨7, 3, 3, .approve [1]⟩, p, q] = false ∧
    eligible 0 7 [⟨7, 1, 3, .approve []⟩, q] = true := by decide

-- A stale reader, a second reader after resolution, unrelated traffic and a retry.
private example :
    let g : Gate ℕ (Review ℕ ℕ) := gate 0
    let s := start (W := ℕ) 7 []
    let t := (machine g).mtr s [.post ⟨7, 1, 1, .approve []⟩, .observe 3,
      .post ⟨7, 2, 2, .request⟩, .post ⟨7, 1, 3, .approve [2]⟩, .observe 4,
      .post ⟨8, 2, 4, .request⟩, .post ⟨7, 2, 5, .approve []⟩]
    let u := (machine g).mtr t [.attempt 4, .observe 3]
    ¬ Admits g t 3 ∧ Admits g t 4 ∧ ¬ Admits g u 4 ∧ Admits g u 3 := by
  simp only [Admits]
  decide

-- The same infinite input stream starves a global counter and succeeds on every attempt
-- with the selective counter. Both checks are continuously positive. Each intervening
-- publication is a distinct objection on another revision.
open Filter in
private example (global : Bool) :
    let g : Gate ℕ (Review ℕ ℕ) := ⟨eligible 0, fun r p => global || objects r p⟩
    ∃ (ss : ωSequence (State ℕ (Review ℕ ℕ) Unit)) (es : ωSequence (Event ℕ (Review ℕ ℕ) Unit)),
      (machine g).toLTS.OmegaExecution ss es ∧ ss 0 = start 7 [⟨7, 1, 0, .approve []⟩] ∧
      (∀ i, (ss i).head = 7 ∧ eligible 0 7 (ss i).log = true) ∧
      (∃ᶠ i in atTop, es i = .observe ()) ∧ (∃ᶠ i in atTop, es i = .attempt ()) ∧
      ∀ i, es i = .attempt () → (Admits g (ss i) () ↔ global = false) := by
  intro g
  let noise (i : ℕ) : Review ℕ ℕ := ⟨8, 2, i, .request⟩
  let es : ωSequence (Event ℕ (Review ℕ ℕ) Unit) := ⟨fun i =>
    if i % 3 = 0 then .observe () else if i % 3 = 1 then .post (noise i) else .attempt ()⟩
  let init : State ℕ (Review ℕ ℕ) Unit := start 7 [⟨7, 1, 0, .approve []⟩]
  let ss : ωSequence (State ℕ (Review ℕ ℕ) Unit) :=
    ⟨fun i => (machine g).mtr init (es.take i)⟩
  have step (i : ℕ) : ss (i + 1) = (machine g).tr (ss i) (es i) := by
    simp only [ss, ωSequence.get_fun, ωSequence.take_succ', FLTS.mtr_concat_eq]
  have ready (i : ℕ) : (ss i).head = 7 ∧ eligible 0 7 (ss i).log = true := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      rw [step]
      have h := preserves (R := ℕ) 0 7 (ss i).log (noise i) ih.2 rfl
      simp only [es, ωSequence.get_fun]
      split
      · exact ih
      split
      · exact ⟨ih.1, h⟩
      · exact ih
  refine ⟨ss, es, fun i => (step i).symm, rfl, ready, frequently_atTop.mpr ?_,
    frequently_atTop.mpr ?_, ?_⟩
  · intro k
    exact ⟨3 * k, by omega, by simp [es]⟩
  · intro k
    exact ⟨3 * k + 2, by omega, by simp [es, show (3 * k + 2) % 3 = 2 by omega]⟩
  intro i hi
  have hi' : i % 3 = 2 := by
    by_cases h : i % 3 = 0
    · simp [es, h] at hi
    by_cases h' : i % 3 = 1
    · simp [es, h'] at hi
    omega
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  have hr : es j = .observe () := by simp [es, show j % 3 = 0 by omega]
  have hp : es (j + 1) = .post (noise (j + 1)) := by
    simp [es, show (j + 1) % 3 = 1 by omega]
  rw [step (j + 1), step j, hp, hr]
  simp [Admits, stamp, machine, g, (ready j).1, (ready j).2, List.countP_cons, objects, noise]

end Cslib.Distributed.ReviewAdmission
