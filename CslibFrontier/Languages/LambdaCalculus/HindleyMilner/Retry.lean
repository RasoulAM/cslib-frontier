/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchReadback
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Reserve

/-!
# Doubling the capacity of HM instance slots

The syntax-only reserve can badly overestimate the number of descriptors
surviving unification. Try two descriptors per use, then double only on a
capacity error. The reserve occurs in the termination proof alone. A type
error, even on the first attempt, is conclusive.

This is an optional host driver for a sequence of PRAM invocations. It
retains the last inspection and the cumulative machine charge. Control and
preparing each new table on the host are outside that charge.

## Main results

* `Batch.retryFrom` terminates with a history of the invocations.
* `Batch.retry_iff` characterizes the resulting typings of the source.
* `Batch.History.attempts` and `Batch.History.slots` bound the invocations
  and the final capacity by the syntax-only reserve.
* `Batch.History.final` relates the final inspection to a single conclusive
  run, including on inputs rejected for type errors.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM RoundTable

namespace Batch

variable {rule : WriteRule} (machine : ∀ n, Kernel rule n) (n : ℕ) (p : Plan)

/-- Extra slot positions at attempt `i`, counting from zero. -/
@[expose] def capacity (i : ℕ) := 2 ^ (i + 1) - 1

theorem slot_size (i : ℕ) : capacity i + 1 = 2 ^ (i + 1) :=
  Nat.sub_add_cancel (Nat.two_pow_pos _)

theorem capacity_strict : StrictMono capacity := by
  intro i j lt
  have h := Nat.pow_lt_pow_right (show 1 < 2 by decide) (Nat.succ_lt_succ lt)
  rw [← slot_size, ← slot_size] at h
  exact Nat.lt_of_succ_lt_succ h

/-- The final table and accumulated PRAM resources of all attempts. -/
structure Retry where
  /-- Zero-based index of the last attempt. -/
  last : ℕ
  /-- Verdict, usage of the last invocation and its graph. -/
  result : Inspection
  /-- Cost of all invocations, sharing space between attempts. -/
  used : Usage

/-- Evidence of precisely which invocations were made. Discarding an
intermediate graph does not discard its charge. -/
inductive History : ℕ → Retry → Prop
  /-- Acceptance and rejection both finish the search. -/
  | stop {i out} : inspect machine n (capacity i) p = some out →
      out.answer.verdict ≠ .exhausted → History i ⟨i, out, out.answer.usage⟩
  /-- Only a full slot permits a retry. -/
  | grow {i out rest} : inspect machine n (capacity i) p = some out →
      out.answer.verdict = .exhausted → History (i + 1) rest →
      History i { rest with used := out.answer.usage.thenDo rest.used }

variable {n p} {b i : ℕ} {out : Inspection} {res : Retry}

private theorem cannot_fail (ord : p.Ordered n 0)
    (missing : inspect machine n b p = none) : False := by
  have ran := terminates machine b ord
  rw [← inspect_answer, missing] at ran
  exact Bool.false_ne_true ran

private theorem small (ord : p.Ordered n 0)
    (ran : inspect machine n b p = some out) (full : out.answer.verdict = .exhausted) :
    b < reserve (p.jobs n) := by
  exact lt_of_not_ge (fun fits =>
    (concludes ord (Inspection.ran ran) Empty Unit).not_exhausted (Plan.ordered_jobs ord)
      fits full)

/-- Run successively larger batches, retaining the original input plan.
The termination measure and invocation history are erased at runtime. -/
def retryFrom (ord : p.Ordered n 0) (i : ℕ) : {res // History machine n p i res} :=
  match ran : inspect machine n (capacity i) p with
  | none => False.elim (cannot_fail machine ord ran)
  | some out =>
    match answer : out.answer.verdict with
    | .exhausted =>
      let rest := retryFrom ord (i + 1)
      ⟨_, .grow ran answer rest.property⟩
    | .rejected => ⟨_, .stop ran (by rw [answer]; simp)⟩
    | .complete _ => ⟨_, .stop ran (by rw [answer]; simp)⟩
termination_by reserve (p.jobs n) - capacity i
decreasing_by
  exact Nat.sub_lt_sub_left (small machine ord ran answer) (capacity_strict (Nat.lt_succ_self _))

/-- Automatic capacity selection. The only absent case is an ill-scoped input. -/
def retry (n : ℕ) (e : Expr) : Option Retry :=
  match eq : plan n e with
  | none => none
  | some _ => some (retryFrom machine (plan_ordered eq) 0).val

variable {machine}

theorem History.final (h : History machine n p i res) :
    inspect machine n (capacity res.last) p = some res.result ∧
    res.result.answer.verdict ≠ .exhausted := by
  induction h with
  | stop ran done => exact ⟨ran, done⟩
  | grow _ _ _ ih => exact ih

variable {e : Expr} {Base X : Type*} {Δ : List (Mono Base X)} {a : Mono Base X}

theorem retry_spec (machine : ∀ n, Kernel rule n) (eq : plan n e = some p) :
    ∃ res, retry machine n e = some res ∧ History machine n p 0 res := by
  unfold retry
  split
  · rename_i missing
    rw [eq] at missing
    contradiction
  · rename_i q planned
    obtain rfl := Option.some.inj (planned.symm.trans eq)
    exact ⟨_, rfl, (retryFrom machine (plan_ordered planned) 0).property⟩

theorem plan_of_retry (ran : retry machine n e = some res) : ∃ p, plan n e = some p := by
  unfold retry at ran
  split at ran
  · contradiction
  · exact ⟨_, by assumption⟩

theorem retry_isSome (machine : ∀ n, Kernel rule n) (e : Expr) (n : ℕ) :
    (retry machine n e).isSome ↔ e.Scoped n := by
  rw [← plan_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, ran⟩
    exact plan_of_retry ran
  · rintro ⟨_, eq⟩
    obtain ⟨res, ran, _⟩ := retry_spec machine eq
    exact ⟨res, ran⟩

theorem history_of_retry (eq : plan n e = some p) (ran : retry machine n e = some res) :
    History machine n p 0 res := by
  obtain ⟨_, ok, hist⟩ := retry_spec machine eq
  obtain rfl := Option.some.inj (ok.symm.trans ran)
  exact hist

theorem retry_iff (ok : retry machine Δ.length e = some res) :
    res.result.answer.verdict.Admits (Region.curry Δ a) ↔ Typing (Δ.map Scheme.mono) e a := by
  obtain ⟨_, eq⟩ := plan_of_retry ok
  have hist := history_of_retry eq ok
  exact iff eq (Inspection.ran hist.final.1) hist.final.2

theorem History.start_le (h : History machine n p i res) : i ≤ res.last := by
  induction h with
  | stop => exact le_rfl
  | grow _ _ _ ih => exact Nat.le_of_succ_le ih

theorem History.before (h : History machine n p i res) {j : ℕ} (lo : i ≤ j) (lt : j < res.last) :
    ∃ out, inspect machine n (capacity j) p = some out ∧ out.answer.verdict = .exhausted := by
  induction h with
  | stop => exact (Nat.not_le.mpr lt lo).elim
  | @grow i out _ ran full _ ih =>
    rcases lo.eq_or_lt with rfl | le
    · exact ⟨_, ran, full⟩
    · exact ih le lt

theorem History.attempts (h : History machine n p 0 res) (ord : p.Ordered n 0) :
    res.last + 1 ≤ max 1 (Nat.clog 2 (reserve (p.jobs n) + 1)) := by
  cases hlast : res.last with
  | zero => exact le_max_left _ _
  | succ i =>
    obtain ⟨_, ran, full⟩ := h.before (Nat.zero_le i) (by omega)
    have lt := small machine ord ran full
    apply le_trans _ (le_max_right _ _)
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    rw [← slot_size]
    exact Nat.succ_lt_succ lt

theorem History.slots (h : History machine n p 0 res) (ord : p.Ordered n 0) :
    capacity res.last + 1 ≤ 2 * max 1 (reserve (p.jobs n)) := by
  cases hlast : res.last with
  | zero => exact Nat.mul_le_mul_left 2 (le_max_left 1 _)
  | succ i =>
    obtain ⟨_, ran, full⟩ := h.before (Nat.zero_le i) (by omega)
    have lt := small machine ord ran full
    rw [slot_size, pow_succ, Nat.mul_comm, ← slot_size]
    exact Nat.mul_le_mul_left 2 (le_trans lt (le_max_right _ _))

end Batch

end Cslib.LambdaCalculus.HindleyMilner
