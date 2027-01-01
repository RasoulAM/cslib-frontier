/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Support-restricted query and cost budgets for randomized oracle programs

Connects `Cslib.ProbOracleComp.IsQueryBounded` and `Cslib.OracleComp.IsCostBounded` with the
support of private `ProbComp` samples and leading external queries.

## Main results

* `Cslib.OracleComp.exists_eq_pure_of_isQueryBounded_zero`: a `0`-query-bounded oracle computation
  is pure.
* `Cslib.ProbOracleComp.not_isQueryBounded_zero_of_query_bind`: a program that starts with an
  external query is not `0`-query bounded.
* `Cslib.ProbOracleComp.isCostBounded_sample_bind_on_support`: a private sample costs no external
  query cost, so the continuation's cost budget is needed only on the sample's support.
* `Cslib.ProbOracleComp.isQueryBounded_sample_bind_on_support`: unit-cost specialization of
  `isCostBounded_sample_bind_on_support` for `IsQueryBounded`.
* `Cslib.ProbOracleComp.isQueryBounded_sample_bind_iff`: `sample s >>= next` is `n`-query bounded
  if and only if `next a` is `n`-query bounded for every `a ∈ s.eval.support`.
-/

public section

namespace Cslib.ProbOracleComp

open Cslib

universe u v

variable {Query α β : Type} {spec : Query → Type}

/-- A `0`-query-bounded oracle computation is pure. -/
theorem _root_.Cslib.OracleComp.exists_eq_pure_of_isQueryBounded_zero {ι : Type u}
    {spec : OracleSpec.{u, v} ι} {α : Type v} {program : OracleComp spec α}
    (h : program.IsQueryBounded 0) : ∃ a, program = pure a := by
  cases h with
  | pure a _ => exact ⟨a, rfl⟩

/-- A program that starts with an external query is not `0`-query bounded. -/
theorem not_isQueryBounded_zero_of_query_bind {q : Query}
    {next : spec q → ProbOracleComp spec α} :
    ¬ (query q >>= next).IsQueryBounded 0 := fun h => by
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
  simp at h1

/-- A private sample carries no external query cost: the continuation's cost budget is needed only
on the possible outcomes of the sample. -/
theorem isCostBounded_sample_bind_on_support {cost : Query → ℕ} {s : ProbComp α}
    {next : α → ProbOracleComp spec β} {n : ℕ}
    (hnext : ∀ a ∈ s.eval.support,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (next a) n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (sample s >>= next) n := by
  simpa only [Nat.zero_add] using
    (isCostBounded_sample cost s).bind_on_support fun a ha =>
      hnext a (by rwa [support_sample] at ha)

/-- A private sample costs no external queries: the continuation's budget is needed only on the
possible outcomes of the sample. -/
theorem isQueryBounded_sample_bind_on_support {s : ProbComp α}
    {next : α → ProbOracleComp spec β} {n : ℕ}
    (hnext : ∀ a ∈ s.eval.support, (next a).IsQueryBounded n) :
    (sample s >>= next).IsQueryBounded n :=
  isCostBounded_sample_bind_on_support hnext

/-- A private sample carries no external query cost: `sample s >>= next` is `n`-query bounded if
and only if `next a` is `n`-query bounded for every supported outcome `a ∈ s.eval.support`. -/
theorem isQueryBounded_sample_bind_iff {s : ProbComp α}
    {next : α → ProbOracleComp spec β} {n : ℕ} :
    (sample s >>= next).IsQueryBounded n ↔ ∀ a ∈ s.eval.support, (next a).IsQueryBounded n := by
  refine ⟨fun h => ?_, isQueryBounded_sample_bind_on_support⟩
  induction s using OracleComp.induction with
  | pure a =>
    intro b hb
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    subst hb
    exact h
  | query_bind k cont ih =>
    intro b hb
    rw [PFunctor.FreeM.bind_eq_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨i, -, hi⟩ := hb
    have h' := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 i
    rw [Sum.elim_inl, Nat.sub_zero] at h'
    exact ih i h' b hi

end Cslib.ProbOracleComp
