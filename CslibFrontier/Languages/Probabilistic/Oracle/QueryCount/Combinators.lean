/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Combinators for oracle query and cost budgets

Library infrastructure (no cited result): builds monadic and handler-interpretation combinators on
top of `Cslib.OracleComp.IsCostBounded` and `Cslib.ProbOracleComp.IsQueryBounded` that absorb
zero-cost sequencing (`Nat.zero_add`, `Nat.add_zero`, trailing `pure`), private coin samples,
external query steps, and `Prod.fst` projections after stateful `run_interpret`.

## Main results

* `Cslib.OracleComp.IsCostBounded.bind_zero_left`, `Cslib.OracleComp.IsCostBounded.bind_zero_right`,
  `Cslib.OracleComp.IsCostBounded.bind_pure`: zero-cost sequencing and trailing `pure` combinators.
* `Cslib.OracleComp.IsCostBounded.cont_of_liftBind`: every branch continuation of a cost-bounded
  `liftBind` inherits the outer cost budget.
* `Cslib.ProbOracleComp.isCostBounded_sample_bind`: sequencing after a private `ProbComp` sample
  without introducing `0 + n`.
* `Cslib.ProbOracleComp.isCostBounded_query_bind`,
  `Cslib.ProbOracleComp.isCostBounded_query_map_bind`: single external query (optionally mapped)
  followed by a budgeted continuation.
* `Cslib.ProbOracleComp.IsCostBounded.run_interpret_map_fst`: stateful `run_interpret` followed by
  `Prod.fst <$> ·`.
-/

public section

namespace Cslib

namespace OracleComp

universe u v

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α β : Type v} {cost : ι → ℕ}

/-- Sequencing after a zero-cost computation preserves the continuation's budget. -/
theorem IsCostBounded.bind_zero_left {program : OracleComp spec α}
    {next : α → OracleComp spec β} {n : ℕ}
    (h : IsCostBounded cost program 0) (hnext : ∀ a, IsCostBounded cost (next a) n) :
    IsCostBounded cost (program >>= next) n := by
  simpa only [Nat.zero_add] using h.bind hnext

/-- Sequencing before a zero-cost continuation preserves the first computation's budget. -/
theorem IsCostBounded.bind_zero_right {program : OracleComp spec α}
    {next : α → OracleComp spec β} {n : ℕ}
    (h : IsCostBounded cost program n) (hnext : ∀ a, IsCostBounded cost (next a) 0) :
    IsCostBounded cost (program >>= next) n := by
  simpa only [Nat.add_zero] using h.bind hnext

/-- Returning a function of the result in a trailing `pure` preserves the cost budget. -/
theorem IsCostBounded.bind_pure {program : OracleComp spec α} {n : ℕ} {f : α → β}
    (h : IsCostBounded cost program n) :
    IsCostBounded cost (program >>= fun a => Pure.pure (f a)) n :=
  h.bind_zero_right fun a => .pure (f a) 0

/-- Every branch continuation of a cost-bounded `liftBind` inherits the outer cost budget. -/
theorem IsCostBounded.cont_of_liftBind {q : ι} {cont : spec q → OracleComp spec α} {n : ℕ}
    (h : IsCostBounded cost (PFunctor.FreeM.liftBind q cont) n) (a : spec q) :
    IsCostBounded cost (cont a) n :=
  ((liftBind_iff.mp h).2 a).mono (Nat.sub_le _ _)

end OracleComp

namespace ProbOracleComp

open OracleComp

universe u

section Monadic

variable {Query : Type u} {spec : Query → Type} {α β : Type}

/-- Sequencing after a private `ProbComp` sample preserves any external cost budget. -/
theorem isCostBounded_sample_bind {cost : Query → ℕ} {s : ProbComp α}
    {next : α → ProbOracleComp spec β} {n : ℕ}
    (hnext : ∀ a, IsCostBounded (Sum.elim (fun _ => 0) cost) (next a) n) :
    IsCostBounded (Sum.elim (fun _ => 0) cost) (sample s >>= next) n :=
  (isCostBounded_sample cost s).bind_zero_left hnext

/-- A single external query followed by a continuation of cost at most `n` costs at most
`n + cost q`. -/
theorem isCostBounded_query_bind {cost : Query → ℕ} {q : Query}
    {next : spec q → ProbOracleComp spec β} {n : ℕ}
    (hnext : ∀ r, IsCostBounded (Sum.elim (fun _ => 0) cost) (next r) n) :
    IsCostBounded (Sum.elim (fun _ => 0) cost) (query q >>= next) (n + cost q) := by
  rw [Nat.add_comm]
  exact (isCostBounded_query cost q).bind hnext

/-- A mapped external query (such as `List.take k <$> query q`) followed by a continuation of cost
at most `n` costs at most `n + cost q`. -/
theorem isCostBounded_query_map_bind {cost : Query → ℕ} {q : Query} {f : spec q → α}
    {next : α → ProbOracleComp spec β} {n : ℕ}
    (hnext : ∀ a, IsCostBounded (Sum.elim (fun _ => 0) cost) (next a) n) :
    IsCostBounded (Sum.elim (fun _ => 0) cost) ((f <$> query q) >>= next) (n + cost q) := by
  rw [Nat.add_comm]
  exact ((isCostBounded_map_iff f _ _).mpr (isCostBounded_query cost q)).bind hnext

end Monadic

section Stateful

variable {Query Query' σ α : Type} {spec : Query → Type} {spec' : Query' → Type}

/-- Projecting `Prod.fst` after stateful `ProbOracleComp.IsCostBounded.run_interpret` preserves
external cost budgets. -/
theorem IsCostBounded.run_interpret_map_fst {cost : Query → ℕ} {cost' : Query' → ℕ}
    {handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)}
    (hhandler : ∀ q s,
      IsCostBounded (Sum.elim (fun _ => 0) cost') ((handler q).run s) (cost q))
    {program : ProbOracleComp spec α} {n : ℕ}
    (h : IsCostBounded (Sum.elim (fun _ => 0) cost) program n) (s : σ) :
    IsCostBounded (Sum.elim (fun _ => 0) cost')
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (sample (ProbComp.unifFin m))) handler)
        program).run s) n :=
  (isCostBounded_map_iff Prod.fst _ _).mpr (IsCostBounded.run_interpret hhandler h s)

end Stateful

end ProbOracleComp

end Cslib
