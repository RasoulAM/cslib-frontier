/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Potential-bounded external cost accounting for stateful oracle handlers

Reusable potential induction principle
`Cslib.ProbOracleComp.simulateState_isCostBounded_potential` bounding the total external query cost
emitted by `ProbOracleComp.simulateState` under a stateful handler equipped with a state potential
`pot : ρ → ℕ`, independent of the caller's query count. The unit-cost `OracleComp.interpret`
specialization `Cslib.ProbOracleComp.isQueryBounded_run_interpret_of_potential` follows directly.

## Main results

* `Cslib.ProbOracleComp.simulateState_isCostBounded_potential`: any stateful handler whose per-step
  external `cost` is paid for by a drop in `pot : ρ → ℕ` produces a `pot s₀`-cost-bounded execution
  from initial state `s₀`.
-/

public section

namespace Cslib.ProbOracleComp

open Cslib

/-- State-potential external cost bound for `ProbOracleComp.simulateState`, independent of the
caller's query count: if each call pays for its external `cost` out of the drop in `pot : ρ → ℕ`
(in continuation-passing form), then simulating any `program` from `s₀` costs at most `pot s₀`. -/
theorem simulateState_isCostBounded_potential {QIn QOut ρ α : Type}
    {specIn : QIn → Type} {specOut : QOut → Type} {cost : QIn → ℕ}
    (handler : (q : QOut) → StateT ρ (ProbOracleComp specIn) (specOut q)) (pot : ρ → ℕ)
    (hstep : ∀ q s (cont : specOut q × ρ → ProbOracleComp specIn (α × ρ)),
      (∀ x, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (cont x) (pot x.2)) →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) ((handler q).run s >>= cont) (pot s))
    (program : ProbOracleComp specOut α) (s₀ : ρ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      ((simulateState handler program).run s₀) (pot s₀) := by
  induction program using ProbOracleComp.induction generalizing s₀ with
  | pure a => exact .pure (a, s₀) (pot s₀)
  | sample_bind _ _ ih =>
    simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
      bind_assoc, pure_bind]
    exact isCostBounded_sample_bind fun i => ih i s₀
  | query_bind q _ ih =>
    simp only [simulateState_bind, simulateState_query, StateT.run_bind]
    exact hstep q s₀ _ fun x => ih x.1 x.2

/-- Any stateful handler that preserves a state potential `rem : σ → ℕ` at each step (charging any
external queries emitted by `handler q s` against the drop in `rem`) yields a `rem s`-query-bounded
execution on every `ProbOracleComp`. -/
theorem isQueryBounded_run_interpret_of_potential {Query Query' α σ : Type}
    {spec : Query → Type} {spec' : Query' → Type}
    {handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)}
    (rem : σ → ℕ)
    (hstep : ∀ {γ : Type} (q : Query) (s : σ) (k : spec q × σ → ProbOracleComp spec' γ),
      (∀ res, (k res).IsQueryBounded (rem res.2)) →
      ((handler q s) >>= k).IsQueryBounded (rem s))
    (prog : ProbOracleComp spec α) (s : σ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        handler)
      prog).run s).IsQueryBounded (rem s) :=
  simulateState_isCostBounded_potential handler rem (fun q s k hk => hstep q s k hk) prog s

end Cslib.ProbOracleComp
