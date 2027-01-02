/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.UntilBad
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Computable newest-first event tracing for oracle handlers

Library infrastructure (no cited theorem): wraps stateful and stateless oracle handlers to prepend
zero, one, or several observed events onto a newest-first `List Ev` log using only `Functor.map`,
leaving replies, base-state transitions, and outer oracle queries unchanged.

This complements the existing logging primitives in `CslibFrontier.Languages.Probabilistic`:

* `Cslib.OracleComp.withTranscript` is `noncomputable`, targets `PMF` only, and always records one
  `⟨q, answer⟩` pair per call; `Cslib.OracleComp.withTrace` keeps the same `σ × List Ev` state
  layout (matching `Cslib.OracleComp.withBadFlag`), works over any `Functor`, allows selective or
  multi-event emission from `(s, q, r, s')`, and equals `withTranscript` definitionally at
  `fun _ q r _ => [⟨q, r⟩]`.
* `Cslib.OracleComp.map_fst_run_interpret_log` marginalizes a query-only write-only update on an
  arbitrary state type for memoryless `PMF` oracles under `OracleComp.interpret`; callers of
  `Cslib.OracleComp.traceHandler` with query-only emitters can reuse it directly.
* `Cslib.ProbOracleComp.runLog` records closed, oldest-first, non-dependent `(query, reply)` logs
  for memoryless `Q → ProbComp R` oracles;
  `Cslib.ProbOracleComp.runWith_traceHandler_eq_eval_runLog` bridges `traceHandler` to `runLog` by
  reversing and applying `List.flatMap`.

Because `[] ++ log` is definitionally `log` and `[e] ++ log` is definitionally `e :: log`,
unlogged calls and single-event calls reduce without extra list rewriting.

## Main definitions

* `Cslib.OracleComp.withTrace`: wrap a stateful handler `StateT σ m` into `StateT (σ × List Ev) m`,
  prepending `emit s q r s'` on each call.
* `Cslib.OracleComp.traceHandler`: wrap a stateless handler in `m` into `StateT (List Ev) m`,
  prepending `emit q r` on each call.

## Main results

* `Cslib.OracleComp.length_le_of_mem_support_traceHandler`: cost-bounded log-length bound for
  `OracleComp.interpret` under `traceHandler`.
* `Cslib.OracleComp.identicalUntilBad_traceHandler`: two memoryless `PMF` handlers agreeing on
  replies whose emitted batch is not bad are `IdenticalUntilBad` for any subset-monotone `bad`
  predicate on the log.
* `Cslib.ProbOracleComp.runWith_withTrace_map_fst`: forgetting the log of `withTrace` recovers the
  untraced `runWith` execution, including its final base state.
* `Cslib.ProbOracleComp.runWith_withTrace_invariant`: joint base-state and log invariant induction
  for `runWith (withTrace ...)`.
* `Cslib.ProbOracleComp.length_le_of_mem_support_runWith_withTrace`: external-cost-bounded
  log-length bound for `runWith (withTrace ...)`.
* `Cslib.ProbOracleComp.runWith_traceHandler_map_fst`: forgetting the log of `traceHandler` recovers
  memoryless `OracleComp.interpret`.
* `Cslib.ProbOracleComp.length_le_of_mem_support_runWith_traceHandler`: external-cost-bounded
  log-length bound for `runWith (traceHandler ...)`.
* `Cslib.ProbOracleComp.runWith_simulateState_traceHandler`: running a `simulateState`-wrapped
  `traceHandler` against an outer stateful `PMF` oracle collapses to `runWith` of `withTrace`.
* `Cslib.ProbOracleComp.runWith_simulateState_traceHandler_invariant`: joint log and outer-state
  invariant induction for `runWith` of `simulateState (traceHandler ...)`.
* `Cslib.ProbOracleComp.interpret_simulateState_traceHandler`: interpreting a
  `simulateState`-wrapped `traceHandler` against a memoryless `PMF` oracle collapses to `runWith`
  of `traceHandler`.
* `Cslib.ProbOracleComp.eval_run_simulateState_traceHandler`: evaluating a `simulateState`-wrapped
  `traceHandler` on `ProbOracleComp.query` against a pure oracle collapses to `runWith` of
  `traceHandler`.
* `Cslib.ProbOracleComp.runWith_traceHandler_eq_eval_runLog`: bridge from newest-first
  `traceHandler` to oldest-first `ProbOracleComp.runLog`.
* `Cslib.ProbOracleComp.tsum_uniformOfFintype_toOuterMeasure_mem_runWith_traceHandler_le`,
  `Cslib.ProbOracleComp.closeTo_bind_uniformOfFintype_interpret_of_emit_notMem`: uniform-event
  trace-hit union bound and identical-until-bad `CloseTo` averaging for `traceHandler`.
-/

public section

namespace Cslib

namespace OracleComp

section Definitions

universe u v w

variable {Query : Type u} {spec : Query → Type v} {σ Ev : Type v} {m : Type v → Type w}

/-- Wrap a stateful oracle handler to prepend `emit s q r s'` onto a newest-first event log
without changing replies, base-state transitions, or outer oracle calls. -/
@[expose] def withTrace [Functor m]
    (handler : (q : Query) → StateT σ m (spec q))
    (emit : σ → (q : Query) → spec q → σ → List Ev) :
    (q : Query) → StateT (σ × List Ev) m (spec q) :=
  fun q (s, log) => (fun (r, s') => (r, (s', emit s q r s' ++ log))) <$> handler q s

/-- Wrap a stateless oracle handler to prepend `emit q r` onto a newest-first event log without
changing replies or outer oracle calls. -/
@[expose] def traceHandler [Functor m]
    (handler : (q : Query) → m (spec q))
    (emit : (q : Query) → spec q → List Ev) :
    (q : Query) → StateT (List Ev) m (spec q) :=
  fun q log => (fun r => (r, emit q r ++ log)) <$> handler q

/-- Evaluating one `withTrace` step maps the underlying step and prepends the emitted batch. -/
@[simp, scoped grind =] theorem withTrace_apply [Functor m]
    (handler : (q : Query) → StateT σ m (spec q))
    (emit : σ → (q : Query) → spec q → σ → List Ev)
    (q : Query) (s : σ) (log : List Ev) :
    withTrace handler emit q (s, log) =
      (fun (r, s') => (r, (s', emit s q r s' ++ log))) <$> handler q s :=
  rfl

/-- Evaluating one `traceHandler` step maps the underlying call and prepends the emitted batch. -/
@[simp, scoped grind =] theorem traceHandler_apply [Functor m]
    (handler : (q : Query) → m (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (q : Query) (log : List Ev) :
    traceHandler handler emit q log =
      (fun r => (r, emit q r ++ log)) <$> handler q :=
  rfl

end Definitions

section PMF

universe u

private lemma length_le_of_mem_support_traceHandler_step {Query : Type u} {spec : Query → Type u}
    {Ev : Type u} {cost : Query → ℕ} (oracle : (q : Query) → PMF (spec q))
    (emit : (q : Query) → spec q → List Ev) (hemit : ∀ q r, (emit q r).length ≤ cost q)
    (q : Query) (st : List Ev) (res : spec q) (st' : List Ev)
    (hstep : (res, st') ∈ (traceHandler oracle emit q st).support) :
    st'.length ≤ st.length + cost q := by
  obtain ⟨r, -, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  obtain ⟨-, rfl⟩ := Prod.mk.inj heq
  rw [List.length_append, Nat.add_comm]
  exact Nat.add_le_add_left (hemit q r) st.length

/-- Under a `cost`-bounded `OracleComp`, if each call `q` emits at most `cost q` events, the
newest-first log produced by `traceHandler` grows by at most the budget `Q`. -/
theorem length_le_of_mem_support_traceHandler {Query : Type u} {spec : Query → Type u}
    {Ev α : Type u} {cost : Query → ℕ} {program : OracleComp spec α} {Q : ℕ}
    (hQ : IsCostBounded cost program Q)
    (oracle : (q : Query) → PMF (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (hemit : ∀ q r, (emit q r).length ≤ cost q)
    {log₀ log : List Ev} {a : α}
    (hmem : (a, log) ∈ ((interpret (traceHandler oracle emit) program).run log₀).support) :
    log.length ≤ log₀.length + Q :=
  hQ.measure_le (traceHandler oracle emit) List.length
    (length_le_of_mem_support_traceHandler_step oracle emit hemit) hmem

/-- Two memoryless `PMF` handlers wrapped with the same `traceHandler` emitter are
`IdenticalUntilBad` for any subset-monotone predicate `bad` on the log whenever they assign equal
probability to every reply whose emitted batch does not satisfy `bad`. -/
theorem identicalUntilBad_traceHandler {Query : Type} {spec : Query → Type} {Ev : Type}
    (first second : (q : Query) → PMF (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (bad : List Ev → Prop)
    (hmono : ∀ {l₁ l₂ : List Ev}, l₁ ⊆ l₂ → bad l₁ → bad l₂)
    (hagree : ∀ q a, ¬ bad (emit q a) → first q a = second q a) :
    IdenticalUntilBad (traceHandler first emit) (traceHandler second emit) bad := by
  have habsorb (o : (q : Query) → PMF (spec q)) (q : Query) (log : List Ev) (hlog : bad log)
      (x : spec q × List Ev) (hx : x ∈ (traceHandler o emit q log).support) : bad x.2 := by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact hmono (List.subset_append_right _ _) hlog
  refine ⟨fun q log _ a log' hlog' => ?_, habsorb first, habsorb second⟩
  by_cases hbad : bad (emit q a)
  · have hzero (o : (q : Query) → PMF (spec q)) : traceHandler o emit q log (a, log') = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hmem => by
        obtain ⟨_, -, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact hlog' (hmono (List.subset_append_left _ _) hbad)
    exact (hzero first).trans (hzero second).symm
  · classical
    simp only [traceHandler_apply, PMF.monad_map_eq_map, PMF.map_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : (a, log') = (r, emit q r ++ log)
    · rw [ite_eq_left hr, ite_eq_left hr]
      exact (Prod.mk.inj hr).1 ▸ hagree q a hbad
    · rw [ite_eq_right hr, ite_eq_right hr]

end PMF

end OracleComp

namespace ProbOracleComp

open OracleComp (sumHandler traceHandler withTrace)
open scoped ENNReal

variable {Query Query' σ Ev α : Type} {spec : Query → Type} {spec' : Query' → Type}

/-- Forgetting the event log of `OracleComp.withTrace` recovers the untraced `runWith` execution,
preserving both the output and the final base state. -/
theorem runWith_withTrace_map_fst
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (emit : σ → (q : Query) → spec q → σ → List Ev)
    (program : ProbOracleComp spec α) (s : σ) (log : List Ev) :
    (runWith (withTrace oracle emit) program (s, log)).map (Prod.map id Prod.fst) =
      runWith oracle program s :=
  runWith_map_state (withTrace oracle emit) oracle Prod.fst
    (fun _ ⟨_, _⟩ => (PMF.map_comp _ _ _).trans (PMF.map_id _))
    program (s, log)

/-- Joint base-state and event-log invariant induction for `runWith` under
`OracleComp.withTrace`. -/
theorem runWith_withTrace_invariant
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (emit : σ → (q : Query) → spec q → σ → List Ev)
    (inv : σ → List Ev → Prop)
    (hstep : ∀ q s log, inv s log → ∀ r s', (r, s') ∈ (oracle q s).support →
      inv s' (emit s q r s' ++ log))
    (program : ProbOracleComp spec α) {s₀ : σ} {log₀ : List Ev} (h₀ : inv s₀ log₀)
    {a : α} {s : σ} {log : List Ev}
    (hmem : (a, (s, log)) ∈ (runWith (withTrace oracle emit) program (s₀, log₀)).support) :
    inv s log :=
  runWith_invariant (withTrace oracle emit) (fun st => inv st.1 st.2)
    (fun q ⟨s, log⟩ hs _ _ hm => by
      obtain ⟨⟨r, s'⟩, hr, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact hstep q s log hs r s' hr)
    program (s₀, log₀) h₀ a (s, log) hmem

/-- Under an external `cost` budget (charging `0` for private samples), if each call `q` emits at
most `cost q` events, the log produced by `runWith (withTrace ...)` grows by at most `Q`. -/
theorem length_le_of_mem_support_runWith_withTrace
    {cost : Query → ℕ} {program : ProbOracleComp spec α} {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) program Q)
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (emit : σ → (q : Query) → spec q → σ → List Ev)
    (hemit : ∀ s q r s', (emit s q r s').length ≤ cost q)
    {s₀ s : σ} {log₀ log : List Ev} {a : α}
    (hmem : (a, (s, log)) ∈ (runWith (withTrace oracle emit) program (s₀, log₀)).support) :
    log.length ≤ log₀.length + Q :=
  IsCostBounded.measure_runWith_le hQ (withTrace oracle emit) (fun st => st.2.length)
    (fun q ⟨s, log⟩ _ _ hm => by
      obtain ⟨⟨r, s'⟩, -, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      dsimp only
      rw [List.length_append, Nat.add_comm]
      exact Nat.add_le_add_left (hemit s q r s') log.length)
    hmem

/-- Forgetting the event log of `OracleComp.traceHandler` recovers memoryless interpretation of
`program` against `oracle` with fresh private samples. -/
theorem runWith_traceHandler_map_fst
    (oracle : (q : Query) → PMF (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (program : ProbOracleComp spec α) (log : List Ev) :
    (runWith (traceHandler oracle emit) program log).map Prod.fst =
      OracleComp.interpret (sumHandler ProbComp.unifOracle oracle) program :=
  (runWith_map_fst_of_reply (traceHandler oracle emit) oracle
    (fun _ _ => (PMF.map_comp _ _ _).trans (PMF.map_id _)) program log).trans
    (OracleComp.evalWith_eq_interpret _ _)

/-- Under an external `cost` budget (charging `0` for private samples), if each call `q` emits at
most `cost q` events, the log produced by `runWith (traceHandler ...)` grows by at most `Q`. -/
theorem length_le_of_mem_support_runWith_traceHandler
    {cost : Query → ℕ} {program : ProbOracleComp spec α} {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) program Q)
    (oracle : (q : Query) → PMF (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (hemit : ∀ q r, (emit q r).length ≤ cost q)
    {log₀ log : List Ev} {a : α}
    (hmem : (a, log) ∈ (runWith (traceHandler oracle emit) program log₀).support) :
    log.length ≤ log₀.length + Q :=
  IsCostBounded.measure_runWith_le hQ (traceHandler oracle emit) List.length
    (OracleComp.length_le_of_mem_support_traceHandler_step oracle emit hemit) hmem

/-- Running a `simulateState`-wrapped `traceHandler` against an outer stateful `PMF` oracle
collapses to a single `runWith` of `withTrace` on the joint state `σ × List Ev`. -/
theorem runWith_simulateState_traceHandler
    (oracle : (q' : Query') → StateT σ PMF (spec' q'))
    (handler : (q : Query) → ProbOracleComp spec' (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (program : ProbOracleComp spec α) (log : List Ev) (s : σ) :
    (runWith oracle ((simulateState (traceHandler handler emit) program).run log) s).map
        (fun ((a, log'), s') => (a, (s', log'))) =
      runWith (withTrace (fun q => runWith oracle (handler q)) (fun _ q r _ => emit q r))
        program (s, log) :=
  runWith_run_interpret_map_state (traceHandler handler emit) oracle _ (fun l st => (st, l))
    (fun q l st => by
      simp only [StateT.run, OracleComp.traceHandler_apply, OracleComp.withTrace_apply,
        runWith_map, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
      rfl)
    program log s

/-- Joint log and outer-state invariant induction for a `simulateState`-wrapped `traceHandler` run
against an outer stateful `PMF` oracle. -/
theorem runWith_simulateState_traceHandler_invariant
    (oracle : (q' : Query') → StateT σ PMF (spec' q'))
    (handler : (q : Query) → ProbOracleComp spec' (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (inv : List Ev → σ → Prop)
    (hstep : ∀ q log s, inv log s → ∀ r s',
      (r, s') ∈ (runWith oracle (handler q) s).support → inv (emit q r ++ log) s')
    (program : ProbOracleComp spec α) {log₀ : List Ev} {s₀ : σ} (h₀ : inv log₀ s₀)
    {a : α} {log : List Ev} {s : σ}
    (hmem : ((a, log), s) ∈
      (runWith oracle ((simulateState (traceHandler handler emit) program).run log₀) s₀).support) :
    inv log s := by
  have hmap : (a, (s, log)) ∈
      (runWith (withTrace (fun q => runWith oracle (handler q)) (fun _ q r _ => emit q r))
        program (s₀, log₀)).support := by
    rw [← runWith_simulateState_traceHandler]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨((a, log), s), hmem, rfl⟩
  exact runWith_withTrace_invariant _ _ (fun st l => inv l st)
    (fun q st l h r st' hr => hstep q l st h r st' hr) program h₀ hmap

/-- Interpreting a `simulateState`-wrapped `traceHandler` against a memoryless `PMF` oracle
collapses to `runWith` of `traceHandler` on the interpreted per-query handler. -/
theorem interpret_simulateState_traceHandler
    (reply : (q' : Query') → PMF (spec' q'))
    (handler : (q : Query) → ProbOracleComp spec' (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (program : ProbOracleComp spec α) (log : List Ev) :
    OracleComp.interpret (sumHandler ProbComp.unifOracle reply)
        ((simulateState (traceHandler handler emit) program).run log) =
      runWith (traceHandler
        (fun q => OracleComp.interpret (sumHandler ProbComp.unifOracle reply) (handler q)) emit)
        program log := by
  have hunit (β : Type) (p : ProbOracleComp spec' β) :
      (runWith (fun q (u : Unit) => (reply q).map (·, u)) p ()).map Prod.fst =
        OracleComp.interpret (sumHandler ProbComp.unifOracle reply) p :=
    (runWith_map_fst_of_reply (fun q (u : Unit) => (reply q).map (·, u)) reply
      (fun _ _ => (PMF.map_comp _ _ _).trans (PMF.map_id _)) p ()).trans
      (OracleComp.evalWith_eq_interpret _ _)
  rw [← hunit]
  refine runWith_run_interpret_map_state (traceHandler handler emit)
    (fun q (u : Unit) => (reply q).map (·, u)) _ (fun l _ => l) (fun q l u => ?_) program log ()
  cases u
  simp only [StateT.run, OracleComp.traceHandler_apply]
  rw [← hunit _ (handler q)]
  simp only [runWith_map, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
  rfl

/-- Evaluating a `simulateState`-wrapped `traceHandler` on `ProbOracleComp.query` against a pure
oracle `H` collapses to `runWith` of `traceHandler` on `fun q => PMF.pure (H q)`. -/
theorem eval_run_simulateState_traceHandler
    (H : ∀ q : Query, spec q)
    (emit : (q : Query) → spec q → List Ev)
    (program : ProbOracleComp spec α) (init : List Ev) :
    ProbComp.eval
        (((simulateState (traceHandler (ProbOracleComp.query (spec := spec)) emit) program).run
          init).run fun q => pure (H q)) =
      runWith (traceHandler (fun q => PMF.pure (H q)) emit) program init := by
  rw [← interpret_pure_eq_eval_run, interpret_simulateState_traceHandler]
  simp only [ProbOracleComp.query, OracleComp.interpret_query]

/-- Running `traceHandler` against the evaluated replies of a memoryless `ProbComp` oracle from `[]`
matches `ProbOracleComp.runLog` with its oldest-first log reversed and mapped through `emit`. -/
theorem runWith_traceHandler_eq_eval_runLog {Q R Ev α : Type}
    (oracle : Q → ProbComp R) (emit : Q → R → List Ev)
    (program : ProbOracleComp (fun _ : Q => R) α) :
    runWith (traceHandler (fun q => ProbComp.eval (oracle q)) emit) program [] =
      (ProbComp.eval (program.runLog oracle)).map
        (fun (a, log) => (a, log.reverse.flatMap fun p => emit p.1 p.2)) := by
  rw [runLog, eval_runState]
  symm
  refine runWith_map_state _ _ (fun log : List (Q × R) => log.reverse.flatMap fun p => emit p.1 p.2)
    (fun q log => ?_) program []
  simp only [OracleComp.traceHandler_apply, ProbComp.eval_map, PMF.monad_map_eq_map, PMF.map_comp,
    Function.comp_def, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.flatMap_cons]

/-- Averaged over a uniform event `e` drawn from `Probability.PMF.uniformOfFintype Ev`, a
`cost`-bounded `ProbOracleComp` run against `traceHandler` emits `e` in its log with probability at
most `Q / |Ev|`. -/
theorem tsum_uniformOfFintype_toOuterMeasure_mem_runWith_traceHandler_le
    [Fintype Ev] [Nonempty Ev] {cost : Query → ℕ} {program : ProbOracleComp spec α} {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) program Q)
    (oracle : (q : Query) → PMF (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (hemit : ∀ q r, (emit q r).length ≤ cost q) :
    ∑' e : Ev, (Probability.PMF.uniformOfFintype Ev e) *
        (runWith (traceHandler oracle emit) program []).toOuterMeasure {z | e ∈ z.2} ≤
      (Q : ℝ≥0∞) * (Fintype.card Ev : ℝ≥0∞)⁻¹ := by
  classical
  set P := runWith (traceHandler oracle emit) program []
  have hhit : ((Probability.PMF.uniformOfFintype Ev).bind fun e =>
      P.map fun z => decide (e ∈ z.2)) true ≤
      (Q : ℝ≥0∞) * (Fintype.card Ev : ℝ≥0∞)⁻¹ := by
    refine Probability.PMF.bind_uniformOfFintype_map_true_le P (fun e z => decide (e ∈ z.2)) _
      fun z hz => ?_
    have hlen : z.2.length ≤ Q := by
      simpa using length_le_of_mem_support_runWith_traceHandler hQ oracle emit hemit hz
    simpa only [decide_eq_true_eq, one_div] using
      (Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le z.2).trans
        (mul_le_mul_left (Nat.cast_le.mpr hlen) _)
  refine le_trans (le_of_eq ?_) hhit
  rw [PMF.bind_apply]
  refine tsum_congr fun e => ?_
  rw [← PMF.toOuterMeasure_apply_singleton (P.map fun z => decide (e ∈ z.2)) true,
    PMF.toOuterMeasure_map_apply]
  simp [Set.preimage]

/-- If `oracle1 e` and `oracle2` agree whenever `e` is not in `emit q r`, and `emit` emits at most
`cost q` events per query, then running a `cost`-bounded `ProbOracleComp` against `oracle1 e` for a
uniform `e` drawn from `Probability.PMF.uniformOfFintype Ev` is within statistical distance
`Q / |Ev|` of running against `oracle2`. -/
theorem closeTo_bind_uniformOfFintype_interpret_of_emit_notMem
    [Fintype Ev] [Nonempty Ev] {cost : Query → ℕ}
    (oracle₁ : Ev → (q : Query) → PMF (spec q))
    (oracle₂ : (q : Query) → PMF (spec q))
    (emit : (q : Query) → spec q → List Ev)
    (hemit : ∀ q r, (emit q r).length ≤ cost q)
    (hagree : ∀ e q r, e ∉ emit q r → oracle₁ e q r = oracle₂ q r)
    {prog : ProbOracleComp spec α} {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) prog Q) :
    Probability.CloseTo
      ((Probability.PMF.uniformOfFintype Ev).bind fun e =>
        OracleComp.interpret (sumHandler ProbComp.unifOracle (oracle₁ e)) prog)
      (OracleComp.interpret (sumHandler ProbComp.unifOracle oracle₂) prog)
      ((Q : ℝ≥0∞) * (Fintype.card Ev : ℝ≥0∞)⁻¹) := by
  classical
  have hpoint (e : Ev) : Probability.CloseTo
      (OracleComp.interpret (sumHandler ProbComp.unifOracle (oracle₁ e)) prog)
      (OracleComp.interpret (sumHandler ProbComp.unifOracle oracle₂) prog)
      ((runWith (traceHandler oracle₂ emit) prog []).toOuterMeasure {z | e ∈ z.2}) := by
    have hub : IdenticalUntilBad (traceHandler (oracle₁ e) emit) (traceHandler oracle₂ emit)
        (fun log => e ∈ log) :=
      (OracleComp.identicalUntilBad_traceHandler (oracle₁ e) oracle₂ emit (e ∈ ·)
        (fun h he => h he) fun q r hq => hagree e q r hq).probOracleComp
    have hclose := (hub.closeTo_run prog []).map Prod.fst
    rw [hub.bad_eq, runWith_traceHandler_map_fst, runWith_traceHandler_map_fst] at hclose
    exact hclose
  intro event
  rw [← PMF.bind_const (Probability.PMF.uniformOfFintype Ev)
    (OracleComp.interpret (sumHandler ProbComp.unifOracle oracle₂) prog),
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine (tsum_le_tsum fun e => mul_le_mul_right (hpoint e event) _).trans ?_
  simp only [mul_add, tsum_add]
  exact add_le_add le_rfl
    (tsum_uniformOfFintype_toOuterMeasure_mem_runWith_traceHandler_le hQ oracle₂ emit hemit)

-- `withTrace` recovers `OracleComp.withTranscript` definitionally for `fun _ q r _ => [⟨q, r⟩]`.
private example {Q S : Type} {R : Q → Type} (oracle : (q : Q) → StateT S PMF (R q)) :
    withTrace oracle (fun _ q r _ => [⟨q, r⟩]) = OracleComp.withTranscript oracle :=
  rfl

-- Boundary witness: selective/multi-event newest-first ordering, pre/post-state observation, and
-- zero-event emission on a computable `Id` handler.
private example :
    let step : ℕ → StateT ℕ Id ℕ := fun q s => (q + s, s + 1)
    let emit : ℕ → ℕ → ℕ → ℕ → List ℕ := fun s q r s' =>
      if q = 0 then [] else [r, s + s']
    let s₁ : ℕ × ℕ × List ℕ := Id.run ((withTrace step emit 0).run (10, []))
    let s₂ : ℕ × ℕ × List ℕ := Id.run ((withTrace step emit 5).run s₁.2)
    s₁ = (10, (11, [])) ∧ s₂ = (16, (12, [16, 23])) := by
  dsimp only
  decide +kernel

-- Negative witness: subset-monotonicity of `bad` is necessary for `identicalUntilBad_traceHandler`
-- (an exact-length predicate `l.length = 1` is not absorbing once another event is emitted).
private example :
    ¬ OracleComp.IdenticalUntilBad
      (traceHandler (fun _ : Unit => PMF.pure ()) (fun _ _ => [()]))
      (traceHandler (fun _ : Unit => PMF.pure ()) (fun _ _ => [()]))
      (fun l => l.length = 1) := by
  intro h
  have habs := h.absorb_first () [()] rfl ((), [(), ()]) (by simp)
  simp at habs

end ProbOracleComp

end Cslib
