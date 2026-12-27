/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Transcript
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators

/-!
# Computable sticky-flag and first-hit witness latches for oracle handlers

Library infrastructure (no cited theorem): wraps stateful and stateless oracle handlers with
write-only, monotone observers using only `Functor.map`. Because the underlying handler never
receives the latched state and the observer cannot alter replies, base-state transitions, or outer
oracle queries, ghost-blindness (forgetting the latch recovers the original execution) and
monotonicity hold by construction.

This complements the existing flagging and logging primitives in
`CslibFrontier.Languages.Probabilistic`:

* `Cslib.OracleComp.withBadFlag` is `noncomputable`, targets `PMF` only, and takes a fused kernel
  `(q : ι) → σ → PMF (spec q × (σ × Bool))` (needed when the bad bit depends on hidden internal
  coins). `Cslib.OracleComp.withLatch` keeps the same `σ × Bool` layout and
  `Cslib.OracleComp.FlagBad` predicate, works over any `Functor`, and separates an existing base
  handler from a pure transition predicate `bad : σ → (q : Query) → spec q → σ → Bool`, avoiding
  per-caller kernel duplication and marginalization proofs.
* `Cslib.StateLens.latch` latches a Boolean field inside a flat record state via a fused `PMF`
  step; `withLatch` attaches a Boolean flag on `σ × Bool` without building a lens, and
  `Cslib.OracleComp.latchHandler` drops the dummy `Unit` component for memoryless handlers.
* `Cslib.OracleComp.withTrace` and `Cslib.OracleComp.withTranscript` retain an unbounded
  newest-first event list; `withLatch` and `latchHandler` compress a disjunctive hit condition
  into a single sticky `Bool`, and `Cslib.ProbOracleComp.runWith_withTranscript_map_withLatch` and
  `Cslib.ProbOracleComp.runWith_latchHandler_eq_eval_runLog` prove zero drift against
  `withTranscript` and `ProbOracleComp.runLog`.
* `Cslib.OracleComp.firstHitHandler` records the first `some w` witness returned by `hit q r` in
  `Option W` via `Option.or`, projecting onto `latchHandler` along `Option.isSome`.

## Main definitions

* `Cslib.OracleComp.withLatch`: wrap a stateful handler `StateT σ m` into `StateT (σ × Bool) m`,
  latching `bad s q r s'` via `||`.
* `Cslib.OracleComp.latchHandler`: wrap a stateless handler in `m` into `StateT Bool m`, latching
  `bad q r` via `||`.
* `Cslib.OracleComp.firstHitHandler`: wrap a stateless handler in `m` into `StateT (Option W) m`,
  retaining the first `some w` produced by `hit q r` via `Option.or`.

## Main results

* `Cslib.OracleComp.isFlagMonotone_withLatch`: `withLatch` always has a monotone Boolean flag.
* `Cslib.OracleComp.mem_support_withLatch_iff`: single-step support characterization of
  `withLatch`.
* `Cslib.OracleComp.run_interpret_withLatch_map_fst`: forgetting the flag of `withLatch` under
  `OracleComp.interpret` recovers the base execution and final state.
* `Cslib.OracleComp.flag_eq_false_of_mem_support_run_interpret_withLatch`: an `interpret` run of
  `withLatch` ending at `false` started at `false`.
* `Cslib.OracleComp.run_interpret_withLatch_invariant_of_false`: base-state invariant induction
  along unflagged `OracleComp.interpret` runs of `withLatch`.
* `Cslib.ProbOracleComp.runWith_withLatch_map_fst`: forgetting the flag of `withLatch` under
  `ProbOracleComp.runWith` recovers the base execution and final state.
* `Cslib.ProbOracleComp.runWith_withLatch_invariant`: joint base-state and flag invariant induction
  for `runWith (withLatch ...)`.
* `Cslib.ProbOracleComp.identicalUntilBad_withLatch`: two `withLatch` handlers sharing `bad` are
  `IdenticalUntilBad` for `FlagBad` when their base kernels agree on every unflagged transition.
* `Cslib.ProbOracleComp.runWith_withTranscript_map_withLatch`: projecting `withTranscript` by
  `List.any` equals `withLatch` for any query-reply predicate.
* `Cslib.ProbOracleComp.runWith_latchHandler_map_fst`: forgetting the flag of `latchHandler`
  recovers memoryless `OracleComp.interpret`.
* `Cslib.ProbOracleComp.identicalUntilBad_latchHandler`: two `latchHandler` handlers sharing `bad`
  are `IdenticalUntilBad` for `(· = true)` when they agree on every unflagged reply.
* `Cslib.ProbOracleComp.runWith_latchHandler_eq_eval_runLog`: bridge from `latchHandler` to
  `ProbOracleComp.runLog` via `List.any`.
* `Cslib.ProbOracleComp.runWith_firstHitHandler_map_isSome`: projecting `firstHitHandler` along
  `Option.isSome` yields `latchHandler`.
* `Cslib.ProbOracleComp.exists_of_mem_support_runWith_firstHitHandler`: any witness recorded by
  `firstHitHandler` starting from `none` comes from a supported oracle reply.
-/

public section

namespace Cslib

namespace OracleComp

section Definitions

universe u v w

/-- Wrap a stateful oracle handler to latch a sticky Boolean flag whenever `bad s q r s'` returns
`true`, without changing replies, base-state transitions, or outer oracle calls. -/
@[expose] def withLatch {Query : Type u} {spec : Query → Type v} {σ : Type v}
    {m : Type v → Type w} [Functor m]
    (handler : (q : Query) → StateT σ m (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool) :
    (q : Query) → StateT (σ × Bool) m (spec q) :=
  fun q (s, b) => (fun (r, s') => (r, (s', b || bad s q r s'))) <$> handler q s

/-- Wrap a stateless oracle handler to latch a sticky Boolean flag whenever `bad q r` returns
`true`, without changing replies or outer oracle calls. -/
@[expose] def latchHandler {Query : Type u} {spec : Query → Type}
    {m : Type → Type w} [Functor m]
    (handler : (q : Query) → m (spec q))
    (bad : (q : Query) → spec q → Bool) :
    (q : Query) → StateT Bool m (spec q) :=
  fun q b => (fun r => (r, b || bad q r)) <$> handler q

/-- Wrap a stateless oracle handler to keep the first `some w` witness produced by `hit q r`,
without changing replies or outer oracle calls. -/
@[expose] def firstHitHandler {Query : Type u} {spec : Query → Type v} {W : Type v}
    {m : Type v → Type w} [Functor m]
    (handler : (q : Query) → m (spec q))
    (hit : (q : Query) → spec q → Option W) :
    (q : Query) → StateT (Option W) m (spec q) :=
  fun q found => (fun r => (r, found.or (hit q r))) <$> handler q

/-- Evaluating one `withLatch` step maps the underlying step and updates the flag with `||`. -/
@[simp, scoped grind =] theorem withLatch_apply {Query : Type u} {spec : Query → Type v}
    {σ : Type v} {m : Type v → Type w} [Functor m]
    (handler : (q : Query) → StateT σ m (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool)
    (q : Query) (s : σ) (b : Bool) :
    withLatch handler bad q (s, b) =
      (fun (r, s') => (r, (s', b || bad s q r s'))) <$> handler q s :=
  rfl

/-- Evaluating one `latchHandler` step maps the underlying call and updates the flag with `||`. -/
@[simp, scoped grind =] theorem latchHandler_apply {Query : Type u} {spec : Query → Type}
    {m : Type → Type w} [Functor m]
    (handler : (q : Query) → m (spec q))
    (bad : (q : Query) → spec q → Bool)
    (q : Query) (b : Bool) :
    latchHandler handler bad q b = (fun r => (r, b || bad q r)) <$> handler q :=
  rfl

/-- Evaluating one `firstHitHandler` step maps the underlying call and keeps the earlier witness via
`Option.or`. -/
@[simp, scoped grind =] theorem firstHitHandler_apply {Query : Type u} {spec : Query → Type v}
    {W : Type v} {m : Type v → Type w} [Functor m]
    (handler : (q : Query) → m (spec q))
    (hit : (q : Query) → spec q → Option W)
    (q : Query) (found : Option W) :
    firstHitHandler handler hit q found = (fun r => (r, found.or (hit q r))) <$> handler q :=
  rfl

end Definitions

section PMF

variable {Query σ α : Type} {spec : Query → Type}

private lemma withLatch_eq_withBadFlag
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool) :
    withLatch oracle bad =
      withBadFlag fun q s => (oracle q s).map fun (r, s') => (r, (s', bad s q r s')) := by
  funext q ⟨s, b⟩
  simp only [withLatch_apply, withBadFlag, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def,
    Prod.map, id_eq]

/-- Every handler wrapped with `withLatch` has a monotone Boolean bad flag. -/
theorem isFlagMonotone_withLatch
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool) :
    IsFlagMonotone (withLatch oracle bad) := by
  rw [withLatch_eq_withBadFlag]
  exact isFlagMonotone_withBadFlag _

/-- An outcome `(r, (s', b'))` lies in the support of one `withLatch` step from `(s, b)` iff
`(r, s')` is supported by the base oracle and `b' = (b || bad s q r s')`. -/
theorem mem_support_withLatch_iff
    {oracle : (q : Query) → StateT σ PMF (spec q)}
    {bad : σ → (q : Query) → spec q → σ → Bool}
    {q : Query} {s s' : σ} {b b' : Bool} {r : spec q} :
    (r, (s', b')) ∈ (withLatch oracle bad q (s, b)).support ↔
      (r, s') ∈ (oracle q s).support ∧ b' = (b || bad s q r s') := by
  simp only [withLatch_apply, PMF.monad_map_eq_map, PMF.mem_support_map_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, _⟩, hm, rfl, rfl, rfl⟩
    exact ⟨hm, rfl⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨(r, s'), hm, rfl, rfl, rfl⟩

/-- Dropping the Boolean flag of `withLatch` under `OracleComp.interpret` recovers the unflagged
execution, preserving both the output and the final base state. -/
theorem run_interpret_withLatch_map_fst
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool)
    (program : OracleComp spec α) (s : σ) (b : Bool) :
    ((interpret (withLatch oracle bad) program).run (s, b)).map (Prod.map id Prod.fst) =
      (interpret oracle program).run s := by
  rw [withLatch_eq_withBadFlag]
  refine run_interpret_withBadFlag_map_fst _ oracle (fun _ _ => ?_) program s b
  exact (PMF.map_comp _ _ _).trans (PMF.map_id _)

/-- If an `OracleComp.interpret` run of `withLatch` ends with the flag still `false`, then the
initial flag was `false`. -/
theorem flag_eq_false_of_mem_support_run_interpret_withLatch
    {oracle : (q : Query) → StateT σ PMF (spec q)}
    {bad : σ → (q : Query) → spec q → σ → Bool}
    {program : OracleComp spec α} {s s' : σ} {b b' : Bool} {a : α}
    (hmem : (a, (s', b')) ∈ ((interpret (withLatch oracle bad) program).run (s, b)).support)
    (hb' : b' = false) :
    b = false :=
  Bool.eq_false_iff.mpr fun hb =>
    Bool.false_ne_true (hb' ▸ bad_of_mem_support_run
      (isFlagMonotone_withLatch oracle bad).absorb program hb (a, (s', b')) hmem)

/-- Base-state invariant induction along `OracleComp.interpret` runs of `withLatch` whose final
flag remains `false`: it suffices to check supported base-oracle transitions with
`bad s q r s' = false`. -/
theorem run_interpret_withLatch_invariant_of_false
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool)
    (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ r s', (r, s') ∈ (oracle q s).support →
      bad s q r s' = false → inv s')
    (program : OracleComp spec α) {s₀ s : σ} {b₀ b : Bool} {a : α}
    (h₀ : b₀ = false → inv s₀)
    (hmem : (a, (s, b)) ∈ ((interpret (withLatch oracle bad) program).run (s₀, b₀)).support)
    (hb : b = false) :
    inv s :=
  run_interpret_invariant (withLatch oracle bad) (fun st => st.2 = false → inv st.1)
    (fun q ⟨t, c⟩ ht r ⟨t', c'⟩ hm hc' => by
      obtain ⟨hr, hflag⟩ := mem_support_withLatch_iff.mp hm
      obtain ⟨hc, hbad⟩ := Bool.or_eq_false_iff.mp (hflag.symm.trans hc')
      exact hstep q t (ht hc) r t' hr hbad)
    program (s₀, b₀) h₀ a (s, b) hmem hb

end PMF

end OracleComp

namespace ProbOracleComp

open OracleComp (FlagBad firstHitHandler latchHandler sumHandler withLatch)

variable {Query σ W α : Type} {spec : Query → Type}

/-- Dropping the Boolean flag of `OracleComp.withLatch` under `ProbOracleComp.runWith` recovers the
unflagged execution, preserving both the output and the final base state. -/
theorem runWith_withLatch_map_fst
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool)
    (program : ProbOracleComp spec α) (s : σ) (b : Bool) :
    (runWith (withLatch oracle bad) program (s, b)).map (Prod.map id Prod.fst) =
      runWith oracle program s := by
  rw [OracleComp.withLatch_eq_withBadFlag]
  refine runWith_withBadFlag_map_fst _ oracle (fun _ _ => ?_) program s b
  exact (PMF.map_comp _ _ _).trans (PMF.map_id _)

/-- Joint base-state and flag invariant induction for `runWith` under `OracleComp.withLatch`. -/
theorem runWith_withLatch_invariant
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool)
    (inv : σ → Bool → Prop)
    (hstep : ∀ q s b, inv s b → ∀ r s', (r, s') ∈ (oracle q s).support →
      inv s' (b || bad s q r s'))
    (program : ProbOracleComp spec α) {s₀ s : σ} {b₀ b : Bool} {a : α}
    (h₀ : inv s₀ b₀)
    (hmem : (a, (s, b)) ∈ (runWith (withLatch oracle bad) program (s₀, b₀)).support) :
    inv s b :=
  runWith_invariant (withLatch oracle bad) (fun st => inv st.1 st.2)
    (fun q ⟨t, c⟩ ht r ⟨t', _⟩ hm => by
      obtain ⟨hr, rfl⟩ := OracleComp.mem_support_withLatch_iff.mp hm
      exact hstep q t c ht r t' hr)
    program (s₀, b₀) h₀ a (s, b) hmem

/-- Two stateful `PMF` handlers wrapped with the same `OracleComp.withLatch` predicate are
`IdenticalUntilBad` for `OracleComp.FlagBad` whenever they assign equal probability to every
transition where `bad` returns `false`. -/
theorem identicalUntilBad_withLatch
    (first second : (q : Query) → StateT σ PMF (spec q))
    (bad : σ → (q : Query) → spec q → σ → Bool)
    (hagree : ∀ q s r s', bad s q r s' = false → first q s (r, s') = second q s (r, s')) :
    IdenticalUntilBad (withLatch first bad) (withLatch second bad) FlagBad :=
  IdenticalUntilBad.of_flag
    (OracleComp.isFlagMonotone_withLatch first bad)
    (OracleComp.isFlagMonotone_withLatch second bad)
    fun q s r s' => by
      classical
      simp only [OracleComp.withLatch_apply, PMF.monad_map_eq_map, PMF.map_apply, Bool.false_or]
      refine tsum_congr fun ⟨r₀, s₀⟩ => ?_
      by_cases h : (r, (s', false)) = (r₀, (s₀, bad s q r₀ s₀))
      · rw [ite_eq_left h, ite_eq_left h,
          hagree q s r₀ s₀ (Prod.mk.inj (Prod.mk.inj h).2).2.symm]
      · rw [ite_eq_right h, ite_eq_right h]

/-- Projecting the newest-first transcript of `OracleComp.withTranscript` by `List.any` matches
`OracleComp.withLatch` for any query-reply predicate `bad`. -/
theorem runWith_withTranscript_map_withLatch
    (oracle : (q : Query) → StateT σ PMF (spec q))
    (bad : (q : Query) → spec q → Bool)
    (program : ProbOracleComp spec α) (s : σ) (tr : OracleComp.Transcript spec) :
    (runWith (OracleComp.withTranscript oracle) program (s, tr)).map
        (fun (a, (s', tr')) => (a, (s', tr'.any fun e => bad e.1 e.2))) =
      runWith (withLatch oracle (fun _ q r _ => bad q r)) program
        (s, tr.any fun e => bad e.1 e.2) :=
  runWith_map_state (OracleComp.withTranscript oracle)
    (withLatch oracle (fun _ q r _ => bad q r))
    (fun (t, l) => (t, l.any fun e => bad e.1 e.2))
    (fun q ⟨t, l⟩ => by
      simp only [OracleComp.withTranscript, OracleComp.withLatch_apply, PMF.monad_map_eq_map,
        PMF.map_comp, Function.comp_def, List.any_cons, Bool.or_comm])
    program (s, tr)

/-- Forgetting the Boolean flag of `OracleComp.latchHandler` recovers memoryless interpretation of
`program` against `oracle` with fresh private samples. -/
theorem runWith_latchHandler_map_fst
    (oracle : (q : Query) → PMF (spec q))
    (bad : (q : Query) → spec q → Bool)
    (program : ProbOracleComp spec α) (b : Bool) :
    (runWith (latchHandler oracle bad) program b).map Prod.fst =
      OracleComp.interpret (sumHandler ProbComp.unifOracle oracle) program :=
  (runWith_map_fst_of_reply (latchHandler oracle bad) oracle
    (fun _ _ => (PMF.map_comp _ _ _).trans (PMF.map_id _)) program b).trans
    (OracleComp.evalWith_eq_interpret _ _)

/-- Two memoryless `PMF` handlers wrapped with the same `OracleComp.latchHandler` predicate are
`IdenticalUntilBad` for `(· = true)` whenever they assign equal probability to every reply where
`bad` returns `false`. -/
theorem identicalUntilBad_latchHandler
    (first second : (q : Query) → PMF (spec q))
    (bad : (q : Query) → spec q → Bool)
    (hagree : ∀ q r, bad q r = false → first q r = second q r) :
    IdenticalUntilBad (latchHandler first bad) (latchHandler second bad) (· = true) := by
  have habsorb (o : (q : Query) → PMF (spec q)) (q : Query) (b : Bool) (hb : b = true)
      (x : spec q × Bool) (hx : x ∈ (latchHandler o bad q b).support) : x.2 = true := by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    simp [hb]
  refine identicalUntilBad_iff.mpr ⟨fun q b hb r b' hb' => ?_, habsorb first, habsorb second⟩
  obtain rfl := Bool.eq_false_iff.mpr hb
  obtain rfl := Bool.eq_false_iff.mpr hb'
  classical
  simp only [OracleComp.latchHandler_apply, PMF.monad_map_eq_map, PMF.map_apply, Bool.false_or]
  refine tsum_congr fun r₀ => ?_
  by_cases hr : (r, false) = (r₀, bad q r₀)
  · obtain ⟨rfl, hbf⟩ := Prod.mk.inj hr
    rw [ite_eq_left hr, ite_eq_left hr, hagree q r hbf.symm]
  · rw [ite_eq_right hr, ite_eq_right hr]

/-- Running `OracleComp.latchHandler` against the evaluated replies of a memoryless `ProbComp`
oracle from `false` matches `ProbOracleComp.runLog` with its log collapsed by `List.any`. -/
theorem runWith_latchHandler_eq_eval_runLog {Q R α : Type}
    (oracle : Q → ProbComp R) (bad : Q → R → Bool)
    (program : ProbOracleComp (fun _ : Q => R) α) :
    runWith (latchHandler (fun q => ProbComp.eval (oracle q)) bad) program false =
      (ProbComp.eval (program.runLog oracle)).map
        (fun (a, log) => (a, log.any fun p => bad p.1 p.2)) := by
  rw [runLog, eval_runState]
  symm
  refine runWith_map_state _ _ (fun log : List (Q × R) => log.any fun p => bad p.1 p.2)
    (fun q log => ?_) program []
  simp only [OracleComp.latchHandler_apply, ProbComp.eval_map, PMF.monad_map_eq_map, PMF.map_comp,
    Function.comp_def, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

/-- Projecting the `Option W` state of `OracleComp.firstHitHandler` along `Option.isSome` yields
`OracleComp.latchHandler` with predicate `fun q r => (hit q r).isSome`. -/
theorem runWith_firstHitHandler_map_isSome
    (oracle : (q : Query) → PMF (spec q))
    (hit : (q : Query) → spec q → Option W)
    (program : ProbOracleComp spec α) (found : Option W) :
    (runWith (firstHitHandler oracle hit) program found).map (Prod.map id Option.isSome) =
      runWith (latchHandler oracle (fun q r => (hit q r).isSome)) program found.isSome :=
  runWith_map_state (firstHitHandler oracle hit)
    (latchHandler oracle (fun q r => (hit q r).isSome)) Option.isSome
    (fun q opt => by
      simp only [OracleComp.firstHitHandler_apply, OracleComp.latchHandler_apply,
        PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
      cases opt <;> simp)
    program found

/-- Any witness `some w` recorded by `OracleComp.firstHitHandler` starting from `none` is produced
by `hit q r` on some query `q` and supported reply `r ∈ (oracle q).support`. -/
theorem exists_of_mem_support_runWith_firstHitHandler
    {oracle : (q : Query) → PMF (spec q)}
    {hit : (q : Query) → spec q → Option W}
    {program : ProbOracleComp spec α} {a : α} {w : W}
    (hmem : (a, some w) ∈ (runWith (firstHitHandler oracle hit) program none).support) :
    ∃ (q : Query) (r : spec q), r ∈ (oracle q).support ∧ hit q r = some w :=
  runWith_invariant (firstHitHandler oracle hit)
    (fun opt => ∀ v, opt = some v → ∃ q r, r ∈ (oracle q).support ∧ hit q r = some v)
    (fun q opt hopt _ opt' hm v hv => by
      obtain ⟨r, hr, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      cases opt with
      | some _ => exact hopt v hv
      | none => exact ⟨q, r, hr, hv⟩)
    program none (fun _ h => nomatch h) a (some w) hmem w rfl

-- Boundary witness: computable `Id` evaluation of `withLatch` (pre/post-state observation and
-- sticky retention after latching) and `firstHitHandler` (first-hit retention over a later hit).
private example :
    let step : ℕ → StateT ℕ Id ℕ := fun q s => (q + s, s + 1)
    let bad : ℕ → ℕ → ℕ → ℕ → Bool := fun s _ r s' => decide (s = 1 ∧ r = 6 ∧ s' = 2)
    let r₁ := Id.run ((withLatch step bad 0).run (0, false))
    let r₂ := Id.run ((withLatch step bad 5).run r₁.2)
    let r₃ := Id.run ((withLatch step bad 0).run r₂.2)
    let hit : ℕ → ℕ → Option ℕ := fun q r => if q > 0 then some r else none
    let w₁ := Id.run ((firstHitHandler (m := Id) (· + 10) hit 0).run none)
    let w₂ := Id.run ((firstHitHandler (m := Id) (· + 10) hit 2).run w₁.2)
    let w₃ := Id.run ((firstHitHandler (m := Id) (· + 10) hit 9).run w₂.2)
    r₁ = (0, (1, false)) ∧ r₂ = (6, (2, true)) ∧ r₃ = (2, (3, true)) ∧
      w₁ = (10, none) ∧ w₂ = (12, some 12) ∧ w₃ = (19, some 12) := by
  dsimp only
  decide +kernel

-- Smoke check: the three `scoped grind =` evaluation equations fire under `open scoped`.
open scoped Cslib.OracleComp in
private example (h₁ : ℕ → StateT ℕ Option ℕ) (h₂ : ℕ → Option ℕ)
    (bad₁ : ℕ → ℕ → ℕ → ℕ → Bool) (bad₂ : ℕ → ℕ → Bool) (hit : ℕ → ℕ → Option ℕ)
    (q s : ℕ) (b : Bool) (o : Option ℕ) (x : Option (ℕ × ℕ)) (y : Option ℕ)
    (hx : h₁ q s = x) (hy : h₂ q = y) :
    withLatch h₁ bad₁ q (s, b) =
        (fun (r, s') => (r, (s', b || bad₁ s q r s'))) <$> x ∧
      latchHandler h₂ bad₂ q b = (fun r => (r, b || bad₂ q r)) <$> y ∧
      firstHitHandler h₂ hit q o = (fun r => (r, o.or (hit q r))) <$> y := by
  grind

-- Negative witnesses: `identicalUntilBad_latchHandler` fails when handlers differ on an unflagged
-- reply, and `exists_of_mem_support_runWith_firstHitHandler` requires starting from `none`.
private example :
    ¬ IdenticalUntilBad
        (latchHandler (fun _ : Unit => PMF.pure false) (fun _ _ => false))
        (latchHandler (fun _ : Unit => PMF.pure true) (fun _ _ => false))
        (· = true) ∧
      ((), some 7) ∈ (runWith
        (firstHitHandler (fun _ : Unit => PMF.pure ()) (fun _ _ => (none : Option ℕ)))
        (pure ()) (some 7)).support := by
  refine ⟨fun h => ?_, by simp [runWith_pure]⟩
  have hag := h.toOracleComp.agree () false Bool.false_ne_true false false Bool.false_ne_true
  simp [PMF.pure_apply] at hag

end ProbOracleComp

end Cslib
