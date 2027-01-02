/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.TypedPush.PartyOnly
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Typed-Push (`UC.TypedPush`) Lift of VOLE-ACT Anonymous Credit Tokens

This module lifts the concrete and execution-capped results on the `(n + 1)`-party VOLE-ACT protocol
`voleACTProtocol` and the ideal anonymous credit token functionality `fact` from pull execution
(`UC.exec`) to the statically typed three-role push runtime `UC.TypedPush`. All statements are
original library infrastructure: no cited theorem and no hardness assumption is involved.

Two groups of results are stated against *native* push components, which is stronger than
transporting the pull statements along `ucTypedPushSystem`:

* **Spend authorization.** The state invariant `VOLEACTFullInv` holds at every state reachable in a
  push run, for every native adversary component, every native environment component, and every step
  budget. Issuer polls are therefore answered only with `(V4)`-authorized spends, with error `0` and
  without any query bound or fuel hypothesis.
* **Separation from `fact`.** The two distinguishing environments of `Concrete.lean` query only the
  party port, so they never activate the simulator. They separate `voleACTProtocol` from `fact` with
  advantage `1` against every native push simulator, and the ideal step budget at which this happens
  is determined exactly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.VOLEACTPushAdversary`,
  `Cslib.Crypto.Protocols.UC.TypedPush.FactPushSimulator`,
  `Cslib.Crypto.Protocols.UC.TypedPush.ACTPushEnvironment`: native push participants.
* `Cslib.Crypto.Protocols.UC.TypedPush.voleACTPushSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.factPushSystem`: three-role push systems running
  `voleACTProtocol` and `fact`.
* `Cslib.Crypto.Protocols.UC.TypedPush.voleACTPushSpendAuthGame`: push-native spend-authorization
  experiment.
* `Cslib.Crypto.Protocols.UC.TypedPush.factFrom`,
  `Cslib.Crypto.Protocols.UC.TypedPush.factSpendOrderEnv`: `fact` started from a given state, and
  the environment of the spend-order experiment.
* `Cslib.Crypto.Protocols.UC.TypedPush.VOLEACTPushEmulatesFactOn`: emulation of `fact` by
  `voleACTProtocol` in push execution, with native simulators.

## Main results

* `mem_support_runFull_voleACTPushSystem_inv`, `voleACTPushSystem_pollPendingSpend_authorized`,
  `voleACT_typedPush_spendAuthSoundness_succWithin`: push-native invariant, authorized issuer polls,
  and `0`-error soundness.
* `voleACT_typedPush_spendAuthSoundness_execCut`: the `Profile.execCut` form, with zero timeout and
  a closed strict-PPT output law.
* `isQueryBounded_run_voleACT_typedPush`, `isQueryBounded_run_fact_typedPush`: sampling budgets.
* `isPPT_real_exec_voleACT_typedPush_execCut`, `isPPT_ideal_exec_fact_typedPush_of_cost`,
  `isPPT_ideal_exec_fact_typedPush_execCut`: closed strict-PPT output laws of fueled push runs.
* `ucTypedPushGame_factSpendOrderEnv`, `fact_typedPush_spendOrderSwap_indistinguishableWithin`:
  `0`-error immediate spend-view anonymity of `fact` in push execution.
* `advantage_voleACT_fact_typedPush_immediateIssue`, `advantage_voleACT_fact_typedPush_stmtBound`:
  exact advantage (`1` from ideal fuel `5`, respectively `3`, on, and `0` below) against every
  native simulator.
* `not_voleACT_fact_typedPush_immediateIssue_indistinguishableWithin_lt`,
  `not_voleACT_fact_typedPush_stmtBound_indistinguishableWithin_lt`: concrete
  `¬ Game.IndistinguishableWithin` forms.
* `not_voleACTPushEmulatesFactOn_mono`: covariant monotonicity of non-emulation in the
  source profile.
* `not_voleACTPushEmulatesFactOn_execCut_immediateIssue`,
  `not_voleACTPushEmulatesFactOn_execCut_stmtBound`: unconditional asymptotic non-emulation on the
  `ExecCap`-restricted source profile `(voleACTExecCutSource n control).andTester (ExecCap ...)`,
  with no computability or PPT hypothesis on `cfg`.

## Scope and model boundary

Fixed `n + 1` parties, static corruption `C : Finset (Fin (n + 1))`, single session. The protocol
and functionality are always the embedded components `ucProtoComp`. Environments are native only in
the spend-authorization results; the separations exhibit embedded environments, and the strict-PPT
and spend-order results use embedded participants throughout, with explicit external-query bounds
and `ucPullBridgeFuel` step budgets. As in the pull model, no simulator for `voleACTProtocol` and no
UC realization of `fact` is claimed, and no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework context.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token protocol and `(V4)` range-bound context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC.VOLEACT Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Native three-role system for `voleACTProtocol` -/

section Systems

variable {n : ℕ} {Q R : Type}

/-- Native push adversary against `voleACTProtocol cfg n` with control port `(Q, R)`: any component
over the adversary port signature, not only an embedded pull adversary `ucAdvComp A κ C`. -/
abbrev VOLEACTPushAdversary (n : ℕ) (Q R : Type) : Type 1 :=
  PushComponent (ucAdvSig (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R)

/-- Native push environment for the `(n + 1)`-party credit-token interface with control port
`(Q, R)`. -/
abbrev ACTPushEnvironment (n : ℕ) (Q R : Type) : Type 1 :=
  EnvComponent (ucEnvSig (n + 1) ACTInput (ACTOutput n) Q R)

/-- Three-role push system running `voleACTProtocol cfg n κ C` against a native adversary `A` and a
native environment `Z`. At `A = ucAdvComp A' κ C` and `Z = ucEnvComp Z' κ` it is
`ucTypedPushSystem (voleACTProtocol cfg n) A' C Z' κ` by `rfl`. -/
abbrev voleACTPushSystem (cfg : VOLEACTConfig) (κ : ℕ) (C : Finset (Fin (n + 1)))
    (A : VOLEACTPushAdversary n Q R) (Z : ACTPushEnvironment n Q R) :=
  execSystem (ucProtoComp (voleACTProtocol cfg n) κ C) A Z

end Systems

/-! ### Push-native state invariant and `(V4)` spend-authorization soundness -/

section Soundness

variable {cfg : VOLEACTConfig} {n κ : ℕ} {Q R : Type} {C : Finset (Fin (n + 1))}

private theorem voleACT_init_fullInv {sP : VOLEACTState n} {sN : NIZKState n}
    (h : (sP, sN) ∈ (voleACTProtocol cfg n κ C).init.eval.support) :
    VOLEACTFullInv cfg κ C sP sN := by
  let A := dummyAdversary (n + 1) (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
    (RoutedNetR (ACTOutput n) (ACTFullNetR n))
  let st₀ : (execMachine (voleACTProtocol cfg n) A κ C).State := (PUnit.unit, (sP, sN))
  have h₀ : st₀ ∈ (execMachine (voleACTProtocol cfg n) A κ C).init.eval.support := by
    change st₀ ∈ (ProbComp.eval ((voleACTProtocol cfg n κ C).init >>= fun s =>
      (pure PUnit.unit : ProbComp PUnit) >>= fun a => pure (a, s))).support
    rw [ProbComp.eval_bind]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨(sP, sN), h, ?_⟩
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  refine mem_support_execMachine_voleACTProtocol_inv cfg A C (pure ()) h₀ (a := ()) (st₁ := st₀) ?_
  rw [Machine.runFrom_pure, Machine.closeEval_pure]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

private theorem ucProtoComp_voleACT_fullInv
    {inp : PortInput (ucProtoSig (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n))}
    {sP sP' : VOLEACTState n} {sN sN' : NIZKState n}
    {out : PushOutcome
      (ucProtoSig (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n))}
    (hs : VOLEACTFullInv cfg κ C sP sN)
    (h : (out, (sP', sN')) ∈
      ((ucProtoComp (voleACTProtocol cfg n) κ C).handle inp (sP, sN)).eval.support) :
    VOLEACTFullInv cfg κ C sP' sN' := by
  have hstep : ∀ q out sP' sN', (out, (sP', sN')) ∈
      (Machine.closeEval (((corruptRouter C (voleACTProtocol cfg n κ C)).handle
        q).run (sP, sN))).support → VOLEACTFullInv cfg κ C sP' sN' := fun q out sP' sN' hy =>
    corruptRouter_invariant_of_mem_support_runFrom C (voleACTProtocol cfg n κ C)
      (fun s₁ s₂ => VOLEACTFullInv cfg κ C s₁.1 s₁.2 → VOLEACTFullInv cfg κ C s₂.1 s₂.2)
      (fun _ h => h) (fun h1 h2 h => h2 (h1 h))
      (fun q₀ ⟨sP, sN⟩ ⟨out, sP', sN'⟩ hr hs =>
        voleACTProtocol_step_preserves_fullInv C q₀ sP sN hs out sP' sN' hr)
      (ProbOracleComp.query q) (sP, sN) (x := (out, (sP', sN')))
      ((congrArg (fun p => (out, (sP', sN')) ∈ (Machine.closeEval p).support)
        (Machine.runFrom_query (corruptRouter C (voleACTProtocol cfg n κ C)) q (sP, sN))).mpr hy) hs
  rcases inp with ⟨_ | _, q⟩
  · supp_cases h [ucProtoComp] with ⟨⟨_, _, _⟩, hy, _, rfl, rfl⟩
    exact hstep (.inl q) _ _ _ hy
  · supp_cases h [ucProtoComp] with ⟨⟨_, _, _⟩, hy, _, rfl, rfl⟩
    exact hstep (.inr q) _ _ _ hy

/-- **Push-native full-execution invariant:** every state reachable by `voleACTProtocol cfg n` in a
`fuel`-step push run satisfies `VOLEACTFullInv cfg κ C`, for every native adversary component,
native environment component, corruption set, and step budget. -/
theorem mem_support_runFull_voleACTPushSystem_inv (A : VOLEACTPushAdversary n Q R)
    (Z : ACTPushEnvironment n Q R) (aux : List Bool) (fuel : ℕ) {ts}
    {st : SystemState (voleACTPushSystem cfg κ C A Z)}
    (h : (ts, st) ∈ (runFull (voleACTPushSystem cfg κ C A Z) aux fuel).eval.support) :
    let (sP, sN) := st.node .proto
    VOLEACTFullInv cfg κ C sP sN := by
  let S := voleACTPushSystem cfg κ C A Z
  let Inv (s : SystemState S) : Prop :=
    VOLEACTFullInv cfg κ C (Prod.fst (s.node .proto)) (Prod.snd (s.node .proto))
  supp_cases h [runFull] with ⟨st₀, h₀, hrun⟩
  have hInv₀ : Inv st₀ := by
    rw [eval_initSystem_execSystem] at h₀
    supp_cases h₀ with ⟨_, _, _, _, ⟨sP, sN⟩, hP, rfl⟩
    exact voleACT_init_fullInv hP
  refine ProbComp.iterate_invariant fuel (fun x => step S x.1 x.2) (SchedulerState.initial aux, st₀)
    (fun _ x => Inv x.2) hInv₀ (fun _ _ ⟨ts₁, st₁⟩ hI ⟨ts₂, st₂⟩ hst => ?_) (ts, st) hrun
  unfold step at hst
  cases ho : ts₁.output with
  | some _ =>
    supp_cases hst [ho] with ⟨_, rfl⟩
    exact hI
  | none =>
    rcases ht : ts₁.token with d | ⟨i, inp⟩
    · supp_cases hst [ho, ht] with ⟨_, _, _, rfl⟩
      exact hI
    · by_cases hh : i ∈ ts₁.halted
      · supp_cases hst [ho, ht, hh] with ⟨_, rfl⟩
        exact hI
      · supp_cases hst [ho, ht, hh] with ⟨⟨out, s'⟩, hsup, _, rfl⟩
        cases i with
        | adv => exact hI
        | proto => exact ucProtoComp_voleACT_fullInv hI hsup

private theorem ucProtoComp_voleACT_pollPendingSpend (h0 : (0 : Fin (n + 1)) ∉ C)
    (sP : VOLEACTState n) (sN : NIZKState n) (hsec : sP.secParam = κ) :
    (ucProtoComp (voleACTProtocol cfg n) κ C).handle ⟨.partyQuery, (0, .pollPendingSpend)⟩
      (sP, sN) = pure (.emit .partyReply sP.nextPendingSpend, (sP, sN)) := by
  let P := corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
    cfg.witBound cfg.proofBound).toProtocol κ C)
  have hstep : ((corruptRouter C (voleACTProtocol cfg n κ C)).handle
      (.inl (0, .pollPendingSpend))).run (sP, sN) = pure (sP.nextPendingSpend, (sP, sN)) := by
    simp only [corruptRouter, h0, ↓reduceIte]
    change ((fun ⟨⟨out, sP'⟩, sN'⟩ => (out, (sP', sN'))) :
        (Option (ACTOutput n) × VOLEACTState n) × P.State → _)
      <$> P.runFrom (liftParty (if sP.secParam = κ then pure (sP.nextPendingSpend, sP)
        else pure (none, sP))) sN = _
    rw [hsec]
    simp only [↓reduceIte]
    rfl
  exact congrArg (fun p => Machine.closeProgram p >>= fun y =>
    (pure (.emit .partyReply y.1, y.2) : ProbComp (PushOutcome (ucProtoSig (n + 1) ACTInput
      (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n)) × VOLEACTState n × NIZKState n))) hstep

/-- **Push-native spend authorization:** at every state reachable by `voleACTProtocol cfg n` in a
push run, against any native adversary and environment, activating the protocol component on issuer
`0`'s `.pollPendingSpend` leaves the state unchanged and emits a `VOLEACTSpendAuthorized` answer on
the party port. -/
theorem voleACTPushSystem_pollPendingSpend_authorized (A : VOLEACTPushAdversary n Q R)
    (Z : ACTPushEnvironment n Q R) (aux : List Bool) (fuel : ℕ) {ts}
    {st : SystemState (voleACTPushSystem cfg κ C A Z)}
    (h : (ts, st) ∈ (runFull (voleACTPushSystem cfg κ C A Z) aux fuel).eval.support) :
    ∃ out : Option (ACTOutput n), VOLEACTSpendAuthorized cfg κ (Prod.fst (st.node .proto)) out ∧
      (ucProtoComp (voleACTProtocol cfg n) κ C).handle ⟨.partyQuery, (0, .pollPendingSpend)⟩
        (st.node .proto) = pure (.emit .partyReply out, st.node .proto) := by
  have hI := mem_support_runFull_voleACTPushSystem_inv A Z aux fuel h
  by_cases h0 : (0 : Fin (n + 1)) ∈ C
  · refine ⟨none, trivial, ?_⟩
    simp only [ucProtoComp, corruptRouter_handle_inl_of_mem C _ h0]
    rfl
  · exact ⟨_, hI.nextPendingSpend_authorized h0,
      ucProtoComp_voleACT_pollPendingSpend h0 _ _ hI.secParam⟩

/-- Concrete push-native `(V4)` spend-authorization experiment for `voleACTProtocol cfg n`: run the
native adversary `A κ` and native environment `Z κ` for `fuel κ` scheduler steps, then activate the
protocol component on issuer `0`'s `.pollPendingSpend`. The experiment succeeds (`true`) iff the
protocol does not answer on its party port, or answers with an output that is not
`VOLEACTSpendAuthorized` in the resulting protocol state. The push analogue of
`voleACTSpendAuthGame`. -/
@[expose] noncomputable def voleACTPushSpendAuthGame (cfg : VOLEACTConfig) (n : ℕ) {Q R : Type}
    (A : ℕ → VOLEACTPushAdversary n Q R) (C : Finset (Fin (n + 1))) (z : List Bool)
    (fuel : ℕ → ℕ) (Z : ℕ → ACTPushEnvironment n Q R) (κ : ℕ) : Game :=
  let P := ucProtoComp (voleACTProtocol cfg n) κ C
  ((runFull (voleACTPushSystem cfg κ C (A κ) (Z κ)) z (fuel κ)).eval.bind fun x =>
    (P.handle ⟨.partyQuery, (0, .pollPendingSpend)⟩ (x.2.node .proto)).eval).map fun
      | (o, sP, _) =>
        letI := Classical.propDecidable
        decide (¬ ∃ out, o = .emit .partyReply out ∧ VOLEACTSpendAuthorized cfg κ sP out)

/-- **Unconditional `0`-error push-native `(V4)` spend-authorization soundness:** the experiment
`voleACTPushSpendAuthGame` succeeds with probability `0` for every native push adversary, native
push environment, corruption set, step budget, and resource predicate `Within`. No query bound,
fuel lower bound, or strict-PPT hypothesis is needed. -/
theorem voleACT_typedPush_spendAuthSoundness_succWithin (cfg : VOLEACTConfig) (n : ℕ)
    {Q R : Type} {Resource : Type*} (A : ℕ → VOLEACTPushAdversary n Q R)
    (C : Finset (Fin (n + 1))) (z : List Bool) (fuel : ℕ → ℕ)
    (Within : ℕ → Resource → (ℕ → ACTPushEnvironment n Q R) → Prop) :
    Game.SuccWithin (voleACTPushSpendAuthGame cfg n A C z fuel) Within (fun _ _ => 0) := by
  intro κ _ Z _
  have h0 : ∀ b ∈ (voleACTPushSpendAuthGame cfg n A C z fuel Z κ).support, b = false := by
    intro b hb
    supp_cases hb [voleACTPushSpendAuthGame] with ⟨y, ⟨⟨ts, st⟩, hrun, hy⟩, rfl⟩
    obtain ⟨out, hauth, hpoll⟩ :=
      voleACTPushSystem_pollPendingSpend_authorized (A κ) (Z κ) z (fuel κ) hrun
    dsimp only at hy
    rw [hpoll] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact @decide_eq_false _ (Classical.propDecidable _) (not_not_intro ⟨out, rfl, hauth⟩)
  exact (Game.succProbability_eq_zero_of_support h0).le

end Soundness

/-! ### Reachable-run sampling budgets -/

section Budgets

variable {n κ tA tZ : ℕ} {Q R : Type} {C : Finset (Fin (n + 1))}
  {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R} {z : List Bool}

/-- Sampling-call budget for a `fuel`-step typed-push run of `voleACTProtocol cfg n`, from the
pointwise call budget `voleACTProtocol_isBounded_at`. -/
theorem isQueryBounded_run_voleACT_typedPush (cfg : VOLEACTConfig)
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    {tCk tKg tOpen tSign tNf : ℕ} (hck : (cfg.com.keyGen κ).IsQueryBounded tCk)
    (hkg : (cfg.sig.keyGen κ).IsQueryBounded tKg)
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let tP := max (tCk + tKg) (tNf + tOpen + tSign + 1) + 1
    (run (ucTypedPushSystem (voleACTProtocol cfg n) A C Z κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max tZ (max tA tP)) :=
  isQueryBounded_run_ucTypedPushSystem
    (voleACTProtocol_isBounded_at cfg n κ tCk tKg tOpen tSign tNf C hck hkg hopen hsign hnull)
    hA hZ fuel

/-- Sampling-call budget for a `fuel`-step typed-push run of `fact`, which draws no coins itself. -/
theorem isQueryBounded_run_fact_typedPush (maxCredit ctxBound : ℕ → ℕ)
    {S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R}
    (hS : (S κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (fact n maxCredit ctxBound).toProtocol S C Z κ) z fuel).IsQueryBounded
      (tA + fuel * max tZ tA) := by
  simpa only [Polynomial.eval_zero, Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_ucTypedPushSystem (fact_polyBounded n maxCredit ctxBound κ C) hS hZ fuel

end Budgets

/-! ### Closed strict-PPT output laws and `execCut` soundness -/

section OutputPPT

variable {n : ℕ} {Q R : Type} {control : WordPort Q R} {C : Finset (Fin (n + 1))}
  {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R} {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}

section Real

variable {cfg : VOLEACTConfig}
  {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
  (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
  (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
  (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
  (hstmt : ComputableInPolyTime cfg.stmtBound encUnary encUnary)
  (hwit : ComputableInPolyTime cfg.witBound encUnary encUnary)
  (hproof : ComputableInPolyTime cfg.proofBound encUnary encUnary)
  (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encNat)
  (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encNat)
  (hA : (voleACTExecCutSource n control).Eligible control A)
  (hZ : (voleACTExecCutSource n control).Tests (actPartyPort n) control A C Z)
  (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
include hnull hmax hctx hstmt hwit hproof hreq hrep hA hZ hZb hAb

/-- Closed strict-PPT output law for the fueled push run of `voleACTProtocol cfg n` under
`voleACTExecCutSource`, lifting `isPPT_real_exec_voleACT_execCut`. -/
theorem isPPT_real_exec_voleACT_typedPush_execCut
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (voleACTProtocol cfg n) A C Z κ) z (fuel κ z) :=
  (isPPT_real_exec_voleACT_execCut cfg n hnull hmax hctx hstmt hwit hproof hreq hrep control hA C
    hZ).congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z) (hAb κ) (hfuel κ z)).symm

/-- Typed-push lift of `voleACT_spendAuthSoundness_execCut`. For every eligible `A` and admitted
`Z`, the environment `Zpoll` that appends the final issuer poll stays admitted by
`voleACTExecCutSource` and `voleACTExecCutTarget`, its push run at any fuel at least
`ucPullBridgeFuel (bZ κ z + 1) (tA κ)` never times out and has a closed strict-PPT output law, and
`voleACTPushSpendAuthGame` on `Z` has success probability `0` at every step budget. -/
theorem voleACT_typedPush_spendAuthSoundness_execCut
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z + 1) (tA κ) ≤ fuel κ z) :
    let Zpoll : Environment (n + 1) ACTInput (ACTOutput n) Q R := fun κ z => do
      let _ ← Z κ z
      let out ← queryParty (0 : Fin (n + 1)) .pollPendingSpend
      return out.isSome
    (voleACTExecCutSource n control).Tests (actPartyPort n) control A C Zpoll ∧
      (voleACTExecCutTarget cfg n control).Tests (actPartyPort n) control A C Zpoll ∧
      (∀ κ z, (run (ucTypedPushSystem (voleACTProtocol cfg n) A C Zpoll κ) z
        (fuel κ z)).eval none = 0) ∧
      IsPPT encBool (fun κ z =>
        exec (ucTypedPushSystem (voleACTProtocol cfg n) A C Zpoll κ) z (fuel κ z)) ∧
      ∀ κ z f, Game.succProbability (voleACTPushSpendAuthGame cfg n (fun κ => ucAdvComp A κ C) C z
        f (fun κ => ucEnvComp Z κ) κ) = 0 := by
  intro Zpoll
  obtain ⟨hsrc, htgt, _⟩ := voleACT_spendAuthSoundness_execCut cfg n hnull hmax hctx hstmt hwit
    hproof hreq hrep control hA C hZ
  have hZpb : ∀ κ z, ProbOracleComp.IsQueryBounded (Zpoll κ z) (bZ κ z + 1) := fun κ z =>
    ((hZb κ z).bind fun _ => (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0)
  exact ⟨hsrc, htgt,
    fun κ z => eval_run_ucTypedPushSystem_none_eq_zero _ A C Zpoll κ z (hZpb κ z) (hAb κ)
      (hfuel κ z),
    isPPT_real_exec_voleACT_typedPush_execCut hnull hmax hctx hstmt hwit hproof hreq hrep hA hsrc
      hZpb hAb hfuel,
    fun κ z f => le_antisymm (voleACT_typedPush_spendAuthSoundness_succWithin cfg n _ C z f
      (fun _ (_ : Unit) _ => True) κ () _ trivial) zero_le⟩

end Real

section Ideal

variable {maxCredit ctxBound : ℕ → ℕ}
  {S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R}
  (hmax : ComputableInPolyTime maxCredit encUnary encNat)
  (hctx : ComputableInPolyTime ctxBound encUnary encUnary)
  (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hSb : ∀ κ, (S κ C).IsExtQueryBounded (tA κ))
  (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z)
include hmax hctx hZb hSb hfuel

/-- Closed strict-PPT output law for the fueled push run of `fact` against a request-cost-bounded
strict-PPT simulator and environment, lifting `isPPT_exec_fact_of_cost`. -/
theorem isPPT_ideal_exec_fact_typedPush_of_cost (hS : S.IsPPT (actIdealNetPort n) control)
    (hS_cost : AdversaryRequestCostBounded (actIdealNetPort n) control S)
    (hZ : Z.IsPPT (actPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fact n maxCredit ctxBound).toProtocol S C Z κ) z (fuel κ z) :=
  (isPPT_exec_fact_of_cost n hmax hctx control hS hS_cost C hZ hZ_cost).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ S C Z κ z (hZb κ z) (hSb κ) (hfuel κ z)).symm

/-- Closed strict-PPT output law for the fueled push run of `fact` under `factExecCutTarget`,
lifting `isPPT_exec_fact_of_execCut`. -/
theorem isPPT_ideal_exec_fact_typedPush_execCut
    (hS : (factExecCutTarget n maxCredit ctxBound control).Eligible control S)
    (hZ : (factExecCutTarget n maxCredit ctxBound control).Tests (actPartyPort n) control S C Z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fact n maxCredit ctxBound).toProtocol S C Z κ) z (fuel κ z) :=
  (isPPT_exec_fact_of_execCut n hmax hctx control hS C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ S C Z κ z (hZb κ z) (hSb κ) (hfuel κ z)).symm

end Ideal

end OutputPPT

/-! ### Immediate spend-view anonymity of `fact` in push execution -/

section SpendOrder

variable {n : ℕ}

/-- The ideal functionality `fact` started from a given state `s₀` instead of its empty initial
state, so that push runs can begin after an arbitrary issuance history. -/
@[expose] def factFrom (maxCredit ctxBound : ℕ → ℕ) (s₀ : ACTState n) :
    Protocol (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) := fun κ C =>
  { State := ACTState n
    init := pure s₀
    handle := ((fact n maxCredit ctxBound).toProtocol κ C).handle }

/-- Environment for the spend-order experiment: honest clients `i` and `j` submit the matched spends
`(nid₁, ctx, debit)` and `(nid₂, ctx, debit)` in order `(i, j)` (`swapped = false`) or `(j, i)`
(`swapped = true`), and the distinguishing suffix `prog` then decides. -/
@[expose] def factSpendOrderEnv (i j : Fin (n + 1)) (nid₁ nid₂ : ℕ) (ctx : List Bool) (debit : ℕ)
    (swapped : Bool)
    (prog : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) :
    Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n)) :=
  fun κ z => do
    if swapped then
      let _ ← queryParty j (.spendReq nid₂ ctx debit)
      let _ ← queryParty i (.spendReq nid₁ ctx debit)
    else
      let _ ← queryParty i (.spendReq nid₁ ctx debit)
      let _ ← queryParty j (.spendReq nid₂ ctx debit)
    prog κ z

variable (maxCredit ctxBound : ℕ → ℕ) (C : Finset (Fin (n + 1))) (s₀ : ACTState n)
  (i j : Fin (n + 1)) (nid₁ nid₂ : ℕ) (ctx : List Bool) (debit : ℕ) (z : List Bool)

/-- Pull-to-push correspondence for the spend-order experiment: at fuel
`ucPullBridgeFuel (b + 2) 1`, the push run of `factFrom` against `dummyAdversary` and
`factSpendOrderEnv` is exactly `factSpendOrderGame`. -/
theorem ucTypedPushGame_factSpendOrderEnv (swapped : Bool)
    (prog : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n)))
    {κ b : ℕ} {fuel : ℕ → List Bool → ℕ} (hb : ProbOracleComp.IsQueryBounded (prog κ z) b)
    (hfuel : ucPullBridgeFuel (b + 2) 1 ≤ fuel κ z) :
    ucTypedPushGame (factFrom maxCredit ctxBound s₀) (dummyAdversary (n + 1) _ _) fuel
        ⟨C, factSpendOrderEnv i j nid₁ nid₂ ctx debit swapped prog, z⟩ κ =
      factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit swapped z prog κ := by
  have hZ : ProbOracleComp.IsQueryBounded
      (factSpendOrderEnv i j nid₁ nid₂ ctx debit swapped prog κ z) (b + 2) := by
    cases swapped <;> exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => hb)).mono (by omega)
  have hA : ∀ q s, ProbOracleComp.IsQueryBounded (((dummyAdversary (n + 1)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n)) κ C).handle
        q).run s) 1 := Machine.isExtQueryBounded_id _
  rw [ucTypedPushGame_eq_ucGame _ _ fuel hZ hA hfuel, ucGame, eval_exec_eq_bind_closeProgram]
  refine (PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans ?_)
  rw [← Machine.closeProgram_map]
  cases swapped <;> rfl

/-- **Push lift of `fact_spendOrderSwap_indistinguishableWithin`:** from any state `s₀` with no
pending spend on `nid₁` or `nid₂`, the push runs of the two submission orders are indistinguishable
with error `0` for every `FactPollSpendOnly` suffix with external-query bound `bZ`, once both step
budgets reach `ucPullBridgeFuel (bZ κ r + 2) 1`. -/
theorem fact_typedPush_spendOrderSwap_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n)) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (honly : ∀ κ r prog, Within κ r prog →
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) FactPollSpendOnly) (prog κ z))
    (hbound : ∀ κ r prog, Within κ r prog → ProbOracleComp.IsQueryBounded (prog κ z) (bZ κ r))
    (hfuel₁ : ∀ κ r prog, Within κ r prog → ucPullBridgeFuel (bZ κ r + 2) 1 ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ r prog, Within κ r prog → ucPullBridgeFuel (bZ κ r + 2) 1 ≤ fuel₂ κ z)
    (hfresh : ∀ e ∈ s₀.spendReqs, ∀ u c d, e.phase = .pending u c d → u ≠ nid₁ ∧ u ≠ nid₂) :
    let game (swapped : Bool) (fuel : ℕ → List Bool → ℕ) := fun prog =>
      ucTypedPushGame (factFrom maxCredit ctxBound s₀) (dummyAdversary (n + 1) _ _) fuel
        ⟨C, factSpendOrderEnv i j nid₁ nid₂ ctx debit swapped prog, z⟩
    Game.IndistinguishableWithin (game false fuel₁) (game true fuel₂) Within (fun _ _ => 0) := by
  intro game κ r prog hw
  dsimp only [game]
  rw [ucTypedPushGame_factSpendOrderEnv _ _ _ _ _ _ _ _ _ _ _ _ _ (hbound κ r prog hw)
      (hfuel₁ κ r prog hw),
    ucTypedPushGame_factSpendOrderEnv _ _ _ _ _ _ _ _ _ _ _ _ _ (hbound κ r prog hw)
      (hfuel₂ κ r prog hw)]
  exact fact_spendOrderSwap_indistinguishableWithin maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit
    z Within honly hfresh κ r prog hw

end SpendOrder

/-! ### Separations of `voleACTProtocol` from `fact` against native push simulators -/

section Separation

variable {n : ℕ} {Q R : Type}

/-- Native push simulator for `fact` with control port `(Q, R)`: any component over the ideal
adversary port signature, with no query, coin, or running-time bound. -/
abbrev FactPushSimulator (n : ℕ) (Q R : Type) : Type 1 :=
  PushComponent (ucAdvSig (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R)

/-- Three-role push system running `fact n maxCredit ctxBound` against a native simulator `S` and a
native environment `Z`. -/
abbrev factPushSystem (maxCredit ctxBound : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin (n + 1)))
    (S : FactPushSimulator n Q R) (Z : ACTPushEnvironment n Q R) :=
  execSystem (ucProtoComp (fact n maxCredit ctxBound).toProtocol κ C) S Z

section Core

variable {cfg : VOLEACTConfig} {κ b : ℕ} {C : Finset (Fin (n + 1))}
  {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R} {z : List Bool}

private theorem eval_exec_push_separation
    {Z₀ : Environment (n + 1) ACTInput (ACTOutput n) Unit Unit}
    {prog : ProbOracleComp (partySpec (n + 1) ACTInput (ACTOutput n)) Bool}
    (hZ : Z κ z = liftParty prog) (hZ₀ : Z₀ κ z = liftParty prog)
    (hb : ProbOracleComp.IsQueryBounded (Z κ z) b)
    (hideal : ∀ S, (UC.exec (fact n cfg.maxCredit cfg.ctxBound).toProtocol S C Z₀ κ z).eval =
      PMF.pure true)
    (hadv : ∀ A S, Game.advantage (ucGame (voleACTProtocol cfg n) A ⟨C, Z₀, z⟩ κ)
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S ⟨C, Z₀, z⟩ κ) = 1)
    (hnone : ∀ (S : FactPushSimulator n Q R) (fuel : ℕ), fuel < ucPullBridgeFuel b 0 →
      (run (factPushSystem cfg.maxCredit cfg.ctxBound κ C S (ucEnvComp Z κ)) z fuel).eval =
        PMF.pure none)
    (A : VOLEACTPushAdversary n Q R) (S : FactPushSimulator n Q R) (fuel₁ fuel₂ : ℕ) :
    (exec (voleACTPushSystem cfg κ C A (ucEnvComp Z κ)) z fuel₁).eval = PMF.pure false ∧
      (exec (factPushSystem cfg.maxCredit cfg.ctxBound κ C S (ucEnvComp Z κ)) z fuel₂).eval =
        PMF.pure (decide (ucPullBridgeFuel b 0 ≤ fuel₂)) := by
  let idle {NQ NR : Type} : ExecAdversary (n + 1) ACTInput (ACTOutput n) NQ NR Unit Unit :=
    fun _ _ => { State := PUnit, init := pure PUnit.unit, handle := fun _ => pure () }
  constructor
  · let f := max fuel₁ (ucPullBridgeFuel b 0)
    have hfalse : (exec (voleACTPushSystem cfg κ C A (ucEnvComp Z κ)) z f).eval =
        PMF.pure false := by
      rw [eval_exec_execSystem_of_liftParty _ A C Z κ z idle Z₀ hZ hZ₀ hb (le_max_right _ _)]
      have h1 := hadv idle idle
      simp only [ucGame] at h1
      rw [hideal idle, Game.advantage_pure_true, Game.failProbability_eq] at h1
      refine Game.succProbability_eq_zero_iff.mp (by_contra fun hne => ?_)
      exact absurd h1 (tsub_lt_self one_pos (pos_iff_ne_zero.mpr hne)).ne
    refine Game.succProbability_eq_zero_iff.mp
      (Game.succProbability_eq_iff_apply_true_eq.mpr (le_antisymm ?_ zero_le))
    have hmono := eval_run_some_mono (voleACTPushSystem cfg κ C A (ucEnvComp Z κ)) z
      (le_max_left fuel₁ (ucPullBridgeFuel b 0)) true
    rw [← eval_typedPushGame_true, ← eval_typedPushGame_true] at hmono
    refine hmono.trans (le_of_eq ?_)
    rw [typedPushGame, hfalse]
    simp
  · by_cases hf : ucPullBridgeFuel b 0 ≤ fuel₂
    · rw [eval_exec_execSystem_of_liftParty _ S C Z κ z idle Z₀ hZ hZ₀ hb hf, hideal idle,
        decide_eq_true hf]
    · rw [eval_exec, hnone S fuel₂ (Nat.lt_of_not_le hf), PMF.pure_map, decide_eq_false hf]
      rfl

private theorem advantage_push_separation {t : ℕ} {G₁ G₂ : Game} {fuel₂ : ℕ}
    (h : G₁ = PMF.pure false ∧ G₂ = PMF.pure (decide (t ≤ fuel₂))) :
    Game.advantage G₁ G₂ = if t ≤ fuel₂ then 1 else 0 := by
  rw [h.1, h.2]
  split_ifs with hf
  · rw [decide_eq_true hf]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [decide_eq_false hf, Game.advantage_self]

private theorem eval_exec_fact_of_runFrom {maxCredit ctxBound : ℕ → ℕ}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R)
    (hrun : ∀ sS : (S κ C).State,
      (Prod.fst <$> Machine.closeProgram
        ((execMachine (fact n maxCredit ctxBound).toProtocol S κ C).runFrom (Z κ z)
          (sS, ({ secParam := κ, corrupt := C } : ACTState n)))).eval = PMF.pure true) :
    (UC.exec (fact n maxCredit ctxBound).toProtocol S C Z κ z).eval = PMF.pure true := by
  rw [eval_exec_eq_bind_closeProgram]
  drop_uniform with sS
  exact (PMF.pure_bind _ _).trans (hrun sS)

end Core

section ImmediateIssue

variable (cfg : VOLEACTConfig) {κ : ℕ} {C : Finset (Fin (n + 1))} {client : Fin (n + 1)}
  {ctx : List Bool} {amt : ℕ} (h0C : (0 : Fin (n + 1)) ∉ C) (hc0 : client ≠ 0) (hcC : client ∉ C)
  (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
  (z : List Bool)
include h0C hc0 hcC hctx hamt₁ hamt₂

/-- **Exact push separation on immediate issuance.** For every native push adversary `A` and every
native push simulator `S`, both without any resource bound, the two-query environment
`actImmediateIssueEnv` separates the push runs of `voleACTProtocol` and `fact` with advantage `1` as
soon as the ideal step budget reaches `ucPullBridgeFuel 2 0 = 5`, and with advantage `0` below it.
`exec` reads an undecided run as `false`, so the ideal run looks like the real one below the
threshold. The real step budget is irrelevant, because a real run never decides `true`. -/
theorem advantage_voleACT_fact_typedPush_immediateIssue (A : VOLEACTPushAdversary n Q R)
    (S : FactPushSimulator n Q R) (fuel₁ fuel₂ : ℕ) :
    let Z := ucEnvComp (actImmediateIssueEnv n (AdvQ := Q) (AdvR := R) client ctx amt) κ
    Game.advantage (exec (voleACTPushSystem cfg κ C A Z) z fuel₁).eval
      (exec (factPushSystem cfg.maxCredit cfg.ctxBound κ C S Z) z fuel₂).eval =
        if ucPullBridgeFuel 2 0 ≤ fuel₂ then 1 else 0 := by
  let prog : ProbOracleComp (partySpec (n + 1) ACTInput (ACTOutput n)) Bool := do
    let _ ← ProbOracleComp.query (client, .issueReq ctx amt)
    let out ← ProbOracleComp.query (0, .pollPendingIssue)
    return out.isSome
  have hlift (Q' R' : Type) :
      actImmediateIssueEnv n (AdvQ := Q') (AdvR := R') client ctx amt κ z = liftParty prog := by
    simp only [actImmediateIssueEnv, prog, liftParty_bind, liftParty_query, liftParty_pure]
  refine advantage_push_separation (eval_exec_push_separation (hlift Q R) (hlift Unit Unit) ?_
    (fun S => eval_exec_fact_of_runFrom S fun sS => ?_)
    (fun A S => advantage_voleACT_vs_fact_immediateIssue_eq_one cfg A S C h0C hc0 hcC hctx hamt₁
      hamt₂ z) (fun S _ hlt => eval_run_execSystem_party_party_eq_none _ S C κ
        (cont := fun _ out => pure out.isSome) rfl hlt) A S fuel₁ fuel₂)
  · exact (actImmediateIssueEnv_withinCalls n client ctx amt C z κ).of_le fun q => by
      cases q <;> simp
  · dsimp only [actImmediateIssueEnv]
    rw [runFrom_fact_queryParty_bind cfg.maxCredit cfg.ctxBound S hcC]
    simp only [factOnInput, hc0, ↓reduceIte, hctx, hamt₁, hamt₂, decide_true, List.nil_append]
    rw [runFrom_fact_queryParty_bind cfg.maxCredit cfg.ctxBound S h0C]
    simp only [factOnInput, ↓reduceIte, ACTState.nextPendingIssue]
    rfl

/-- Push lift of `not_voleACT_fact_immediateIssue_indistinguishableWithin_lt`: no pull simulator
`S`, whatever its query count, makes the push run of `fact` `ε`-indistinguishable from that of
`voleACTProtocol cfg n` for any error `ε κ r < 1` and any `Within` admitting the two-query test, at
any real step budget and any ideal step budget of at least `ucPullBridgeFuel 2 0`. -/
theorem not_voleACT_fact_typedPush_immediateIssue_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → UCTest (n + 1) ACTInput (ACTOutput n) Q R → Prop) (r : Resource)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R)
    (hWithin : Within κ r ⟨C, actImmediateIssueEnv n client ctx amt, z⟩)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} (hfuel : ucPullBridgeFuel 2 0 ≤ fuel₂ κ z)
    {ε : ℕ → Resource → ℝ≥0} (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (ucTypedPushGame (voleACTProtocol cfg n) A fuel₁)
      (ucTypedPushGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S fuel₂) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r ⟨C, actImmediateIssueEnv n client ctx amt, z⟩ hWithin
    (hε.trans_eq ((advantage_voleACT_fact_typedPush_immediateIssue cfg h0C hc0 hcC hctx hamt₁
      hamt₂ z (ucAdvComp A κ C) (ucAdvComp S κ C) (fuel₁ κ z) (fuel₂ κ z)).trans
        (ite_eq_left hfuel)).symm)

end ImmediateIssue

section StmtBound

variable (cfg : VOLEACTConfig) {κ : ℕ} {C : Finset (Fin (n + 1))} {client : Fin (n + 1)}
  {ctx : List Bool} {amt : ℕ} (hc0 : client ≠ 0) (hcC : client ∉ C)
  (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
  (hstmt : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
    ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
      ∀ o ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
        cfg.stmtBound κ < (encActNIZKStmt (ck,
          .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt o, amt⟩)).length)
  (z : List Bool)
include hc0 hcC hctx hamt₁ hamt₂ hstmt

/-- **Exact push separation on the statement-length bound.** When `cfg.stmtBound κ` rejects the
issuance statement of a request that `fact` admits, the one-query environment `actIssueAckEnv`
separates the push runs of `voleACTProtocol` and `fact` for every native push adversary `A` and
native push simulator `S` (even when the issuer is corrupted): advantage `1` as soon as the ideal
step budget reaches `ucPullBridgeFuel 1 0 = 3`, and advantage `0` below it, where the undecided
ideal run is read as `false`. -/
theorem advantage_voleACT_fact_typedPush_stmtBound (A : VOLEACTPushAdversary n Q R)
    (S : FactPushSimulator n Q R) (fuel₁ fuel₂ : ℕ) :
    let Z := ucEnvComp (actIssueAckEnv n (AdvQ := Q) (AdvR := R) client ctx amt) κ
    Game.advantage (exec (voleACTPushSystem cfg κ C A Z) z fuel₁).eval
      (exec (factPushSystem cfg.maxCredit cfg.ctxBound κ C S Z) z fuel₂).eval =
        if ucPullBridgeFuel 1 0 ≤ fuel₂ then 1 else 0 := by
  let prog : ProbOracleComp (partySpec (n + 1) ACTInput (ACTOutput n)) Bool := do
    let out ← ProbOracleComp.query (client, .issueReq ctx amt)
    return out.isSome
  have hlift (Q' R' : Type) :
      actIssueAckEnv n (AdvQ := Q') (AdvR := R') client ctx amt κ z = liftParty prog := by
    simp only [actIssueAckEnv, prog, liftParty_bind, liftParty_query, liftParty_pure]
  refine advantage_push_separation (eval_exec_push_separation (hlift Q R) (hlift Unit Unit) ?_
    (fun S => eval_exec_fact_of_runFrom S fun sS => ?_)
    (fun A S => advantage_voleACT_vs_fact_stmtBound_eq_one cfg A S C hc0 hcC hctx hamt₁ hamt₂ hstmt
      z) (fun S _ hlt => eval_run_execSystem_party_eq_none _ S C κ
        (cont := fun out => pure out.isSome) rfl hlt) A S fuel₁ fuel₂)
  · exact (actIssueAckEnv_withinCalls n client ctx amt C z κ).of_le fun q => by cases q <;> simp
  · dsimp only [actIssueAckEnv]
    rw [runFrom_fact_queryParty_bind cfg.maxCredit cfg.ctxBound S hcC]
    simp only [factOnInput, hc0, ↓reduceIte, hctx, hamt₁, hamt₂, decide_true]
    rfl

/-- Push lift of `not_voleACT_fact_stmtBound_indistinguishableWithin_lt`: no pull simulator `S`,
whatever its query count, makes the push run of `fact` `ε`-indistinguishable from that of
`voleACTProtocol cfg n` for any error `ε κ r < 1` and any `Within` admitting the one-query test, at
any real step budget and any ideal step budget of at least `ucPullBridgeFuel 1 0`. -/
theorem not_voleACT_fact_typedPush_stmtBound_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → UCTest (n + 1) ACTInput (ACTOutput n) Q R → Prop) (r : Resource)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R)
    (hWithin : Within κ r ⟨C, actIssueAckEnv n client ctx amt, z⟩)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} (hfuel : ucPullBridgeFuel 1 0 ≤ fuel₂ κ z)
    {ε : ℕ → Resource → ℝ≥0} (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (ucTypedPushGame (voleACTProtocol cfg n) A fuel₁)
      (ucTypedPushGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S fuel₂) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r ⟨C, actIssueAckEnv n client ctx amt, z⟩ hWithin
    (hε.trans_eq ((advantage_voleACT_fact_typedPush_stmtBound cfg hc0 hcC hctx hamt₁ hamt₂ hstmt z
      (ucAdvComp A κ C) (ucAdvComp S κ C) (fuel₁ κ z) (fuel₂ κ z)).trans (ite_eq_left hfuel)).symm)

end StmtBound

section Asymptotic

variable (cfg : VOLEACTConfig) (control : WordPort Q R)

/-- Push-execution analogue of `EmulatesOn` for `voleACTProtocol cfg n` and `fact`, on the source
profile `p`. For every eligible adversary `A` there is a family of native push simulators, with no
resource bound, such that for every admitted test the two push runs are computationally close at
every step budget above some threshold, which may depend on the test.

Both the simulator and the threshold are chosen as liberally as possible, so that refuting this
notion rules out stricter ones, such as query-bounded or strict-PPT simulators, or fixed fuel
schedules. -/
@[expose] def VOLEACTPushEmulatesFactOn
    (p : Computational.Profile (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n)
      Q R) : Prop :=
  ∀ A, p.Eligible control A →
    ∃ S : ℕ → Finset (Fin (n + 1)) → FactPushSimulator n Q R,
      ∀ C Z, p.Tests (actPartyPort n) control A C Z →
        ∃ fuel₀ : ℕ → List Bool → ℕ, ∀ fuel : ℕ → List Bool → ℕ, (∀ κ z, fuel₀ κ z ≤ fuel κ z) →
          Computational.Close
            (fun κ z => exec (ucTypedPushSystem (voleACTProtocol cfg n) A C Z κ) z (fuel κ z))
            (fun κ z => exec (factPushSystem cfg.maxCredit cfg.ctxBound κ C (S κ C) (ucEnvComp Z κ))
              z (fuel κ z))

variable {cfg control}

/-- Contrapositive monotonicity of `VOLEACTPushEmulatesFactOn`: if `voleACTProtocol cfg n` does not
push-emulate `fact` on a profile `p'`, then it does not push-emulate `fact` on any profile `p`
admitting every adversary and test of `p'`. Matches the contrapositive of
`Computational.EmulatesOn.mono`. -/
theorem not_voleACTPushEmulatesFactOn_mono
    {p p' : Computational.Profile (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n)
      (ACTFullNetR n) Q R}
    (h : ¬ VOLEACTPushEmulatesFactOn cfg control p')
    (hpE : ∀ A, p'.Eligible control A → p.Eligible control A)
    (hpT : ∀ A, p'.Eligible control A → ∀ C Z,
      p'.Tests (actPartyPort n) control A C Z → p.Tests (actPartyPort n) control A C Z) :
    ¬ VOLEACTPushEmulatesFactOn cfg control p := fun hem =>
  h fun A hA =>
    let ⟨S, hS⟩ := hem A (hpE A hA)
    ⟨S, fun C Z hZ => hS C Z (hpT A hA C Z hZ)⟩

private theorem not_voleACTPushEmulatesFactOn_of_advantage {t : ℕ} {C : Finset (Fin (n + 1))}
    {p : Computational.Profile (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hA : p.Eligible control A) (hT : p.Tests (actPartyPort n) control A C Z)
    (hadv : ∃ᶠ κ in Filter.atTop, ∀ (A : VOLEACTPushAdversary n Q R) (S : FactPushSimulator n Q R)
      (fuel₁ fuel₂ : ℕ), Game.advantage
        (exec (voleACTPushSystem cfg κ C A (ucEnvComp Z κ)) [] fuel₁).eval
        (exec (factPushSystem cfg.maxCredit cfg.ctxBound κ C S (ucEnvComp Z κ)) [] fuel₂).eval =
          if t ≤ fuel₂ then 1 else 0) :
    ¬ VOLEACTPushEmulatesFactOn cfg control p := fun hem => by
  obtain ⟨S, hS⟩ := hem A hA
  obtain ⟨fuel₀, hclose⟩ := hS C Z hT
  have hneg := hclose (fun κ z => fuel₀ κ z + t) (fun _ _ => Nat.le_add_right _ _)
    (fun _ => pure []) (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  refine not_negligible_of_frequently_ge one_ne_zero (hadv.mono fun κ h => ?_) hneg
  simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
  exact ((h (ucAdvComp A κ C) (S κ C) _ _).trans (ite_eq_left (Nat.le_add_left _ _))).ge

/-- **Push lift of `not_emulatesOn_voleACT_fact_execCut_immediateIssue`:** no family of native push
simulators emulates `fact` for `voleACTProtocol cfg n` in push execution on the `ExecCap`-restricted
source profile `(voleACTExecCutSource n control).andTester (ExecCap ...)`, with no computability or
PPT hypothesis on `cfg`. Subsumes non-emulation on `voleACTExecCutSource`, `voleACTExecCutTarget`,
and `Computational.Profile.all (actRealNetPort n)` via `not_voleACTPushEmulatesFactOn_mono`. -/
theorem not_voleACTPushEmulatesFactOn_execCut_immediateIssue {C : Finset (Fin (n + 1))}
    (h0C : (0 : Fin (n + 1)) ∉ C) {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ} (hamt₁ : 1 ≤ amt)
    (hfreq : ∃ᶠ κ in Filter.atTop, ctx.length ≤ cfg.ctxBound κ ∧ amt < cfg.maxCredit κ) :
    ¬ VOLEACTPushEmulatesFactOn cfg control ((voleACTExecCutSource n control).andTester
      (Computational.ExecCap (actPartyPort n) (actFullNetPort n) control
        (voleACTProtocol cfg n))) := by
  obtain ⟨A, hA, hT⟩ := exists_eligible_execCap_actIssueEnv n control
  exact not_voleACTPushEmulatesFactOn_of_advantage hA (hT cfg C client ctx amt).1
    (hfreq.mono fun κ ⟨hctx, hamt₂⟩ => advantage_voleACT_fact_typedPush_immediateIssue cfg h0C hc0
      hcC hctx hamt₁ hamt₂ [])

/-- **Push lift of `not_emulatesOn_voleACT_fact_execCut_stmtBound`:** the same unconditional
non-emulation on `(voleACTExecCutSource n control).andTester (ExecCap ...)`, witnessed by the
one-query test, whenever `cfg.stmtBound` infinitely often rejects the issuance statement of a
request that `fact` admits. The issuer may be corrupted, and no computability or PPT hypothesis on
`cfg` is assumed. Subsumes `voleACTExecCutSource`, `voleACTExecCutTarget`, and
`Computational.Profile.all (actRealNetPort n)` via `not_voleACTPushEmulatesFactOn_mono`. -/
theorem not_voleACTPushEmulatesFactOn_execCut_stmtBound {C : Finset (Fin (n + 1))}
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ} (hamt₁ : 1 ≤ amt)
    (hfreq : ∃ᶠ κ in Filter.atTop, ctx.length ≤ cfg.ctxBound κ ∧ amt < cfg.maxCredit κ ∧
      ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
        ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
          ∀ o ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
            cfg.stmtBound κ < (encActNIZKStmt (ck,
              .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt o, amt⟩)).length) :
    ¬ VOLEACTPushEmulatesFactOn cfg control ((voleACTExecCutSource n control).andTester
      (Computational.ExecCap (actPartyPort n) (actFullNetPort n) control
        (voleACTProtocol cfg n))) := by
  obtain ⟨A, hA, hT⟩ := exists_eligible_execCap_actIssueEnv n control
  exact not_voleACTPushEmulatesFactOn_of_advantage hA (hT cfg C client ctx amt).2
    (hfreq.mono fun κ ⟨hctx, hamt₂, hstmt⟩ => advantage_voleACT_fact_typedPush_stmtBound cfg hc0 hcC
      hctx hamt₁ hamt₂ hstmt [])

end Asymptotic

end Separation

/-! ### Closed witnesses -/

-- Exact ideal thresholds `5` and `3` for every base configuration, witnessed at empty control reply
-- type `R = Empty` by always-yielding native components.
private example (cfg : VOLEACTConfig) (κ : ℕ) :
    let c : VOLEACTConfig :=
      { cfg with maxCredit := fun _ => 2, ctxBound := fun _ => 0, stmtBound := fun _ => 0 }
    let A : VOLEACTPushAdversary 1 Unit Empty := .ofPure Unit () fun _ _ => (.yield, ())
    let S : FactPushSimulator 1 Unit Empty := .ofPure Unit () fun _ _ => (.yield, ())
    let adv (Z : Environment 2 ACTInput (ACTOutput 1) Unit Empty) (f₁ f₂ : ℕ) :=
      Game.advantage (exec (voleACTPushSystem c κ ∅ A (ucEnvComp Z κ)) [] f₁).eval
        (exec (factPushSystem c.maxCredit c.ctxBound κ ∅ S (ucEnvComp Z κ)) [] f₂).eval
    adv (actImmediateIssueEnv 1 1 [] 1) 0 5 = 1 ∧ adv (actImmediateIssueEnv 1 1 [] 1) 5 4 = 0 ∧
      adv (actIssueAckEnv 1 1 [] 1) 0 3 = 1 ∧ adv (actIssueAckEnv 1 1 [] 1) 3 2 = 0 := by
  intro c A S adv
  have h1 := advantage_voleACT_fact_typedPush_immediateIssue c (κ := κ) (C := ∅) (client := 1)
    (ctx := []) (amt := 1) (by simp) (by decide) (by simp) le_rfl le_rfl Nat.one_lt_two [] A S
  have h2 := advantage_voleACT_fact_typedPush_stmtBound c (κ := κ) (C := ∅) (client := 1)
    (ctx := []) (amt := 1) (by decide) (by simp) le_rfl le_rfl Nat.one_lt_two
    (fun _ _ _ _ _ _ => by
      rw [show c.stmtBound κ = 0 from rfl]
      enc_len) [] A S
  exact ⟨(h1 0 5).trans (ite_eq_left (by decide)), (h1 5 4).trans (ite_eq_right (by decide)),
    (h2 0 3).trans (ite_eq_left (by decide)), (h2 3 2).trans (ite_eq_right (by decide))⟩

-- Closed asymptotic non-emulation over every control port on the `ExecCap`-restricted source,
-- and on `voleACTExecCutSource` and `voleACTExecCutTarget` via
-- `not_voleACTPushEmulatesFactOn_mono`.
private example (cfg : VOLEACTConfig) {Q R : Type} (control : WordPort Q R) :
    let c : VOLEACTConfig := { cfg with maxCredit := fun _ => 2, ctxBound := fun _ => 0 }
    ¬ VOLEACTPushEmulatesFactOn (n := 1) c control
        ((voleACTExecCutSource 1 control).andTester
          (Computational.ExecCap (actPartyPort 1) (actFullNetPort 1) control
            (voleACTProtocol c 1))) ∧
      ¬ VOLEACTPushEmulatesFactOn (n := 1) c control (voleACTExecCutSource 1 control) ∧
      ¬ VOLEACTPushEmulatesFactOn (n := 1) c control (voleACTExecCutTarget c 1 control) := by
  intro c
  have h := not_voleACTPushEmulatesFactOn_execCut_immediateIssue (n := 1) (cfg := c)
    (control := control) (C := ∅) (client := 1) (ctx := []) (amt := 1) (by simp) (by decide)
    (by simp) le_rfl (Filter.Frequently.of_forall fun _ => ⟨le_rfl, Nat.one_lt_two⟩)
  exact ⟨h,
    not_voleACTPushEmulatesFactOn_mono h (fun _ hA => hA)
      (fun _ _ _ _ ⟨hZ, hcost, _⟩ => ⟨hZ, hcost⟩),
    not_voleACTPushEmulatesFactOn_mono h (fun _ ⟨hAp, _⟩ => ⟨hAp, trivial⟩)
      (fun _ _ _ _ ⟨hZ, _, hcap⟩ => ⟨hZ, hcap⟩)⟩

-- Spend-order anonymity from a state holding two spendable notes, at the step budget `13`.
private example (C : Finset (Fin 3)) :
    let s₀ : ACTState 2 := { secParam := 0, corrupt := C, notes :=
      [⟨0, actOwnerOf C 1, 1, 0, [], true⟩, ⟨2, actOwnerOf C 2, 1, 0, [], true⟩] }
    let game (swapped : Bool) (prog : Environment 3 ACTInput (ACTOutput 2)
        (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) :=
      ucTypedPushGame (factFrom (fun _ => 2) (fun _ => 0) s₀) (dummyAdversary 3 _ _)
        (fun _ _ => 13) ⟨C, factSpendOrderEnv 1 2 0 2 [] 1 swapped prog, []⟩
    Game.IndistinguishableWithin (game false) (game true)
      (fun _ (_ : Unit) prog => prog = fun _ _ =>
        queryParty 0 .pollPendingSpend >>= fun out => pure out.isSome) (fun _ _ => 0) :=
  fact_typedPush_spendOrderSwap_indistinguishableWithin (fun _ => 2) (fun _ => 0) C _ 1 2 0 2 [] 1
    [] (bZ := fun _ _ => 1)
    (by
      rintro _ _ _ rfl
      exact (OracleComp.QueriesSatisfy.query
        (q := Sum.inr (Sum.inl (0, ACTInput.pollPendingSpend))) trivial).bind fun _ => .pure _)
    (by
      rintro _ _ _ rfl
      exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0)
    (fun _ _ _ _ => by decide) (fun _ _ _ _ => by decide) (fun _ he => absurd he List.not_mem_nil)

end Cslib.Crypto.Protocols.UC.TypedPush
