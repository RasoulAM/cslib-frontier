/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Concrete
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates.Internal.FactBounds
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Hardening (`Profile.execCut`) and Separations for VOLE-ACT

This module provides honest-scope `Computational.Profile.execCut` hardening (`#10521`) and
computational security/separation lifts (`#8377`) for the `(n + 1)`-party VOLE-ACT protocol
`voleACTProtocol` and the ideal anonymous credit token functionality `fact`. All definitions and
theorems here are original library infrastructure (not cited theorems of `[VOLEACT2026]` or
`[Canetti2020]`).

## Model boundary and honest scope

* **No simulator or UC realization of `fact` is claimed.** `voleACTProtocol` has no simulator and
  does not UC-emulate `fact`; `Protocol.lean` documents seven structural deviations between
  `voleACTProtocol` and `fact`: (1) adversary-delivered vs. immediate issuer visibility, (2)
  delivery-order vs. client-handle indexing, (3) idempotent accepted-spend cache and rejected-tuple
  suppression, (4) concurrent spend queueing (at most one `.pending` per `(ctx, nf)`) vs.
  multi-pending rejection, (5) `VOLEACTConfig` word-length admission bounds, (6) plaintext
  nullifier-reuse linkability across retries and concurrent spends, and (7) non-confidential
  `fanon`/`fnizk` transport, in-flight replay, and client change-opening drop on rejection. This
  module lifts the exact advantage-`1` separations of `Concrete.lean` for Differences #1 and #5 to
  computability-free `¬ EmulatesOn` (from the intersected source profile
  `(voleACTExecCutSource n control).andTester (ExecCap ...)` to any target profile, subsuming
  `voleACTExecCutSource`, `voleACTExecCutTarget`, `Profile.all`, and `BoundedEmulation` via
  `EmulatesOn.mono`) and concrete `RuntimeBudget` `¬ ConcreteEmulates` (for every error `< 1`).
* **No universal-state `Protocol.IsPPT` is asserted or refuted** for `voleACTHybrid` or
  `voleACTProtocol` (see `Certificates.lean`; left open under `#8377`). Instead,
  `voleACTExecCutTarget_tests_of_source` obtains `ExecCap` from `Certificates.lean` assuming only
  `IsPPTOn` for `cfg.nullifierSample` (no computability assumptions on `VOLEACTConfig` admission
  bounds), and `isPPT_real_exec_voleACT_execCut` obtains a closed untruncated `IsPPT encBool`
  output law under explicit configuration computability hypotheses (no `Prop`-valued bundling
  structures).
* **No global `Machine.IsReplyBounded`:** both `voleACTProtocol` and `fact` fail state-independent
  `Machine.IsReplyBounded` (`not_isReplyBounded_voleACTProtocol`, `not_isReplyBounded_fact`), so
  reachable `ExecCap` profiles are required.
* **Computability-free ideal `fact` reply caps:** `protocolCap_fact_of_cost` and
  `execCap_fact_of_cost` hold for arbitrary `maxCredit` and `ctxBound` (without computability
  assumptions, `Environment.IsPPT`, or `SteadyAdversaryAdmissible`) via a direct step-indexed
  `ACTState` invariant in the privately imported internal FactBounds module.
* **Request-cost admission and `#10521` `ProtocolCap` separation:** `voleACTExecCutSource`
  requires `AdversaryRequestCostBounded` on adversaries and `HasPolyRequestCost` on environments
  (both quantify over all states/untruncated replies, excluding reply-amplifying request growth,
  without requiring `SteadyAdversaryAdmissible`). The `fact`-specific `ProtocolCap` boundary is
  proved sharp here: `fact_pollDoubling_protocolCap_separation` exhibits a stateless strict-PPT,
  globally reply-bounded simulator `factPollDoublingSim` and `1`-query `HasPolyRequestCost`
  environment admitted by `(Profile.all (actIdealNetPort n)).withAdversaryCap` that violate
  `ProtocolCap` on `fact` (even at `ctxBound = 0`, whenever `client ≠ 0`, `client ∈ C`, and
  `2 ≤ maxCredit κ` infinitely often) by repeatedly polling `openIssueViews` and duplicating the
  pending count. (The protocol-agnostic `AdversaryCap` echo-doubling witness is kept as a private
  test in the UCVOLEACTProtocol test module, matching sibling UC modules.)
* **Underlying UC model:** fixed `n + 1` parties, static corruption `C : Finset (Fin (n + 1))`,
  pull-based scheduling, uniform strict-PPT auxiliary-input samplers, embedded `fanon` (not
  directly replaceable via `UC.compose`) vs. composed `fnizk`. No equivalence to the interactive
  Turing machine UC model of `[Canetti2020]` is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTExecCutSource`: request-cost-bounded, steadiness-free
  source profile for `voleACTProtocol`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.factExecCutTarget`: canonical `Profile.execCut` profiles for
  `voleACTProtocol` and `fact`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.factPollDoublingSim`: `#10521` `ProtocolCap` separation
  witness on `fact`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTExecCutTarget_tests_of_source`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.isPPT_real_exec_voleACT_execCut`: source eligibility,
  `execCut` target admission, and closed strict-PPT real execution.
* `Cslib.Crypto.Protocols.UC.VOLEACT.protocolCap_fact_of_cost`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.execCap_fact_of_cost`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.isPPT_exec_fact_of_cost`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.isPPT_exec_fact_of_execCut`: ideal `fact` reply caps and
  closed strict-PPT execution.
* `Cslib.Crypto.Protocols.UC.VOLEACT.not_isReplyBounded_voleACTProtocol`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.not_isReplyBounded_fact`: failure of global reply bounds.
* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACT_spendAuthSoundness_execCut`: PPT-lifted `(V4)`
  spend-authorization soundness on `voleACTExecCutSource`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.actImmediateIssueEnv_isPPT`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actImmediateIssueEnv_hasPolyRequestCost`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actIssueAckEnv_isPPT`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actIssueAckEnv_hasPolyRequestCost`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.exists_eligible_execCap_actIssueEnv`: PPT, cost, and
  computability-free `ExecCap` admission certificates for the Difference #1 and #5 distinguishing
  environments.
* `Cslib.Crypto.Protocols.UC.VOLEACT.not_emulatesOn_voleACT_fact_execCut_immediateIssue`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.exists_runtimeBudget_not_concreteEmulates_immediateIssue`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.not_emulatesOn_voleACT_fact_execCut_stmtBound`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.exists_runtimeBudget_not_concreteEmulates_stmtBound`:
  computability-free asymptotic `¬ EmulatesOn` and concrete `RuntimeBudget` UC separations
  (Differences #1 and #5).
* `Cslib.Crypto.Protocols.UC.VOLEACT.fact_pollDoubling_protocolCap_separation`: `#10521`
  `ProtocolCap` poll-doubling separation on `fact`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework context.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token protocol and `(V4)` range-bound context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Execution-capped profiles -/

/-- Library definition (no cited definition): steadiness-free, request-cost-bounded source profile
for `voleACTProtocol` over control port `control`, admitting strict-PPT
`AdversaryRequestCostBounded` adversaries and strict-PPT `HasPolyRequestCost` environments. -/
@[expose] def voleACTExecCutSource (n : ℕ) {Q R : Type} (control : WordPort Q R) :
    Profile (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R where
  network := actRealNetPort n
  adversary := AdversaryRequestCostBounded (actRealNetPort n) control
  tester _ _ Z := HasPolyRequestCost (actPartyPort n) control Z

/-- Library definition (no cited definition): canonical `Profile.execCut` profile for
`voleACTProtocol cfg n` over control port `control`. -/
@[expose] def voleACTExecCutTarget (cfg : VOLEACTConfig) (n : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Profile (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R :=
  Profile.execCut (actPartyPort n) (actFullNetPort n) control (voleACTProtocol cfg n)

/-- Library definition (no cited definition): canonical `Profile.execCut` target profile for the
ideal functionality `fact n maxCredit ctxBound` over control port `control`. -/
@[expose] def factExecCutTarget (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Profile (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R :=
  Profile.execCut (actPartyPort n) (actBackPort n) control (fact n maxCredit ctxBound).toProtocol

/-- Library theorem (no cited result): `dummyAdversary` is eligible in `voleACTExecCutSource` at
`actRealNetPort n`. -/
theorem voleACTExecCutSource_eligible_dummy (n : ℕ) :
    (voleACTExecCutSource n (actRealNetPort n)).Eligible (actRealNetPort n)
      (dummyAdversary (n + 1)
        (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
        (RoutedNetR (ACTOutput n) (ACTFullNetR n))) :=
  ⟨Adversary.isPPT_dummyAdversary (n + 1) (actRealNetPort n),
    adversaryRequestCostBounded_dummyAdversary (n + 1) (actRealNetPort n)⟩

/-- Library theorem (no cited result): every `(A, C, Z)` eligible and admitted under
`voleACTExecCutSource` is admitted by `voleACTExecCutTarget cfg n control` (carries `ExecCap` on
`voleACTProtocol cfg n`), requiring only `IsPPTOn` for `cfg.nullifierSample` and no computability
assumptions on `VOLEACTConfig` admission bounds or `SteadyAdversaryAdmissible`. -/
theorem voleACTExecCutTarget_tests_of_source (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    (hA : (voleACTExecCutSource n control).Eligible control A)
    (C : Finset (Fin (n + 1))) {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hZ : (voleACTExecCutSource n control).Tests (actPartyPort n) control A C Z) :
    (voleACTExecCutTarget cfg n control).Tests (actPartyPort n) control A C Z :=
  ⟨hZ.1, execCap_voleACTProtocol_of_cost cfg n hnull control hA.1 hA.2 C Z hZ.2⟩

/-- Library theorem (no cited result): every `(A, C, Z)` eligible and admitted under
`voleACTExecCutSource` yields a closed untruncated `IsPPT encBool` output law for
`exec (voleACTProtocol cfg n) A C Z`. -/
theorem isPPT_real_exec_voleACT_execCut (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    (hstmt : ComputableInPolyTime cfg.stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime cfg.witBound encUnary encUnary)
    (hproof : ComputableInPolyTime cfg.proofBound encUnary encUnary)
    (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encNat)
    (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    (hA : (voleACTExecCutSource n control).Eligible control A)
    (C : Finset (Fin (n + 1))) {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hZ : (voleACTExecCutSource n control).Tests (actPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (voleACTProtocol cfg n) A C Z κ z) :=
  isPPT_real_exec_voleACT_of_cost cfg n hnull hmax hctx hstmt hwit hproof hreq hrep
    control hA.1 hA.2 C hZ.1 hZ.2

/-! ### 2. Ideal `fact` execution-cap hardening -/

/-- Library theorem (no cited result): reachable `ProtocolCap` for `fact n maxCredit ctxBound`
under `AdversaryRequestCostBounded` and `HasPolyRequestCost`, requiring **no** computability
assumptions on `maxCredit` or `ctxBound`, no `Sim.IsPPT`, no `Z.IsPPT`, and no steadiness. -/
theorem protocolCap_fact_of_cost (n : ℕ) (maxCredit ctxBound : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R}
    (hS_cost : AdversaryRequestCostBounded (actIdealNetPort n) control Sim)
    (C : Finset (Fin (n + 1))) (Z : Environment (n + 1) ACTInput (ACTOutput n) Q R)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z) :
    ProtocolCap (actPartyPort n) (actBackPort n)
      (fact n maxCredit ctxBound).toProtocol Sim C Z := by
  let iE := WordInterface.exec (actPartyPort n) (actIdealNetPort n)
  obtain ⟨B, hB, hZ'⟩ :=
    hasPolyRequestCost_absorbAdversary (actPartyPort n) (actIdealNetPort n) control hS_cost C Z
      hZ_cost
  let cap (e : EnvParam) : ℕ := Internal.factReplyBound n (B (e.secParam, e.aux))
  refine ⟨cap, by realize_ppt [cap, Internal.factReplyBound, Internal.factViewBound],
    fun e State oracle sO s0 hs0 => ?_⟩
  have hs0_eq : s0 = ({ secParam := e.secParam, corrupt := C } : ACTState n) := by
    have h : (s0 : ACTState n) ∈
        (ProbComp.eval (pure ({ secParam := e.secParam, corrupt := C } : ACTState n))).support :=
      hs0
    rw [ProbComp.eval_pure] at h
    exact (PMF.mem_support_pure_iff _ _).mp h
  set Be := B (e.secParam, e.aux)
  have hrec : ∀ {α : Type} {prog : ProbOracleComp _ α} {rem : ℕ},
      OracleComp.IsCostBounded iE.requestCost prog rem →
      ∀ j s sO, j + rem ≤ Be → Internal.FactStateBounded Be j s →
        RepliesFitOn (corruptRouter C ((fact n maxCredit ctxBound).toProtocol e.secParam C))
          WordInterface.empty iE e.replyBound (cap e) oracle prog s sO := by
    intro α prog rem hcb
    induction hcb with
    | pure a _ =>
      intro _ s sO _ _
      exact RepliesFitOn.pure
        (m := corruptRouter C ((fact n maxCredit ctxBound).toProtocol e.secParam C)) a s sO
    | liftBind op cont rem _ ih =>
      intro j s sO hj hs
      cases op with
      | inl _ =>
        exact .coin fun u => ih u j s sO (by simpa [WordInterface.requestCost] using hj) hs
      | inr q =>
        dsimp only [WordInterface.requestCost, Sum.elim_inr] at hj
        have hqL : (iE.request q).length ≤ Be := by omega
        refine .query (fun ⟨y, _⟩ hy => ?_) (fun ⟨y, sO'⟩ hy => ?_)
        · exact (Internal.factStateBounded_routed maxCredit ctxBound C (by omega) hs q hqL
            (ProbOracleComp.mem_support_of_mem oracle hy)).1
        · exact ih y.1 (j + 1) y.2 sO' (by omega)
            (Internal.factStateBounded_routed maxCredit ctxBound C (by omega) hs q hqL
              (ProbOracleComp.mem_support_of_mem oracle hy)).2
  exact hrec (hZ' e.secParam e.aux) 0 s0 sO (by omega)
    (hs0_eq ▸ Internal.factStateBounded_init Be e.secParam C)

/-- Library theorem (no cited result): reachable `ExecCap` for `fact n maxCredit ctxBound` for every
strict-PPT `AdversaryRequestCostBounded` simulator `Sim` and `HasPolyRequestCost` environment `Z`
(no computability assumptions on `maxCredit` or `ctxBound`, no `Z.IsPPT`, no steadiness). -/
theorem execCap_fact_of_cost (n : ℕ) (maxCredit ctxBound : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R}
    (hS : Sim.IsPPT (actIdealNetPort n) control)
    (hS_cost : AdversaryRequestCostBounded (actIdealNetPort n) control Sim)
    (C : Finset (Fin (n + 1))) (Z : Environment (n + 1) ACTInput (ACTOutput n) Q R)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z) :
    ExecCap (actPartyPort n) (actBackPort n) control
      (fact n maxCredit ctxBound).toProtocol Sim C Z :=
  ⟨(hS.liftAdversary (party := actPartyPort n)).replyCapOn_of_cost C Z hZ_cost,
    protocolCap_fact_of_cost n maxCredit ctxBound control hS_cost C Z hZ_cost⟩

/-- Library theorem (no cited result): closed untruncated `IsPPT encBool` output law for
`exec (fact n maxCredit ctxBound).toProtocol Sim C Z` under `AdversaryRequestCostBounded` and
`HasPolyRequestCost`, given binary-encoded `maxCredit` and unary-encoded `ctxBound`. -/
theorem isPPT_exec_fact_of_cost (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R}
    (hS : Sim.IsPPT (actIdealNetPort n) control)
    (hS_cost : AdversaryRequestCostBounded (actIdealNetPort n) control Sim)
    (C : Finset (Fin (n + 1))) {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hZ : Z.IsPPT (actPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fact n maxCredit ctxBound).toProtocol Sim C Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex (actInputPort n))
    (fact_isPPT n hmax hctx).toProtocol hS hS_cost C hZ hZ_cost

/-- Library theorem (no cited result): every `(Sim, C, Z)` eligible and admitted under
`factExecCutTarget n maxCredit ctxBound control` has a closed untruncated `IsPPT encBool` output
law for `exec (fact n maxCredit ctxBound).toProtocol Sim C Z`. -/
theorem isPPT_exec_fact_of_execCut (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R}
    (hS : (factExecCutTarget n maxCredit ctxBound control).Eligible control Sim)
    (C : Finset (Fin (n + 1))) {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hZ : (factExecCutTarget n maxCredit ctxBound control).Tests (actPartyPort n) control Sim C Z) :
    IsPPT encBool (fun κ z => exec (fact n maxCredit ctxBound).toProtocol Sim C Z κ z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (actInputPort n))
    (fact_isPPT n hmax hctx).toProtocol hS.1 hZ.1 C hZ.2.1 hZ.2.2

/-! ### 3. Failure of global state-independent `Machine.IsReplyBounded` -/

/-- Library theorem (no cited result): `voleACTProtocol cfg n` is not globally
`Machine.IsReplyBounded`, because `ACTNetQ.getParams` returns the unguarded stored commitment key
`s.ck` on arbitrary states. -/
theorem not_isReplyBounded_voleACTProtocol (cfg : VOLEACTConfig) (n : ℕ) :
    ¬ Machine.IsReplyBounded (voleACTProtocol cfg n) WordInterface.empty
      (WordInterface.protocol (actPartyPort n) (actFullNetPort n)) := by
  rintro ⟨bound, _, hbound⟩
  let p : PPTParam (n + 1) := ⟨0, 0, ∅⟩
  let ck := List.replicate (bound p + 1) true
  let sP : VOLEACTState n :=
    { secParam := 0, corrupt := ∅, ck := ck, issuerPK := none, issuerSK := none,
      anon := { secParam := 0 } }
  let sN : NIZKState n := { secParam := 0 }
  let y : ACTFullNetR n × VOLEACTState n × NIZKState n :=
    (Sum.inl (ACTNetR.params ck none), (sP, sN))
  have hmem : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (((voleACTProtocol cfg n 0 ∅).handle (.inr (.inl .getParams))).run (sP, sN))) := by
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0 (pure y))
    rw [ProbOracleComp.lowerWith_pure]
    simp
  have hle := hbound p (.inr (.inl .getParams)) (sP, sN) _ hmem
  have hck : ck.length = bound p + 1 := List.length_replicate
  enc_len [y, WordInterface.protocol, WordInterface.sum, WordInterface.net, actFullNetPort,
    WordPort.sum, actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetREquiv, encACTNetRSum,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hle

/-- Library theorem (no cited result): `(fact n maxCredit ctxBound).toProtocol` is not globally
`Machine.IsReplyBounded`, because `ACTBackQ.poll` returns stored pending-issuance contexts of
arbitrary length on arbitrary states. -/
theorem not_isReplyBounded_fact (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (fact n maxCredit ctxBound).toProtocol WordInterface.empty
      (WordInterface.protocol (actPartyPort n) (actBackPort n)) := by
  rintro ⟨bound, _, hbound⟩
  let p : PPTParam (n + 1) := ⟨0, 0, ∅⟩
  let ctx := List.replicate (bound p + 1) true
  let s : ACTState n :=
    { secParam := 0, corrupt := ∅, issueReqs := [{ phase := .pending ctx 1, client := 0 }] }
  let v : ACTIssueView n := { reqId := 0, client := 0, ctx := ctx, amt := 1, decision := none }
  have hmem : (ACTBackR.snapshot [v] [], s) ∈
      OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
        ((((fact n maxCredit ctxBound).toProtocol 0 ∅).handle (.inr .poll)).run s)) := by
    change (ACTBackR.snapshot [v] [], s) ∈
      OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
        (pure (ACTBackR.snapshot [v] [], s)))
    rw [ProbOracleComp.lowerWith_pure]
    simp
  have hle := hbound p (.inr .poll) s _ hmem
  have hctx : ctx.length = bound p + 1 := List.length_replicate
  enc_len [WordInterface.protocol, WordInterface.sum, WordInterface.net, actBackPort,
    actBackREquiv, encACTIssueView_apply, v, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hle

/-! ### 4. Shared stateless-adversary and party-query helpers -/

private def pureStatelessAdv (n : ℕ) {NQ NR Q R : Type} (f : Q → R) :
    Adversary (n + 1) Q R NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun q => pure (f q) }

private theorem constAdv_eligible (n : ℕ) {Q R : Type} (control : WordPort Q R) :
    let A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R :=
      pureStatelessAdv n fun _ => control.replyDecoder.decode []
    (voleACTExecCutSource n control).Eligible control A := by
  let EArg := encHandlerCall (encPPTParam (n + 1)) (encFinite Unit) encBits
  let r0 := control.reply (control.replyDecoder.decode [])
  refine ⟨⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam (n + 1)) (encOut := encBits)
      []).isPPTOn
    handle := (ComputableInPolyTime.const (encIn := EArg) (encOut := encProd encBits encBits)
      (r0, [])).isOraclePPTOn.of_eq fun ⟨_, ⟨_, _⟩, _⟩ => by
      simp only [wordHandle, pureStatelessAdv, punitWordCodec, WordInterface.net, StateT.run_pure,
        ProbOracleComp.lowerWith_pure]
      rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hm => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hm
      exact Nat.le_refl 0 }⟩,
    ⟨fun _ _ => 0, PolyBounded.const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private theorem isOraclePPTOn_constPartyQuery {n : ℕ} {Q R α : Type}
    (control : WordPort Q R) {ea : α ↪ List Bool} {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary) (i : Fin (n + 1)) (x : ACTInput) :
    IsOraclePPTOn ea (actPartyPort n).reply fun a =>
      ProbOracleComp.lowerWith (WordInterface.exec (actPartyPort n) control) (lim a)
        (queryParty i x) := by
  let iE := WordInterface.exec (actPartyPort n) control
  have hq := IsOraclePPTOn.query_take (op := (Sum.inl () : iE.Channel))
    (ComputableInPolyTime.const (encIn := ea) (encOut := encBits) ((actPartyPort n).query (i, x)))
    hlim
  exact (hq.map (actPartyPort n).replyDecoder.computableInPolyTime).of_eq fun _ => by
    simp only [queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.elim_inl]
    rfl

private theorem isOraclePPTOn_constPartyQuery_isSome {n : ℕ} {Q R α : Type}
    (control : WordPort Q R) {ea : α ↪ List Bool} {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary) (i : Fin (n + 1)) (x : ACTInput) :
    IsOraclePPTOn ea encBool fun a =>
      ProbOracleComp.lowerWith (WordInterface.exec (actPartyPort n) control) (lim a)
        (queryParty i x >>= fun out => pure out.isSome) :=
  (WordInterface.exec (actPartyPort n) control).isOraclePPTOn_lowerWith_bind
    (isOraclePPTOn_constPartyQuery control hlim i x)
    ((WordInterface.exec (actPartyPort n) control).isOraclePPTOn_lowerWith_pure
      (f := fun p : α × Option (ACTOutput n) => p.2.isSome)
      (by realize_ppt [actPartyPort, WordPort.party]))

private theorem not_close_of_freq_adv_eq_one {x y : Run}
    (hfreq : ∃ᶠ κ in Filter.atTop, Game.advantage (x κ []).eval (y κ []).eval = 1) :
    ¬ Close x y := fun hclose => by
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_ (hclose _ hdraw)
  refine hfreq.mono fun κ hκ => ?_
  simp only [sampled, ProbComp.eval_pure, PMF.pure_bind, hκ, le_refl]

private theorem exists_runtimeBudget_not_concreteEmulates_of_adv {n : ℕ} {Q R : Type}
    {Res : Type*} (cfg : VOLEACTConfig) (control : WordPort Q R)
    (C : Finset (Fin (n + 1))) {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hZ : Z.IsPPT (actPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z)
    (minCap : ℕ → ℕ) (hmin : PolynomiallyBounded minCap)
    (P : ℕ → Prop)
    (hadv : ∀ κ, P κ →
      ∀ (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R)
        (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R),
        Game.advantage (exec (voleACTProtocol cfg n) A C Z κ []).eval
          (exec (fact n cfg.maxCredit cfg.ctxBound).toProtocol S C Z κ []).eval = 1) :
    ∃ budget : ℕ → RuntimeBudget,
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, minCap κ ≤ (budget κ).replyCap) ∧
      ∀ κ, P κ →
        ∀ (t : ConcreteProfile (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R Res)
          (Φ : ℕ → RuntimeBudget → Res) (ε : ℕ → RuntimeBudget → ℝ≥0),
          ε κ (budget κ) < 1 →
          ¬ ConcreteEmulates
            (ConcreteProfile.ofRuntime (actPartyPort n) control
              (voleACTExecCutSource n control) minCap)
            t (voleACTProtocol cfg n) (fact n cfg.maxCredit cfg.ctxBound).toProtocol Φ ε := by
  let draw : Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  obtain ⟨budget, hpoly, hcap, hwr⟩ := exists_polyRuntimeSchedule hZ hdraw minCap hmin
  refine ⟨budget, hpoly, hcap, fun κ hP t Φ ε hε hem => ?_⟩
  obtain ⟨S, w⟩ := hem _ (constAdv_eligible n control)
  have hb := w.bound κ (budget κ) C Z draw ⟨hZ_cost, hcap κ, hwr κ⟩
  simp only [sampled, draw, ProbComp.eval_pure, PMF.pure_bind, hadv κ hP _ S] at hb
  exact not_lt_of_ge hb hε

/-! ### 5. PPT-lifted `(V4)` spend-authorization soundness -/

/-- Library theorem (no cited result): PPT-lifted `(V4)` spend-authorization soundness on
`voleACTExecCutSource`. For every eligible `A` and admitted `Z`, appending the final issuer
`pollPendingSpend` query yields an environment `Zpoll` that remains admitted in
`voleACTExecCutSource`, satisfies `ExecCap` (`voleACTExecCutTarget`), and has a closed untruncated
`IsPPT encBool` execution, while `voleACTSpendAuthGame` on `Z *> pure ()` has success probability
`0` (specializing the unconditional `voleACT_spendAuthSoundness_succWithin` of `Concrete.lean`). -/
theorem voleACT_spendAuthSoundness_execCut (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    (hstmt : ComputableInPolyTime cfg.stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime cfg.witBound encUnary encUnary)
    (hproof : ComputableInPolyTime cfg.proofBound encUnary encUnary)
    (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encNat)
    (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    (hA : (voleACTExecCutSource n control).Eligible control A)
    (C : Finset (Fin (n + 1))) {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hZ : (voleACTExecCutSource n control).Tests (actPartyPort n) control A C Z) :
    let Zpoll : Environment (n + 1) ACTInput (ACTOutput n) Q R := fun κ z => do
      let _ ← Z κ z
      let out ← queryParty (0 : Fin (n + 1)) .pollPendingSpend
      return out.isSome
    (voleACTExecCutSource n control).Tests (actPartyPort n) control A C Zpoll ∧
      (voleACTExecCutTarget cfg n control).Tests (actPartyPort n) control A C Zpoll ∧
      IsPPT encBool (fun κ z => exec (voleACTProtocol cfg n) A C Zpoll κ z) ∧
      ∀ κ z, Game.succProbability
        (voleACTSpendAuthGame cfg n A C z (fun κ z' => Z κ z' *> pure ()) κ) = 0 := by
  intro Zpoll
  have hZp_ppt : Zpoll.IsPPT (actPartyPort n) control :=
    (WordInterface.exec (actPartyPort n) control).isOraclePPTOn_lowerWith_bind hZ.1
      (isOraclePPTOn_constPartyQuery_isSome control
        (lim := fun p : EnvParam × Bool => p.1.replyBound) (by realize_ppt) 0 .pollPendingSpend)
  obtain ⟨B, hB, hZcb⟩ := hZ.2
  let cP := (WordInterface.exec (actPartyPort n) control).requestCost
    (Sum.inr (Sum.inl ((0 : Fin (n + 1)), ACTInput.pollPendingSpend)))
  have hZp_cost : HasPolyRequestCost (actPartyPort n) control Zpoll := by
    refine ⟨fun x => B x + cP, by realize_ppt, fun κ z => ?_⟩
    exact ((hZcb κ z).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := probOracleSpec _)
        (Sum.inr (Sum.inl ((0 : Fin (n + 1)), ACTInput.pollPendingSpend)))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by
          dsimp only [cP]
          omega)
  have hsrc : (voleACTExecCutSource n control).Tests (actPartyPort n) control A C Zpoll :=
    ⟨hZp_ppt, hZp_cost⟩
  refine ⟨hsrc,
    voleACTExecCutTarget_tests_of_source cfg n hnull control hA C hsrc,
    isPPT_real_exec_voleACT_execCut cfg n hnull hmax hctx hstmt hwit hproof hreq hrep
      control hA C hsrc,
    fun κ z => le_antisymm
      (voleACT_spendAuthSoundness_succWithin cfg n A C z
        (fun _ (_ : Unit) _ => True) κ () _ trivial) zero_le⟩

/-! ### 6. PPT-lifted UC realizability separations (Differences #1 and #5) -/

/-- Library theorem (no cited result): `actImmediateIssueEnv` is uniform strict PPT over any
control port `control`. -/
theorem actImmediateIssueEnv_isPPT (n : ℕ) {Q R : Type} (control : WordPort Q R)
    (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) :
    (actImmediateIssueEnv n (AdvQ := Q) (AdvR := R) client ctx amt).IsPPT
      (actPartyPort n) control :=
  (WordInterface.exec (actPartyPort n) control).isOraclePPTOn_lowerWith_bind
    (isOraclePPTOn_constPartyQuery control (lim := EnvParam.replyBound) (by realize_ppt)
      client (.issueReq ctx amt))
    (isOraclePPTOn_constPartyQuery_isSome control
      (lim := fun p : EnvParam × Option (ACTOutput n) => p.1.replyBound) (by realize_ppt)
      0 .pollPendingIssue)

/-- Library theorem (no cited result): `actImmediateIssueEnv` has constant (hence polynomial)
`WordInterface.requestCost` over any control port `control`. -/
theorem actImmediateIssueEnv_hasPolyRequestCost (n : ℕ) {Q R : Type} (control : WordPort Q R)
    (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) :
    HasPolyRequestCost (actPartyPort n) control
      (actImmediateIssueEnv n (AdvQ := Q) (AdvR := R) client ctx amt) := by
  let iE := WordInterface.exec (actPartyPort n) control
  let q1 : Fin (n + 1) × ACTInput := (client, .issueReq ctx amt)
  let q2 : Fin (n + 1) × ACTInput := (0, .pollPendingIssue)
  refine ⟨fun _ => iE.requestCost (.inr (.inl q1)) + iE.requestCost (.inr (.inl q2)),
    ComputableInPolyTime.const _, fun _ _ => ?_⟩
  exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
    (Sum.inr (Sum.inl q1))).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := probOracleSpec _)
      (Sum.inr (Sum.inl q2))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [iE])

/-- Library theorem (no cited result): `actIssueAckEnv` is uniform strict PPT over any control port
`control`. -/
theorem actIssueAckEnv_isPPT (n : ℕ) {Q R : Type} (control : WordPort Q R)
    (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) :
    (actIssueAckEnv n (AdvQ := Q) (AdvR := R) client ctx amt).IsPPT (actPartyPort n) control :=
  isOraclePPTOn_constPartyQuery_isSome control (lim := EnvParam.replyBound) (by realize_ppt)
    client (.issueReq ctx amt)

/-- Library theorem (no cited result): `actIssueAckEnv` has constant (hence polynomial)
`WordInterface.requestCost` over any control port `control`. -/
theorem actIssueAckEnv_hasPolyRequestCost (n : ℕ) {Q R : Type} (control : WordPort Q R)
    (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) :
    HasPolyRequestCost (actPartyPort n) control
      (actIssueAckEnv n (AdvQ := Q) (AdvR := R) client ctx amt) := by
  let iE := WordInterface.exec (actPartyPort n) control
  let q1 : Fin (n + 1) × ACTInput := (client, .issueReq ctx amt)
  refine ⟨fun _ => iE.requestCost (.inr (.inl q1)), ComputableInPolyTime.const _, fun _ _ => ?_⟩
  exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
    (Sum.inr (Sum.inl q1))).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp [iE])

private theorem voleACT_init_issueReq_support {cfg : VOLEACTConfig} {n κ b : ℕ}
    {C : Finset (Fin (n + 1))} {client : Fin (n + 1)} (ctx : List Bool) (amt : ℕ)
    {sP : VOLEACTState n} {sN : NIZKState n}
    (hsec : sP.secParam = κ) (hci : sP.clientIssues = []) (hii : sP.issuerIssues = [])
    {y : Option (ACTOutput n) × (VOLEACTState n × NIZKState n)}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (voleACTProtocol cfg n κ C)).handle
        (.inl (client, .issueReq ctx amt))).run (sP, sN)))) :
    (y.1 = none ∨ y.1 = some (.issueId 0)) ∧ y.2.1.issuerIssues = [] := by
  by_cases hcC : client ∈ C
  · have hhd : ((corruptRouter C (voleACTProtocol cfg n κ C)).handle
        (.inl (client, .issueReq ctx amt))).run (sP, sN) = pure (none, (sP, sN)) := by
      simp only [corruptRouter, hcC, ↓reduceIte]
      rfl
    cases WordInterface.eq_of_mem_lowerWith_pure (hhd ▸ hy)
    exact ⟨Or.inl rfl, hii⟩
  let P := corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
    cfg.witBound cfg.proofBound).toProtocol κ C)
  let sN0 : P.State := sN
  let f : (Option (ACTOutput n) × VOLEACTState n) × P.State →
      Option (ACTOutput n) × VOLEACTState n × NIZKState n := fun p => (p.1.1, (p.1.2, p.2))
  have hhd : ((corruptRouter C (voleACTProtocol cfg n κ C)).handle
      (.inl (client, .issueReq ctx amt))).run (sP, sN) =
      f <$> P.runFrom (liftParty (if sP.secParam = κ then
        (voleACTOnInput cfg client (.issueReq ctx amt)).run sP else pure (none, sP))) sN0 := by
    simp only [corruptRouter, hcC, ↓reduceIte]
    rfl
  rw [hhd] at hy
  have hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (f <$> P.runFrom (liftParty (if sP.secParam = κ then
        (voleACTOnInput cfg client (.issueReq ctx amt)).run sP else pure (none, sP))) sN0)) := hy
  rw [ProbOracleComp.lowerWith_map] at hy'
  obtain ⟨⟨⟨r, sP'⟩, sN'⟩, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
  simp only [hsec, ↓reduceIte, voleACTOnInput, StateT.run] at hz
  split_ifs at hz
  · rw [liftParty_pure, Machine.runFrom_pure] at hz
    cases WordInterface.eq_of_mem_lowerWith_pure hz
    exact ⟨Or.inl rfl, hii⟩
  · simp only [liftParty_bind, liftParty_pure, Machine.runFrom_bind, Machine.runFrom_pure] at hz
    obtain ⟨_, _, hz⟩ := WordInterface.mem_lowerWith_bind_iff.mp hz
    obtain ⟨_, _, hz⟩ := WordInterface.mem_lowerWith_bind_iff.mp hz
    obtain ⟨⟨out, _⟩, _, hz⟩ := WordInterface.mem_lowerWith_bind_iff.mp hz
    have heq := WordInterface.eq_of_mem_lowerWith_pure hz
    rcases out with _ | (_ | _ | _ | _) <;>
      simp only [Prod.mk.injEq] at heq <;>
      rcases heq with ⟨⟨rfl, rfl⟩, _⟩ <;>
      simp [f, hci, hii]
  · rw [liftParty_pure, Machine.runFrom_pure] at hz
    cases WordInterface.eq_of_mem_lowerWith_pure hz
    exact ⟨Or.inl rfl, hii⟩

private theorem protocolCap_constAdv_issue (cfg : VOLEACTConfig) {n : ℕ} {Q R : Type}
    (control : WordPort Q R) (C : Finset (Fin (n + 1))) (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) (poll : Bool) :
    ProtocolCap (actPartyPort n) (actFullNetPort n) (voleACTProtocol cfg n)
      (pureStatelessAdv n fun _ : Q => control.replyDecoder.decode []) C
      (if poll then actImmediateIssueEnv n client ctx amt
        else actIssueAckEnv n client ctx amt) := by
  let L := max ((actPartyPort n).reply none).length
    ((actPartyPort n).reply (some (.issueId 0))).length
  have hnone : ((actPartyPort n).reply none).length ≤ L := le_max_left _ _
  have hzero : ((actPartyPort n).reply (some (.issueId 0))).length ≤ L := le_max_right _ _
  refine ⟨fun _ => L, ComputableInPolyTime.const L, fun e State oracle sO s0 hs0 => ?_⟩
  rcases s0 with ⟨sP0, sN0⟩
  have hsP0 : sP0.secParam = e.secParam ∧ sP0.clientIssues = [] ∧ sP0.issuerIssues = [] := by
    let Finit : ProbComp (NIZKState n) :=
      ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
        cfg.proofBound).toProtocol e.secParam C).init
    have h0 : ((sP0, sN0) : VOLEACTState n × NIZKState n) ∈
        (ProbComp.eval (do
          let a ← Finit
          let b ← voleACTInit cfg n e.secParam C
          pure (b, a))).support := hs0
    supp_cases h0 with ⟨_, _, sP, hsP, heq⟩
    cases heq
    dsimp only [voleACTInit] at hsP
    supp_cases hsP with ⟨_, _, hbr⟩
    split_ifs at hbr <;> supp_cases hbr <;> exact ⟨rfl, rfl, rfl⟩
  let m := corruptRouter C (voleACTProtocol cfg n e.secParam C)
  have hstep1 : ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
      ((m.handle (.inl (client, .issueReq ctx amt))).run (sP0, sN0))),
      ((actPartyPort n).reply y.1).length ≤ L ∧ y.2.1.issuerIssues = [] := fun y hy => by
    obtain ⟨hr, hi⟩ := voleACT_init_issueReq_support ctx amt hsP0.1 hsP0.2.1 hsP0.2.2 hy
    exact ⟨hr.elim (fun h => h ▸ hnone) (fun h => h ▸ hzero), hi⟩
  cases poll <;>
    simp only [Bool.false_eq_true, ↓reduceIte, absorbAdversary, Machine.link, actIssueAckEnv,
      actImmediateIssueEnv, queryParty, pureStatelessAdv, liftAdversary, Machine.liftRight,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, ProbOracleComp.sample_pure,
      StateT.run, map_bind, map_pure, pure_bind]
  · exact .query (fun ⟨y, _⟩ hy => (hstep1 y (ProbOracleComp.mem_support_of_mem oracle hy)).1)
      (fun ⟨y, sO'⟩ _ => RepliesFitOn.pure (m := m) y.1.isSome y.2 sO')
  · refine .query (fun ⟨y, _⟩ hy => (hstep1 y (ProbOracleComp.mem_support_of_mem oracle hy)).1)
      (fun ⟨⟨_, sP1, sN1⟩, sO'⟩ hy => ?_)
    have hii1 : sP1.issuerIssues = [] :=
      (hstep1 _ (ProbOracleComp.mem_support_of_mem oracle hy)).2
    have hpoll : (m.handle (.inl (0, .pollPendingIssue))).run (sP1, sN1) =
        pure (none, (sP1, sN1)) := by
      let P := corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
        cfg.witBound cfg.proofBound).toProtocol e.secParam C)
      by_cases h0C : (0 : Fin (n + 1)) ∈ C
      · simp only [m, corruptRouter, h0C, ↓reduceIte]
        rfl
      · simp only [m, corruptRouter, h0C, ↓reduceIte]
        have hnp : sP1.nextPendingIssue = none := by simp [VOLEACTState.nextPendingIssue, hii1]
        change (fun p : (Option (ACTOutput n) × VOLEACTState n) × P.State => (p.1.1, (p.1.2, p.2)))
          <$> P.runFrom (liftParty (if sP1.secParam = e.secParam then
            pure (sP1.nextPendingIssue, sP1) else pure (none, sP1))) sN1 = _
        rw [hnp, ite_self]
        rfl
    refine .query (fun ⟨y2, _⟩ hy2 => ?_)
      (fun ⟨y2, sO''⟩ _ => RepliesFitOn.pure (m := m) y2.1.isSome y2.2 sO'')
    have hm2 := ProbOracleComp.mem_support_of_mem oracle hy2
    rw [hpoll] at hm2
    exact WordInterface.eq_of_mem_lowerWith_pure hm2 ▸ hnone

/-- Library theorem (no cited result): for every control port `control`, there is a single
`voleACTExecCutSource`-eligible adversary (witnessed by a stateless constant-reply adversary)
against which both `actImmediateIssueEnv` and `actIssueAckEnv` are admitted by
`(voleACTExecCutSource n control).andTester (ExecCap ...)` for every configuration `cfg`,
corruption set `C`, party `client` (including `client = 0` and `client ∈ C`), context `ctx`, and
amount `amt`, with **no** computability or PPT hypotheses on `cfg`. -/
theorem exists_eligible_execCap_actIssueEnv (n : ℕ) {Q R : Type} (control : WordPort Q R) :
    ∃ A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R,
      (voleACTExecCutSource n control).Eligible control A ∧
      ∀ (cfg : VOLEACTConfig) (C : Finset (Fin (n + 1))) (client : Fin (n + 1))
        (ctx : List Bool) (amt : ℕ),
          let p := (voleACTExecCutSource n control).andTester
            (ExecCap (actPartyPort n) (actFullNetPort n) control (voleACTProtocol cfg n))
          p.Tests (actPartyPort n) control A C (actImmediateIssueEnv n client ctx amt) ∧
            p.Tests (actPartyPort n) control A C (actIssueAckEnv n client ctx amt) := by
  obtain ⟨hAppt, hAcost⟩ := constAdv_eligible n control
  refine ⟨_, ⟨hAppt, hAcost⟩, fun cfg C client ctx amt => ?_⟩
  have h1 := actImmediateIssueEnv_hasPolyRequestCost n control client ctx amt
  have h2 := actIssueAckEnv_hasPolyRequestCost n control client ctx amt
  exact ⟨⟨actImmediateIssueEnv_isPPT n control client ctx amt, h1,
      (hAppt.liftAdversary (party := actPartyPort n)).replyCapOn_of_cost C _ h1,
      protocolCap_constAdv_issue cfg control C client ctx amt true⟩,
    ⟨actIssueAckEnv_isPPT n control client ctx amt, h2,
      (hAppt.liftAdversary (party := actPartyPort n)).replyCapOn_of_cost C _ h2,
      protocolCap_constAdv_issue cfg control C client ctx amt false⟩⟩

/-- Library theorem (no cited result): Difference #1 `¬ EmulatesOn` separation from the intersected
source profile `(voleACTExecCutSource n control).andTester (ExecCap ...)` to any target profile `t`,
with **no** computability or PPT hypotheses on `cfg`. Subsumes `¬ EmulatesOn` from
`voleACTExecCutSource`, `voleACTExecCutTarget`, and `Profile.all` (as well as `¬ BoundedEmulation`)
via `EmulatesOn.mono`. -/
theorem not_emulatesOn_voleACT_fact_execCut_immediateIssue (cfg : VOLEACTConfig) {n : ℕ}
    {Q R : Type} (control : WordPort Q R)
    (t : Profile (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R)
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ} (hamt₁ : 1 ≤ amt)
    (hfreq : ∃ᶠ κ in Filter.atTop, ctx.length ≤ cfg.ctxBound κ ∧ amt < cfg.maxCredit κ) :
    ¬ EmulatesOn (actPartyPort n) control
      ((voleACTExecCutSource n control).andTester
        (ExecCap (actPartyPort n) (actFullNetPort n) control (voleACTProtocol cfg n))) t
      (voleACTProtocol cfg n) (fact n cfg.maxCredit cfg.ctxBound).toProtocol := fun hem => by
  obtain ⟨A, hA, hT⟩ := exists_eligible_execCap_actIssueEnv n control
  obtain ⟨S, w⟩ := hem A hA
  exact not_close_of_freq_adv_eq_one (hfreq.mono fun _ ⟨hctx, hamt₂⟩ =>
    advantage_voleACT_vs_fact_immediateIssue_eq_one cfg A S C h0C hc0 hcC hctx hamt₁ hamt₂ [])
    (w.close C _ (hT cfg C client ctx amt).1)

/-- Library theorem (no cited result): Difference #1 concrete `RuntimeBudget` separation: for every
polynomially bounded reply-cap floor `minCap`, there is a polynomial `RuntimeBudget` schedule
ruling out `ConcreteEmulates` on `ConcreteProfile.ofRuntime` of `voleACTExecCutSource` at every
admissible `κ` with error `ε κ (budget κ) < 1`. -/
theorem exists_runtimeBudget_not_concreteEmulates_immediateIssue (cfg : VOLEACTConfig) {n : ℕ}
    {Q R : Type} {Res : Type*} (control : WordPort Q R)
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    (ctx : List Bool) {amt : ℕ} (hamt₁ : 1 ≤ amt)
    (minCap : ℕ → ℕ) (hmin : PolynomiallyBounded minCap) :
    ∃ budget : ℕ → RuntimeBudget,
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, minCap κ ≤ (budget κ).replyCap) ∧
      ∀ κ, ctx.length ≤ cfg.ctxBound κ ∧ amt < cfg.maxCredit κ →
        ∀ (t : ConcreteProfile (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R Res)
          (Φ : ℕ → RuntimeBudget → Res) (ε : ℕ → RuntimeBudget → ℝ≥0),
          ε κ (budget κ) < 1 →
          ¬ ConcreteEmulates
            (ConcreteProfile.ofRuntime (actPartyPort n) control
              (voleACTExecCutSource n control) minCap)
            t (voleACTProtocol cfg n) (fact n cfg.maxCredit cfg.ctxBound).toProtocol Φ ε :=
  exists_runtimeBudget_not_concreteEmulates_of_adv cfg control C
    (actImmediateIssueEnv_isPPT n control client ctx amt)
    (actImmediateIssueEnv_hasPolyRequestCost n control client ctx amt) minCap hmin _
    fun _ ⟨hctx, hamt₂⟩ A S =>
      advantage_voleACT_vs_fact_immediateIssue_eq_one cfg A S C h0C hc0 hcC hctx hamt₁ hamt₂ []

/-- Library theorem (no cited result): Difference #5 `¬ EmulatesOn` separation from the intersected
source profile `(voleACTExecCutSource n control).andTester (ExecCap ...)` to any target profile `t`
(holds even when `0 ∈ C`), with **no** computability or PPT hypotheses on `cfg`. Subsumes
`¬ EmulatesOn` from `voleACTExecCutSource`, `voleACTExecCutTarget`, and `Profile.all` (as well as
`¬ BoundedEmulation`) via `EmulatesOn.mono`. -/
theorem not_emulatesOn_voleACT_fact_execCut_stmtBound (cfg : VOLEACTConfig) {n : ℕ}
    {Q R : Type} (control : WordPort Q R)
    (t : Profile (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R)
    (C : Finset (Fin (n + 1))) {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ} (hamt₁ : 1 ≤ amt)
    (hfreq : ∃ᶠ κ in Filter.atTop,
      ctx.length ≤ cfg.ctxBound κ ∧ amt < cfg.maxCredit κ ∧
        ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
          ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
            ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
              cfg.stmtBound κ < (encActNIZKStmt (ck,
                .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r, amt⟩)).length) :
    ¬ EmulatesOn (actPartyPort n) control
      ((voleACTExecCutSource n control).andTester
        (ExecCap (actPartyPort n) (actFullNetPort n) control (voleACTProtocol cfg n))) t
      (voleACTProtocol cfg n) (fact n cfg.maxCredit cfg.ctxBound).toProtocol := fun hem => by
  obtain ⟨A, hA, hT⟩ := exists_eligible_execCap_actIssueEnv n control
  obtain ⟨S, w⟩ := hem A hA
  exact not_close_of_freq_adv_eq_one (hfreq.mono fun _ ⟨hctx, hamt₂, hsb⟩ =>
    advantage_voleACT_vs_fact_stmtBound_eq_one cfg A S C hc0 hcC hctx hamt₁ hamt₂ hsb [])
    (w.close C _ (hT cfg C client ctx amt).2)

/-- Library theorem (no cited result): Difference #5 concrete `RuntimeBudget` separation (holds even
when `0 ∈ C`): for every polynomially bounded `minCap`, a polynomial `RuntimeBudget` schedule rules
out `ConcreteEmulates` on `ConcreteProfile.ofRuntime` of `voleACTExecCutSource` at every `κ` where
`(ctx, amt)` is `fact`-admissible yet exceeds `cfg.stmtBound κ`, for every error `< 1`. -/
theorem exists_runtimeBudget_not_concreteEmulates_stmtBound (cfg : VOLEACTConfig) {n : ℕ}
    {Q R : Type} {Res : Type*} (control : WordPort Q R)
    (C : Finset (Fin (n + 1))) {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    (ctx : List Bool) {amt : ℕ} (hamt₁ : 1 ≤ amt)
    (minCap : ℕ → ℕ) (hmin : PolynomiallyBounded minCap) :
    ∃ budget : ℕ → RuntimeBudget,
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, minCap κ ≤ (budget κ).replyCap) ∧
      ∀ κ, (ctx.length ≤ cfg.ctxBound κ ∧ amt < cfg.maxCredit κ ∧
          ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
            ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
              ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
                cfg.stmtBound κ < (encActNIZKStmt (ck,
                  .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r, amt⟩)).length) →
        ∀ (t : ConcreteProfile (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Q R Res)
          (Φ : ℕ → RuntimeBudget → Res) (ε : ℕ → RuntimeBudget → ℝ≥0),
          ε κ (budget κ) < 1 →
          ¬ ConcreteEmulates
            (ConcreteProfile.ofRuntime (actPartyPort n) control
              (voleACTExecCutSource n control) minCap)
            t (voleACTProtocol cfg n) (fact n cfg.maxCredit cfg.ctxBound).toProtocol Φ ε :=
  exists_runtimeBudget_not_concreteEmulates_of_adv cfg control C
    (actIssueAckEnv_isPPT n control client ctx amt)
    (actIssueAckEnv_hasPolyRequestCost n control client ctx amt) minCap hmin _
    fun _ ⟨hctx, hamt₂, hsb⟩ A S =>
      advantage_voleACT_vs_fact_stmtBound_eq_one cfg A S C hc0 hcC hctx hamt₁ hamt₂ hsb []

/-! ### 7. `#10521` `ProtocolCap` poll-doubling separation on `fact` -/

private theorem eventually_envCap_lt_two_pow {cap : EnvParam → ℕ}
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    ∀ᶠ κ : ℕ in Filter.atTop, cap ⟨κ, 0, []⟩ < 2 ^ κ := by
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  filter_upwards [Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d
    (by norm_num : (1 : ℝ) < 2)] with κ hκR
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  have hlt : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR
  exact lt_of_le_of_lt hle hlt

private theorem repliesFitOn_query_pure_inv {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 s1 : m.State} {r : E q} {s : State}
    (h : RepliesFitOn m iI iE b L oracle (ProbOracleComp.query q >>= cont) s0 s)
    (heq : (m.handle q).run s0 = pure (r, s1)) :
    (iE.reply q r).length ≤ L ∧ RepliesFitOn m iI iE b L oracle (cont r) s1 s := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at h
  cases h with
  | pure _ _ _ => cases hp
  | coin _ => cases hp
  | query fits next =>
    cases hp
    have hmem : ((r, s1), s) ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support := by
      rw [heq, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    exact ⟨fits _ hmem, next _ hmem⟩

private theorem lowerWith_iterate_eq {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (b k : ℕ) (step : α → ProbOracleComp E α) (x : α) :
    ProbOracleComp.lowerWith I b (OracleComp.iterate k step x) =
      OracleComp.iterate k (fun y => ProbOracleComp.lowerWith I b (step y)) x := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_iterate]

private def factPollIssueCount {n : ℕ} (r : RoutedNetR (ACTOutput n) (ACTBackR n)) : ℕ :=
  match r with
  | .inr (.snapshot issues _) => issues.length
  | _ => 0

/-- Library definition (no cited definition): stateless `PUnit` simulator on `actIdealNetPort n`
that submits one corrupt `.issueReq [] 1` as `client`, then for `κ` rounds polls `fact`'s backdoor
and submits `issues.length` more `.issueReq [] 1` requests (doubling the open queue to `2 ^ κ`), and
finally polls once more (`#10521` `ProtocolCap` witness). -/
@[expose] def factPollDoublingSim (n : ℕ) (client : Fin (n + 1)) :
    ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) Unit Unit :=
  fun κ _ =>
    let issueOnce : ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n))) Unit :=
      queryNet (Sum.inl (client, .issueReq [] 1)) >>= fun _ => pure ()
    let round : Unit → ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n))) Unit := fun _ => do
      let r ← queryNet (Sum.inr .poll)
      let cnt := match r with
        | .inr (.snapshot issues _) => issues.length
        | _ => 0
      OracleComp.iterate cnt (fun _ => issueOnce) ()
    { State := PUnit
      init := pure PUnit.unit
      handle := fun _ => StateT.lift do
        issueOnce
        OracleComp.iterate κ round ()
        let _ ← queryNet (Sum.inr .poll)
        return () }

private theorem factPollDoublingSim_round_ppt (n : ℕ) (client : Fin (n + 1)) :
    let net := actIdealNetPort n
    let issueOnce := queryNet (NetQ := RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (NetR := RoutedNetR (ACTOutput n) (ACTBackR n)) (Sum.inl (client, .issueReq [] 1)) >>=
      fun _ => pure ()
    IsOraclePPTOn (encProd encUnary net.reply) encUnit fun p =>
      ProbOracleComp.lowerWith (WordInterface.net net) p.1
        (OracleComp.iterate (factPollIssueCount p.2) (fun _ => issueOnce) ()) := by
  intro net issueOnce
  have hcntR : ComputableInPolyTime (factPollIssueCount (n := n)) net.reply encUnary := by
    have _ : ComputableInPolyTime (actBackREquiv n) (actBackPort n).reply
        (encSum (encProd (encList (encACTIssueView n)) (encList encACTSpendView)) encUnit) :=
      .of_eq fun _ => rfl
    refine (by realize_ppt [net, actIdealNetPort, WordPort.sum] :
      ComputableInPolyTime (fun r : RoutedNetR (ACTOutput n) (ACTBackR n) =>
        Sum.elim (fun _ => 0) (fun b => Sum.elim (fun p => p.1.length) (fun _ => 0)
          (actBackREquiv n b)) r) net.reply encUnary).of_enc_eq fun r => ?_
    rcases r with _ | (_ | _) <;> rfl
  let ER := encProd encUnary net.reply
  have hstep : IsOraclePPTOn (encProd ER encUnit) encUnit fun q =>
      ProbOracleComp.lowerWith (WordInterface.net net) q.1.1 issueOnce :=
    net.lowerWith_bind (net.isOraclePPTOn_netCall (ComputableInPolyTime.const _)
      (by realize_ppt [ER])) (net.lowerWith_pure (ComputableInPolyTime.const ()))
  exact (IsOraclePPTOn.iterateWith_of_bounded_growth (input := ER) (stateEncoding := encUnit)
    (step := fun p _ => ProbOracleComp.lowerWith (WordInterface.net net) p.1 issueOnce)
    (hcntR.comp (.snd encUnary net.reply)) (ComputableInPolyTime.const ()) hstep
    (PolyBounded.const 0) (fun _ _ _ _ => by simp [encUnit_apply])).of_eq fun p =>
    (lowerWith_iterate_eq (WordInterface.net net) p.1 _ _ ()).symm

private theorem factPollDoublingSim_isPPT (n : ℕ) (client : Fin (n + 1)) :
    (factPollDoublingSim n client).IsPPT (actIdealNetPort n)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) := by
  let net := actIdealNetPort n
  let unitPort := WordPort.ofDecoder Decoder.unit Decoder.unit
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam (n + 1)) (encFinite Unit) encBits
  let issueOnce := queryNet (NetQ := RoutedNetQ (n + 1) ACTInput ACTBackQ)
    (NetR := RoutedNetR (ACTOutput n) (ACTBackR n)) (Sum.inl (client, .issueReq [] 1)) >>=
    fun _ => pure ()
  let round : Unit → ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n))) Unit := fun _ =>
    queryNet (Sum.inr ACTBackQ.poll) >>= fun r =>
      OracleComp.iterate (factPollIssueCount r) (fun _ => issueOnce) ()
  have hRound : IsOraclePPTOn (encProd EArg encUnit) encUnit fun ⟨a, _⟩ =>
      ProbOracleComp.lowerWith iN a.1.replyBound (round ()) :=
    net.lowerWith_bind
      (net.isOraclePPTOn_netCall (ComputableInPolyTime.const (Sum.inr ACTBackQ.poll))
        (by realize_ppt [EArg, encHandlerCall]))
      ((factPollDoublingSim_round_ppt n client).preprocess
        (input := encProd (encProd EArg encUnit) net.reply)
        (prepare := fun ⟨⟨a, _⟩, r⟩ => (a.1.replyBound, r))
        (by realize_ppt [EArg, encHandlerCall]))
  have hOuter := (IsOraclePPTOn.iterateWith_of_bounded_growth (input := EArg)
    (stateEncoding := encUnit)
    (step := fun a _ => ProbOracleComp.lowerWith iN a.1.replyBound (round ()))
    (by realize_ppt [EArg, encHandlerCall] : ComputableInPolyTime (fun a => a.1.secParam)
      EArg encUnary)
    (ComputableInPolyTime.const ()) hRound (PolyBounded.const 0)
    (fun _ _ _ _ => by simp [encUnit_apply])).of_eq fun a =>
    (lowerWith_iterate_eq iN a.1.replyBound _ _ ()).symm
  have hCall (q : RoutedNetQ (n + 1) ACTInput ACTBackQ) : IsOraclePPTOn EArg encUnit fun a =>
      ProbOracleComp.lowerWith iN a.1.replyBound (queryNet q >>= fun _ => pure ()) :=
    net.lowerWith_bind (net.isOraclePPTOn_netCall (ComputableInPolyTime.const q)
      (by realize_ppt [EArg, encHandlerCall])) (net.lowerWith_pure (ComputableInPolyTime.const ()))
  have hTail : IsOraclePPTOn EArg encUnit fun a =>
      ProbOracleComp.lowerWith iN a.1.replyBound (OracleComp.iterate a.1.secParam round () >>=
        fun _ => queryNet (Sum.inr ACTBackQ.poll) >>= fun _ => pure ()) :=
    net.lowerWith_bind hOuter ((hCall (Sum.inr ACTBackQ.poll)).preprocess (.fst EArg encUnit))
  have hBody : IsOraclePPTOn EArg encUnit fun a =>
      ProbOracleComp.lowerWith iN a.1.replyBound (issueOnce >>= fun _ =>
        OracleComp.iterate a.1.secParam round () >>= fun _ =>
          queryNet (Sum.inr ACTBackQ.poll) >>= fun _ => pure ()) :=
    net.lowerWith_bind (hCall (Sum.inl (client, .issueReq [] 1)))
      (hTail.preprocess (.fst EArg encUnit))
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam (n + 1)) (encOut := encBits)
      []).isPPTOn
    handle := (hBody.map (ComputableInPolyTime.const (unitPort.reply (), []))).of_eq
      fun ⟨_, ⟨_, _⟩, _⟩ => by
        dsimp only [wordHandle, factPollDoublingSim, punitWordCodec, StateT.run, StateT.lift,
          WordInterface.net, factPollIssueCount, round, issueOnce]
        simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, map_bind,
          map_pure, bind_assoc, pure_bind]
        rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hm => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hm
      exact Nat.le_refl 0 }⟩

private def factPendingState {n : ℕ} (κ : ℕ) (C : Finset (Fin (n + 1))) (client : Fin (n + 1))
    (m : ℕ) : ACTState n :=
  { secParam := κ, corrupt := C,
    issueReqs := List.replicate m { phase := .pending [] 1, client := client } }

private theorem factPendingState_openIssueViews_length {n : ℕ} (κ : ℕ) (C : Finset (Fin (n + 1)))
    (client : Fin (n + 1)) (m : ℕ) :
    (factPendingState κ C client m).openIssueViews.length = m := by
  dsimp only [factPendingState, ACTState.openIssueViews]
  generalize (0 : ℕ) = start
  induction m generalizing start with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih (start + 1)]

private theorem repliesFitOn_fact_issueIter {n κ L : ℕ} {maxCredit ctxBound : ℕ → ℕ}
    {C : Finset (Fin (n + 1))} {client : Fin (n + 1)}
    (hc0 : client ≠ 0) (hcC : client ∈ C) (hmax : 2 ≤ maxCredit κ)
    (t m : ℕ) {α : Type}
    (cont : Unit → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) α)
    (hfit : RepliesFitOn (corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (actPartyPort n) (actIdealNetPort n)) 0 L
      (fun q => q.1.elim)
      (OracleComp.iterate t (fun _ =>
        ProbOracleComp.query (Sum.inr (Sum.inl (client, ACTInput.issueReq [] 1))) >>=
          fun _ => pure ()) () >>= cont)
      (factPendingState κ C client m) PUnit.unit) :
    RepliesFitOn (corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (actPartyPort n) (actIdealNetPort n)) 0 L
      (fun q => q.1.elim) (cont ()) (factPendingState κ C client (m + t)) PUnit.unit := by
  induction t generalizing cont with
  | zero => simpa only [OracleComp.iterate_zero, pure_bind, Nat.add_zero] using hfit
  | succ t ih =>
    rw [OracleComp.iterate_succ, bind_assoc] at hfit
    have h1 := ih (fun _ => (ProbOracleComp.query
      (Sum.inr (Sum.inl (client, ACTInput.issueReq [] 1))) >>= fun _ => pure ()) >>= cont) hfit
    simp only [bind_assoc, pure_bind] at h1
    have hstep : ((corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C)).handle
        (Sum.inr (Sum.inl (client, .issueReq [] 1)))).run (factPendingState κ C client (m + t)) =
        pure (Sum.inl (some (.issueId (m + t))), factPendingState κ C client (m + (t + 1))) := by
      have h12 : 1 < maxCredit κ := by omega
      simp only [corruptRouter, routeNet, hcC, ↓reduceIte, StateT.run_map,
        IdealFunctionality.toProtocol, fact, factOnInput, factPendingState, hc0]
      dsimp only [StateT.run]
      simp [h12, ← Nat.add_assoc, List.replicate_succ']
    exact (repliesFitOn_query_pure_inv h1 hstep).2

private theorem repliesFitOn_fact_doubleIter {n κ L : ℕ} {maxCredit ctxBound : ℕ → ℕ}
    {C : Finset (Fin (n + 1))} {client : Fin (n + 1)}
    (hc0 : client ≠ 0) (hcC : client ∈ C) (hmax : 2 ≤ maxCredit κ)
    (k : ℕ) {α : Type}
    (cont : Unit → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) α)
    (hfit : RepliesFitOn (corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (actPartyPort n) (actIdealNetPort n)) 0 L
      (fun q => q.1.elim)
      (OracleComp.iterate k (fun _ =>
        ProbOracleComp.query (Sum.inr (Sum.inr ACTBackQ.poll)) >>= fun r =>
          OracleComp.iterate (factPollIssueCount r) (fun _ =>
            ProbOracleComp.query (Sum.inr (Sum.inl (client, ACTInput.issueReq [] 1))) >>=
              fun _ => pure ()) ()) () >>= cont)
      (factPendingState κ C client 1) PUnit.unit) :
    RepliesFitOn (corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (actPartyPort n) (actIdealNetPort n)) 0 L
      (fun q => q.1.elim) (cont ()) (factPendingState κ C client (2 ^ k)) PUnit.unit := by
  induction k generalizing cont with
  | zero => simpa only [OracleComp.iterate_zero, pure_bind, pow_zero] using hfit
  | succ k ih =>
    rw [OracleComp.iterate_succ, bind_assoc] at hfit
    have h1 := ih _ hfit
    rw [bind_assoc] at h1
    let s := factPendingState κ C client (2 ^ k)
    have h2 := (repliesFitOn_query_pure_inv h1
      (r := Sum.inr (.snapshot s.openIssueViews s.openSpendViews)) (s1 := s) rfl).2
    dsimp only [factPollIssueCount] at h2
    rw [factPendingState_openIssueViews_length] at h2
    simpa only [← mul_two, ← pow_succ] using
      repliesFitOn_fact_issueIter hc0 hcC hmax (2 ^ k) (2 ^ k) cont h2

private theorem not_protocolCap_factPollDoublingSim {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (C : Finset (Fin (n + 1))) {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∈ C)
    (hmax : ∃ᶠ κ in Filter.atTop, 2 ≤ maxCredit κ) :
    ¬ ProtocolCap (actPartyPort n) (actBackPort n) (fact n maxCredit ctxBound).toProtocol
      (factPollDoublingSim n client) C (fun _ _ => queryAdv () >>= fun _ => pure true) := by
  rintro ⟨cap, hcap, hreach⟩
  obtain ⟨κ, hmaxκ, hlt⟩ := (hmax.and_eventually (eventually_envCap_lt_two_pow hcap)).exists
  have hfit := hreach ⟨κ, 0, []⟩ PUnit (fun q => q.1.elim) .unit (factPendingState κ C client 0)
    (by
      change ({ secParam := κ, corrupt := C } : ACTState n) ∈
        (ProbComp.eval (pure ({ secParam := κ, corrupt := C } : ACTState n))).support
      simp)
  let issQ : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Unit :=
    ProbOracleComp.query (Sum.inr (Sum.inl (client, ACTInput.issueReq [] 1))) >>= fun _ => pure ()
  have hlr : ∀ (k : ℕ) (st : Unit → ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n))) Unit) (u : Unit),
      Machine.liftRightProgram (L := partySpec (n + 1) ACTInput (ACTOutput n))
        (OracleComp.iterate k st u) =
        OracleComp.iterate k (fun v => Machine.liftRightProgram
          (partySpec (n + 1) ACTInput (ACTOutput n)) (st v)) u := fun _ _ _ => by
    simp only [Machine.liftRightProgram, OracleComp.interpret_iterate]
  let rest : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool :=
    OracleComp.iterate κ (fun _ =>
      ProbOracleComp.query (Sum.inr (Sum.inr ACTBackQ.poll)) >>= fun r =>
        OracleComp.iterate (factPollIssueCount r) (fun _ => issQ) ()) () >>= fun _ =>
      ProbOracleComp.query (Sum.inr (Sum.inr ACTBackQ.poll)) >>= fun _ => pure true
  have habs : absorbAdversary C (factPollDoublingSim n client)
        (fun _ _ => queryAdv () >>= fun _ => pure true) κ [] =
      (OracleComp.iterate 1 (fun _ => issQ) () >>= fun _ => rest) := by
    simp only [absorbAdversary, Machine.link, queryAdv, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, liftAdversary, Machine.liftRight,
      factPollDoublingSim, StateT.run, StateT.lift, ProbOracleComp.sample_pure, pure_bind,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.liftRightProgram_pure,
      hlr, queryNet, factPollIssueCount, rest, issQ, OracleComp.iterate_succ,
      OracleComp.iterate_zero, map_bind, map_pure, bind_assoc]
    rfl
  rw [habs] at hfit
  have h1 := repliesFitOn_fact_issueIter hc0 hcC hmaxκ 1 0 (fun _ => rest) hfit
  have h2 := repliesFitOn_fact_doubleIter hc0 hcC hmaxκ κ _ h1
  let sF := factPendingState κ C client (2 ^ κ)
  have hlen := (repliesFitOn_query_pure_inv h2
    (r := Sum.inr (.snapshot sF.openIssueViews sF.openSpendViews)) (s1 := sF) rfl).1
  have hlist := length_le_length_encList (encACTIssueView n) sF.openIssueViews
  rw [factPendingState_openIssueViews_length] at hlist
  enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, actIdealNetPort, WordPort.sum,
    actBackPort, actBackREquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.coe_fn_mk] at hlen

/-- Library theorem (no cited result): `#10521` `ProtocolCap` separation on `fact`. Over
`unitPort := WordPort.ofDecoder Decoder.unit Decoder.unit`, `factPollDoublingSim n client` is
strict PPT and globally `Machine.IsReplyBounded`, and the `1`-query ping environment
`Z := fun _ _ => queryAdv () >>= fun _ => pure true` is strict PPT and `HasPolyRequestCost`, so the
pair is admitted by `(Profile.all (actIdealNetPort n)).withAdversaryCap` (satisfying
`AdversaryCap`), yet fails `ProtocolCap` and is rejected by `factExecCutTarget`. -/
theorem fact_pollDoubling_protocolCap_separation {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (C : Finset (Fin (n + 1))) {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∈ C)
    (hmax : ∃ᶠ κ in Filter.atTop, 2 ≤ maxCredit κ) :
    let unitPort := WordPort.ofDecoder Decoder.unit Decoder.unit
    let S := factPollDoublingSim n client
    let Z : Environment (n + 1) ACTInput (ACTOutput n) Unit Unit :=
      fun _ _ => queryAdv () >>= fun _ => pure true
    let pAdv := (Profile.all (actIdealNetPort n)).withAdversaryCap (actPartyPort n) unitPort
    pAdv.Eligible unitPort S ∧
      Machine.IsReplyBounded S (WordInterface.net (actIdealNetPort n))
        (WordInterface.net unitPort) ∧
      HasPolyRequestCost (actPartyPort n) unitPort Z ∧
      pAdv.Tests (actPartyPort n) unitPort S C Z ∧
      ¬ ProtocolCap (actPartyPort n) (actBackPort n) (fact n maxCredit ctxBound).toProtocol S C Z ∧
      ¬ (factExecCutTarget n maxCredit ctxBound unitPort).Tests (actPartyPort n) unitPort S C Z :=
  by
  intro unitPort S Z pAdv
  have hS := factPollDoublingSim_isPPT n client
  have hRB : Machine.IsReplyBounded S (WordInterface.net (actIdealNetPort n))
      (WordInterface.net unitPort) :=
    ⟨fun _ => (unitPort.reply ()).length, PolyBounded.const _, fun _ _ _ _ _ => le_rfl⟩
  have hZ : Z.IsPPT (actPartyPort n) unitPort := by
    let iE := WordInterface.exec (actPartyPort n) unitPort
    have hq := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
      (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits) (unitPort.query ()))
      (by realize_ppt : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
    refine (hq.map (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true)).of_eq
      fun _ => ?_
    simp only [Z, queryAdv, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inr, Sum.elim_inr, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def]
    rfl
  have hZ_cost : HasPolyRequestCost (actPartyPort n) unitPort Z := by
    let iE := WordInterface.exec (actPartyPort n) unitPort
    refine ⟨fun _ => iE.requestCost (.inr (.inr ())), ComputableInPolyTime.const _, fun _ _ => ?_⟩
    exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
      (Sum.inr (Sum.inr ()))).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [iE])
  have hAcap : AdversaryCap (actPartyPort n) (actIdealNetPort n) unitPort S C Z :=
    ReplyCap.of_global Z C (hRB.liftRight (iL := WordInterface.net (actPartyPort n)))
  have hnp := not_protocolCap_factPollDoublingSim maxCredit ctxBound C hc0 hcC hmax
  exact ⟨⟨hS, trivial⟩, hRB, hZ_cost, ⟨hZ, trivial, hAcap⟩, hnp, fun ht => hnp ht.2.2⟩

end Cslib.Crypto.Protocols.UC.VOLEACT
