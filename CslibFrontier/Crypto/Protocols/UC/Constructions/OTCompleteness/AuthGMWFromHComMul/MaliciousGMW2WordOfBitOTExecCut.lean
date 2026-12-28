/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls

/-!
# Execution-Capped Emulation for Two-Party Malicious GMW over Bit OT

`AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocolOfBitOT wIn wOut C`
directly over 1-out-of-2 bit OT `fot Bool` (including `(fot Bool).embedPair 1 0 _`) into the
uncapped target `maliciousGMWAuthTarget`, which imposes no `Computational.ExecCap` on the
untruncated ideal execution (`#10521`). This module restates the emulation into the existing
`Computational.Profile.execCut` target `maliciousGMWAuthExecCutTarget` (publicly re-exported from
`MaliciousGMW.Realize`) and certifies that both untruncated closed executions have uniform
strict-PPT output laws (`#1212`).

## Where the caps and closeness come from

* **Ideal `ProtocolCap` and `ExecCap`.** At fixed `(wIn, wOut, C)`, every reply of
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` has bounded encoded length
  (`fsfe_circuitFunctionality_isReplyBounded`, with `length_sfePartyPort_reply_le` and
  `length_sfeBackPort_reply_le`), so `Computational.ProtocolCap` holds for every simulator and every
  environment without a request-cost assumption on the simulator. Reused
  `execCap_fsfe_circuitFunctionality_of_cost` (in `MaliciousGMW.Realize`) yields full ideal-side
  `Computational.ExecCap` for every strict-PPT simulator against any environment with a
  polynomial-time computable unary `WordInterface.requestCost` bound.
* **`AdversaryCap`.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment feeding replies back as requests can double their length in each
  round. The source profile `maliciousGMW2WordOfBitOTExecCutSource` therefore restricts environments
  to those whose total `WordInterface.requestCost` on
  `WordInterface.exec (sfePartyPort 2 wIn wOut) control` is bounded by a polynomial-time computable
  (unary-encoded, hence polynomially bounded) function of `(1^κ, z)`. That condition depends only on
  the environment and mentions neither the adversary, simulator, protocol, circuit, nor corruption
  set.
* **Real `ExecCap`.** On the real side, the inner commitment layer `hCom2BitOTWordProtocol` echoes
  queried slot indices and index lists (via `HComOutput.committed` and `HComOutput.openedLin`), so
  `execCap_maliciousGMW2WordProtocolOfBitOT_of_cost` transports the environment's request-cost bound
  through any `AdversaryRequestCostBounded` strict-PPT adversary (via
  `hasPolyRequestCost_absorbAdversary`, without requiring `SteadyAdversaryAdmissible`,
  `Environment.IsPPT`, or a call bound) and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite`.
* **Asymptotic closeness without a separate call bound at `Cset = {1}`.** Unlike
  `maliciousGMW2WordOfBitOTSource`, `maliciousGMW2WordOfBitOTExecCutSource` drops the `Cset = {1}`
  `Environment.PolyBounded` condition on `absorbAdversary Cset A Z`. Under the request-cost bound,
  `hasPolyRequestCost_absorbAdversary` and `exists_polynomiallyBounded_calls_of_requestCost` yield
  a polynomially bounded external-call schedule (`ProbOracleComp.IsQueryBounded`) over the support
  of every strict-PPT auxiliary-input sampler, and coin fixing
  (`exists_isQueryBounded_env_advantage_le`) converts each absorbed run into a deterministic-coin
  program with the same total-call bound (`OracleComp.IsQueryBounded`) without lowering `advantage`.
  This discharges the call bound of `advantage_maliciousGMW2WordOfBitOT_dummy_le` for all four
  static corruption sets, including `Cset = {1}`.
* **Closed strict-PPT output laws.** Both `isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut` and
  `isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut` apply `isPPT_exec_of_reachable` and require
  only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (not `SteadyAdversaryAdmissible` and no
  call bound). On the ideal side, rewriting with `exec_compSim` absorbs `A` into the environment via
  `Environment.IsPPT.absorbAdversary_of_reachable`, so `compSim` itself need not be strict PPT.

The protocol and simulators `maliciousGMW2WordDummySimOfBitOT wIn wOut C` and
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A` are unchanged from
`AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT`, so the pointwise distinguishing advantage bounds
remain `maliciousGMW2WordOfBitOTErr wIn wOut C κ q` (with `authGMW2OfBitOTErr` and no call bound
when `(0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset`, tightening to
`mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ` when
`(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset`; both remain strictly positive, and no exact simulation is
claimed).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, fixed-circuit, single-session,
static-corruption (`Cset ∈ {∅, {0}, {1}, {0, 1}}`), pull-based, uniform strict-PPT word-port UC
model, with no computational hardness assumption. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed. The remaining restrictions are:

* **Synchronous barrier (`_of_syncBarrier`).** `authGMW2WordProtocolOfBitOT` inherits
  `authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` activation (reading both honest parties'
  uncommunicated wire-command lists, skipping corrupted parties, and marking honest ready logs in
  one step) and `Finset.Nonempty`-gated `AGMWNetQ.abort`. The witnesses and emulation theorem carry
  the `_of_syncBarrier` suffix.
* **Hybrid functionality and inline channels (`#1212`).** The only remaining ideal subroutine is
  local (non-global) 1-out-of-2 bit OT `fot Bool` (across nested dynamic-SID sessions, plus the
  party-swapped `(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT; no OT reversal, and no ideal
  commitment, committed-multiplication, authenticated-GMW, or string-OT functionality remains).
  Authenticated channels in `hComHybrid0Word`, `stringOTHybrid`, and `comAndHybridWord` are modelled
  inline, and challenge deliveries in the committed-AND and committed-multiplication layers accept
  adversary-supplied bit lists.
* **Fixed instance (`#5285`).** `(wIn, wOut, C)` is fixed outside `Protocol.IsPPT` and
  `Adversary.IsPPT`, so strict PPT is uniform in `κ` (and `z` for closed executions) rather than
  polynomial in `(wIn, wOut, |C|)` across growing circuit families.
* **Adversaries (`#5293`).** `maliciousGMW2WordOfBitOTExecCutSource` retains
  `SteadyAdversaryAdmissible` from `maliciousGMW2WordOfBitOTSource` so that `compSim` preserves
  `Adversary.IsPPT` for target eligibility (`dummyAdversary` is eligible directly via
  `maliciousGMW2WordOfBitOTSource_eligible_dummy`). The standalone real-side execution cap and both
  closed output-law theorems drop steadiness and require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`.
* **Environments (`#10521`).** The unary `WordInterface.requestCost` bound holds over every sequence
  of oracle replies, not only reachable ones, excluding reply-feedback strict-PPT environments
  admitted by `maliciousGMW2WordOfBitOTSource`. Conversely, at `Cset = {1}`, replacing the
  `z`-independent `Environment.PolyBounded` clause admits strict-PPT environments whose query or
  private-coin count scales polynomially with `z.length`.
* **Auxiliary input and noncomputable ports.** `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice.
  `maliciousGMW2WordOfBitOTExecCutSource` is `noncomputable` (inheriting from
  `maliciousGMW2WordOfBitOTRealNetPort`); `maliciousGMW2WordProtocolOfBitOT` and
  `maliciousGMW2WordDummySimOfBitOT` remain unchanged from
  `AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTExecCutSource`:
  `maliciousGMW2WordOfBitOTSource` with its tester replaced by a simulator-, adversary-, protocol-,
  circuit-, and corruption-set-independent polynomial-time computable unary
  `WordInterface.requestCost` bound on the environment (pairing with
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutTarget` from `MaliciousGMW.Realize`).

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMW2WordProtocolOfBitOT_of_cost`: real-side execution
  cap requiring only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (reusing
  `Cslib.Crypto.Protocols.UC.execCap_fsfe_circuitFunctionality_of_cost` from `MaliciousGMW.Realize`
  on the ideal side).
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier`:
  witnesses and emulation into `maliciousGMWAuthExecCutTarget` directly over `fot Bool`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut`: uniform closed
  strict-PPT output laws of the untruncated ideal and real executions, requiring only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on the adversary.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7 (pp. 1043–1044, 1056): ideal SFE and 1-out-of-2 oblivious transfer specifications.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): `maliciousGMW2WordOfBitOTSource wIn wOut control` with
its tester replaced by a uniform polynomial-time computable unary-encoded (hence polynomially
bounded) bound on the environment's total `WordInterface.requestCost` over
`WordInterface.exec (sfePartyPort 2 wIn wOut) control`, whatever replies it receives (`#10521`,
`#5293`). The tester mentions neither the adversary, simulator, protocol, circuit, nor corruption
set, and drops the `Cset = {1}` `Environment.PolyBounded` clause of
`maliciousGMW2WordOfBitOTSource`. -/
@[expose] noncomputable def maliciousGMW2WordOfBitOTExecCutSource (wIn wOut : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R :=
  { maliciousGMW2WordOfBitOTSource wIn wOut control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible`, `Environment.IsPPT`, nor a call bound) and an environment of
polynomially bounded unary-computable `WordInterface.requestCost`, the untruncated real execution of
`maliciousGMW2WordProtocolOfBitOT wIn wOut C` at fixed `(wIn, wOut, C)` carries full
`Computational.ExecCap` across every static corruption set (`#10521`, `#5285`, `#5293`). -/
theorem execCap_maliciousGMW2WordProtocolOfBitOT_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfBitOTCompNetPort control
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z :=
  ⟨(hA.liftAdversary (party := sfePartyPort 2 wIn wOut)).replyCapOn_of_cost Cset Z hcost,
    ((maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite wIn wOut C).corruptRouter
      (WordPort.computable_partyIndex (sfeInputPort wIn wOut))).replyCapOn_of_cost Cset _
      (hasPolyRequestCost_absorbAdversary (sfePartyPort 2 wIn wOut)
        (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control hcostA Cset Z hcost)⟩

/-! ### Asymptotic closeness from request-cost bounds -/

private theorem close_maliciousGMW2WordOfBitOT_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : HasPolyRequestCost (sfePartyPort 2 wIn wOut) control Z) :
    Computational.Close (exec (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z)
      (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z) := by
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control hcostA Cset Z hcost) hdraw
  refine negligible_of_le (negligible_maliciousGMW2WordOfBitOTErr wIn wOut C hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  rw [show Game.advantage _ _ = advantage _ _ A _ Cset Z κ z from rfl, advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ :=
    exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ (hcalls κ z hz)
  exact hle.trans (advantage_maliciousGMW2WordOfBitOT_dummy_le wIn wOut C Cset
    (fun _ _ => prog) κ (q κ) z hprog)

/-! ### Emulation into the execution-capped target -/

/-- Intermediate synchronous-barrier step of `#1212` (not `Computational.BoundedEmulation`,
`Computational.Realizes`, or ITM UC [Canetti2020]; two-party static corruption, pull-based word-port
model directly over ideal `fot Bool` with inline authenticated channels, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` `#5293` specialized here to `dummyAdversary`, and uniform
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`):
`maliciousGMW2WordDummySimOfBitOT wIn wOut C` simulates `dummyAdversary` across all four static
corruption sets and carries full `Computational.ExecCap` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C`. -/
theorem maliciousGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut)
      (maliciousGMW2WordOfBitOTExecCutSource wIn wOut
        (maliciousGMW2WordOfBitOTRealNetPort wIn wOut))
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C (maliciousGMW2WordOfBitOTRealNetPort wIn wOut))
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfBitOT wIn wOut C) where
  eligible := ⟨maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C) Cset Z hZ.2⟩
  close Cset Z hZ :=
    have hD := maliciousGMW2WordOfBitOTSource_eligible_dummy wIn wOut
    (close_maliciousGMW2WordOfBitOT_of_cost wIn wOut C hD.2.requestCostBounded Cset Z
      hZ.2).trans (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate synchronous-barrier step of `#1212` (not `Computational.BoundedEmulation`,
`Computational.Realizes`, or ITM UC [Canetti2020]; two-party static corruption, pull-based word-port
model directly over ideal `fot Bool` with inline authenticated channels, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`):
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A` simulates every
`maliciousGMW2WordOfBitOTExecCutSource`-eligible adversary `A` across all four static corruption
sets and carries full `Computational.ExecCap` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C control`. -/
theorem maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite wIn wOut C hA.2, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite wIn wOut C hA.2) Cset Z hZ.2⟩
  close Cset Z hZ :=
    close_maliciousGMW2WordOfBitOT_of_cost wIn wOut C hA.2.requestCostBounded Cset Z hZ.2

/-- Intermediate synchronous-barrier step of `#1212` (not `Computational.BoundedEmulation`,
`Computational.Realizes`, or ITM UC [Canetti2020]; two-party static corruption, pull-based word-port
model directly over ideal `fot Bool` with inline authenticated channels, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`): uniform strict-PPT emulation of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocolOfBitOT wIn wOut C`
directly over `fot Bool` into `maliciousGMWAuthExecCutTarget 2 wIn wOut C control`, across all four
static corruption sets `Cset ∈ {∅, {0}, {1}, {0, 1}}` and every control port. -/
theorem maliciousGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and any
`maliciousGMW2WordOfBitOTExecCutSource`-admitted environment `Z`, one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A`, at fixed `(wIn, wOut, C)` and every
static corruption set (`#1212`, `#10521`, `#5285`, `#5293`; not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control hcostA Cset Z hZ.2)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 wIn wOut C).toProtocol hS
    (hZ.1.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfePartyPort 2 wIn wOut)).replyCapOn_of_cost Cset Z hZ.2))
    Cset hcaps.1 hcaps.2

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and any
`maliciousGMW2WordOfBitOTExecCutSource`-admitted environment `Z`, one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMW2WordProtocolOfBitOT wIn wOut C` with `A`, at fixed `(wIn, wOut, C)` and every static
corruption set (`#1212`, `#10521`, `#5285`, `#5293`; not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMW2WordProtocolOfBitOT_of_cost wIn wOut C hA hcostA Cset Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite wIn wOut C) hA hZ.1 Cset
    hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
