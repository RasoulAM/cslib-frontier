/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Execution-Capped UC Emulation for Two-Party `fAuthGMWWord 2` over `(fHCom2Word, fMulOTWord)`

`AuthGMWFromHComMul.AuthGMW2WordOfHCom2` emulates `(fAuthGMWWord 2 cap).toProtocol` by
`authGMW2WordProtocolOfHCom2 cap` over ideal two-party homomorphic commitments `fHCom2Word` and
ideal string oblivious transfer `fMulOTWord` (eliminating `fHComAndWord` and `fHComMulWord`) into
the uncapped target `authGMW2Target`, which imposes no `Computational.ExecCap` on the untruncated
ideal execution (`#10521`). This module restates the emulation into the existing
`Computational.Profile.execCut` target `authGMWExecCutTarget 2 cap control` (publicly re-exported
from `AuthGMWMultiParty.AuthGMWExecCut`) and certifies that both untruncated closed executions have
uniform strict-PPT output laws (`#1212`).

## Where the caps come from

* **Ideal `ProtocolCap` and `ExecCap`.** Every routed reply of `fAuthGMWWord 2 cap` encodes in at
  most `authGMWDummyReplyBound 2` bits, so `protocolCap_fAuthGMWWord`,
  `tests_authGMWExecCutTarget_iff`, `execCap_fAuthGMWWord_of_cost`, and
  `execCap_fAuthGMWWord_compSim_of_cost` (all re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`) apply directly for every `cap : ℕ → ℕ` (including
  super-polynomial and uncomputable schedules).
* **Environment restriction.** Because a strict-PPT certificate bounds a reply only relative to the
  incoming request and stored state, an environment feeding replies back as requests can double
  their length each round. The simulator-, adversary-, protocol-, capacity-, and
  corruption-set-independent source profile `authGMW2WordOfHCom2ExecCutSource` therefore restricts
  environments to those with a polynomial-time computable unary bound on their total
  `WordInterface.requestCost` (definitionally equal to `HasPolyRequestCost`, written out directly
  so `UC.PPT.Concrete` stays a private import, matching `AuthGMWExecCut`,
  `AuthGMW2WordOfBitOTExecCut`, `AuthGMWWordOfBCExecCut`, and `MaliciousGMW2WordOfHCom2ExecCut`).
* **Real `ExecCap`.** Because the underlying `fHCom2Word` subroutine echoes queried slot indices and
  index lists (and `fMulOTWord` is not exposed outside its defining module),
  `execCap_authGMW2WordProtocolOfHCom2_of_cost` transports the environment's request-cost bound
  through any strict-PPT `AdversaryRequestCostBounded` adversary `A` via
  `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `authGMW2WordProtocolOfHCom2_isPPT`. This requires neither `SteadyAdversaryAdmissible`, nor
  `Environment.IsPPT`, nor `PolynomiallyBounded cap` (admitting e.g. `cap κ = 2 ^ κ`).
* **Closed strict-PPT output laws.** `isPPT_real_exec_authGMW2WordOfHCom2_execCut` invokes
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_authGMW2WordOfHCom2_execCut` absorbs `A`
  into `Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary`, then applies `isPPT_exec_of_reachable` to
  `authGMW2WordSimOfHCom2 cap`, so `compSim (authGMW2WordSimOfHCom2 cap) A` itself need not be
  strict PPT. Neither theorem requires `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

The protocol, simulators, and pointwise statistical advantage bounds are unchanged from
`AuthGMWFromHComMul.AuthGMW2WordOfHCom2`: `hComMulOfHCom2Err (authGMW2MulCap cap) κ` at capacity
`authGMW2MulCap cap κ = 6 * cap κ + 1` across all four static corruption sets (tightening to
`mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` when `(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`, and
remaining strictly positive even at `cap = fun _ => 0` since `authGMW2MulCap cap κ ≥ 1`). Unlike
the bit-OT layer, no call-count bound is needed at `C = {1}`.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.
The `_of_syncBarrier` suffix marks the inherited synchronous barrier:

* **Synchronous barrier (`#1212`).** `authGMW2HybridWord` retains a monolithic
  `AGMWNetQ.finalizeWire` activation that reads both honest parties' uncommunicated wire-command
  lists, skips the check for corrupted parties, and marks the honest ready logs in one step, plus
  `Finset.Nonempty`-gated `AGMWNetQ.abort`. Replacing `fHComMulWord` below that hybrid does not
  remove the barrier.
* **Hybrid functionalities (`#1212`).** `fHCom2Word` (at capacity
  `extCap (mulExtCap (authGMW2MulCap cap))` on session `0`, via `comAndWordProtocol`) and
  `fMulOTWord` (at string width `mulOTLen` on session `1`) remain ideal functionalities. Inside
  `hComMulWordProtocolOfHCom2`, `comAndHybridWord` keeps the authenticated proof-announcement check
  of `ComAndNetQ.sendChallenge`, and the challenge deliveries of both the committed-AND and
  committed-multiplication layers accept adversary-supplied bit lists. Realizing `fHCom2Word` and
  `fMulOTWord` from bit oblivious transfer is handled separately under `#1212` (see
  `AuthGMWFromHComMul.AuthGMW2WordOfBitOTExecCut`).
* **Adversaries (`#5293`).** `authGMW2WordOfHCom2ExecCutSource` inherits `SteadyAdversaryAdmissible`
  from `authGMW2OfHCom2Source` (so `authGMW2OfHCom2Source_eligible_dummy` applies definitionally) to
  certify `isPPT_compSim_authGMW2WordSimOfHCom2` for target eligibility in the admissible witness
  and emulation theorems. By contrast, `execCap_authGMW2WordProtocolOfHCom2_of_cost`,
  `isPPT_ideal_exec_authGMW2WordOfHCom2_execCut`, and `isPPT_real_exec_authGMW2WordOfHCom2_execCut`
  require only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (not
  `SteadyAdversaryAdmissible`).
* **Environments (`#10521`).** The uniform polynomial-time computable unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding some strict-PPT environments admitted by `authGMW2OfHCom2Source` (such as
  iterated reply-feedback environments).
* **Ideal endpoint and concrete emulation.** Only the word-state `fAuthGMWWord 2 cap` endpoint is
  targeted here, matching `authGMWExecCutTarget`; abstract `fAuthGMW 2 cap` stores total functions
  on `ℕ` and carries no `WordCodec` or `IdealFunctionality.IsPPT` certificate. Uncapped
  `Computational.RuntimeBudget`-indexed concrete emulation stays in
  `AuthGMWFromHComMul.AuthGMW2WordOfHCom2`.
* **Capacity schedule.** Re-exported ideal-side cap theorems hold for arbitrary `cap : ℕ → ℕ`. The
  real-side execution cap and both closed output laws assume only
  `ComputableInPolyTime cap encUnary encNat` (admitting e.g. `cap κ = 2 ^ κ`, without
  `PolynomiallyBounded cap`). Only the asymptotic witness and emulation theorems additionally
  require `PolynomiallyBounded cap`, so that `hComMulOfHCom2Err (authGMW2MulCap cap)` is
  negligible.
* **Auxiliary input and computability.** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `authGMW2WordOfHCom2ExecCutSource` is
  `noncomputable` (inheriting from `authGMW2OfHCom2Source` and `authGMW2OfHCom2RealNetPort`), while
  `authGMW2WordProtocolOfHCom2` and `authGMW2WordSimOfHCom2` remain computable (though declared
  inside a `noncomputable section` in `AuthGMWFromHComMul.AuthGMW2WordOfHCom2`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2WordOfHCom2ExecCutSource`: `authGMW2OfHCom2Source` restricted
  to environments with a uniform polynomial-time computable unary `WordInterface.requestCost` bound
  (pairing with `Cslib.Crypto.Protocols.UC.authGMWExecCutTarget`, re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `execCap_authGMW2WordProtocolOfHCom2_of_cost`: real-side `Computational.ExecCap` under
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` alone (reusing `execCap_fAuthGMWWord_of_cost`
  and `execCap_fAuthGMWWord_compSim_of_cost` on the ideal side).
* `authGMW2WordOfHCom2_execCut_dummy_witness_of_syncBarrier`,
  `authGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier`,
  `authGMW2WordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier`:
  `Computational.Profile.execCut` witnesses and `Computational.EmulatesOn` for
  `(fAuthGMWWord 2 cap).toProtocol`.
* `isPPT_ideal_exec_authGMW2WordOfHCom2_execCut`, `isPPT_real_exec_authGMW2WordOfHCom2_execCut`:
  uniform closed strict-PPT output laws of the untruncated ideal and real executions without
  `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): `authGMW2OfHCom2Source control` restricted to
environments whose total `WordInterface.requestCost` on
`WordInterface.exec (authGMWPartyPort 2) control` is at most a polynomial-time computable
unary-encoded function of `(1^κ, z)`, whatever replies they receive (`#10521`, `#5293`). The
condition mentions neither the adversary, simulator, protocol, capacity schedule, nor corruption
set; `authGMW2OfHCom2Source_eligible_dummy` establishes `dummyAdversary` eligibility
definitionally. -/
@[expose] noncomputable def authGMW2WordOfHCom2ExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R :=
  { authGMW2OfHCom2Source control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and an environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (requiring neither `Environment.IsPPT` nor a call
bound), the untruncated real execution of `authGMW2WordProtocolOfHCom2 cap` (over ideal
`fHCom2Word` and `fMulOTWord`, with the retained synchronous barrier of `#1212`) carries full
`Computational.ExecCap` (`#10521`). `PolynomiallyBounded cap` is not required; `hcap` feeds
`authGMW2WordProtocolOfHCom2_isPPT`. -/
theorem execCap_authGMW2WordProtocolOfHCom2_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R}
    (hA : A.IsPPT authGMW2OfHCom2RealNetPort control)
    (hcostA : AdversaryRequestCostBounded authGMW2OfHCom2RealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort control
      (authGMW2WordProtocolOfHCom2 cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort 2)).replyCapOn_of_cost C Z hcost,
    ((authGMW2WordProtocolOfHCom2_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort 2))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfHCom2RealNetPort control
        hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Intermediate synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module
docstring: ideal `fHCom2Word` and `fMulOTWord`, retained monolithic `AGMWNetQ.finalizeWire` barrier
and `Finset.Nonempty`-gated `AGMWNetQ.abort`, and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): `authGMW2WordSimOfHCom2 cap` simulates
`dummyAdversary` across all four static corruption sets `C : Finset (Fin 2)` and carries full
`Computational.ExecCap` into `authGMWExecCutTarget 2 cap authGMW2OfHCom2RealNetPort`. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem authGMW2WordOfHCom2_execCut_dummy_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort 2) authGMW2OfHCom2RealNetPort
      (authGMW2WordOfHCom2ExecCutSource authGMW2OfHCom2RealNetPort)
      (authGMWExecCutTarget 2 cap authGMW2OfHCom2RealNetPort)
      (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ)
        (RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR))
      (authGMW2WordSimOfHCom2 cap) where
  eligible := ⟨authGMW2WordSimOfHCom2_isPPT hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_of_cost 2 cap (authGMW2WordSimOfHCom2_isPPT hcap) C Z hZ.2⟩
  close C Z hZ :=
    (authGMW2OfHCom2DummyWitness_of_syncBarrier hcap hcapPoly).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module
docstring: ideal `fHCom2Word` and `fMulOTWord`, retained monolithic `AGMWNetQ.finalizeWire` barrier
and `Finset.Nonempty`-gated `AGMWNetQ.abort`, `SteadyAdversaryAdmissible` `#5293`, and
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
`compSim (authGMW2WordSimOfHCom2 cap) A` simulates every
`authGMW2WordOfHCom2ExecCutSource`-eligible adversary `A` across all four static corruption sets
`C : Finset (Fin 2)` and carries full `Computational.ExecCap` into
`authGMWExecCutTarget 2 cap control`. -/
theorem authGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R}
    (hA : (authGMW2WordOfHCom2ExecCutSource control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control
      (authGMW2WordOfHCom2ExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (authGMW2WordSimOfHCom2 cap) A) where
  eligible := ⟨isPPT_compSim_authGMW2WordSimOfHCom2 hcap hA.2, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_compSim_of_cost 2 cap (authGMW2WordSimOfHCom2_isPPT hcap) hA.1
      hA.2.requestCostBounded C Z hZ.2⟩
  close C Z hZ :=
    (authGMW2OfHCom2Witness_of_syncBarrier hcap hcapPoly control hA).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module
docstring: ideal `fHCom2Word` and `fMulOTWord`, retained monolithic `AGMWNetQ.finalizeWire` barrier
and `Finset.Nonempty`-gated `AGMWNetQ.abort`, `SteadyAdversaryAdmissible` `#5293`, and
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform
strict-PPT emulation of `(fAuthGMWWord 2 cap).toProtocol` by `authGMW2WordProtocolOfHCom2 cap` into
`authGMWExecCutTarget 2 cap control`, across all four static corruption sets
`C ∈ {∅, {0}, {1}, {0, 1}}`, every control port, and every polynomially bounded, polynomial-time
computable (`encUnary` to binary `encNat`) `cap`. Unlike
`authGMW2OfHCom2_emulatesOn_fAuthGMWWord_of_syncBarrier`, the simulator must keep the untruncated
ideal execution within `Computational.ExecCap` (`#10521`). -/
theorem authGMW2WordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMW2WordOfHCom2ExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier hcap hcapPoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fAuthGMWWord 2 cap).toProtocol` with `compSim (authGMW2WordSimOfHCom2 cap) A` (`#1212`, `#5293`,
`#10521`). Proved by absorbing `A` into `Z` along `exec_compSim` via
`Environment.IsPPT.absorbAdversary_of_reachable` and applying `isPPT_exec_of_reachable` to
`authGMW2WordSimOfHCom2 cap`, so `compSim (authGMW2WordSimOfHCom2 cap) A` itself need not be strict
PPT. `PolynomiallyBounded cap` is not required. -/
theorem isPPT_ideal_exec_authGMW2WordOfHCom2_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R}
    (hA : A.IsPPT authGMW2OfHCom2RealNetPort control)
    (hcostA : AdversaryRequestCostBounded authGMW2OfHCom2RealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2WordSimOfHCom2 cap) A) C Z κ z) :=
  have hS := authGMW2WordSimOfHCom2_isPPT hcap
  have hcaps := execCap_fAuthGMWWord_of_cost 2 cap hS C _
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfHCom2RealNetPort control
      hcostA C Z hcost)
  (isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort 2))
    (fAuthGMWWord_isPPT 2 hcap).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := authGMWPartyPort 2)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2).congr fun κ z =>
      congrArg ProbComp.eval (exec_compSim _ _ _ _ _ κ z).symm

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`authGMW2WordProtocolOfHCom2 cap` with `A` (synchronous-barrier `(fHCom2Word, fMulOTWord)`-hybrid
model of `#1212`, `#5293`, `#10521`). `PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_authGMW2WordOfHCom2_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R}
    (hA : A.IsPPT authGMW2OfHCom2RealNetPort control)
    (hcostA : AdversaryRequestCostBounded authGMW2OfHCom2RealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfHCom2 cap) A C Z κ z) :=
  have hcaps := execCap_authGMW2WordProtocolOfHCom2_of_cost hcap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort 2))
    (authGMW2WordProtocolOfHCom2_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
