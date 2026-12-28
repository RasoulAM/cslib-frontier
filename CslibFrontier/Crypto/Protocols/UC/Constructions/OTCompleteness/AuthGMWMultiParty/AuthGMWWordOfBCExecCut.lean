/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Execution-Capped UC Emulation for Explicit-Broadcast `n`-Party Authenticated GMW

`AuthGMWMultiParty.AuthGMWWordOfBC` emulates `(fAuthGMWWord n cap).toProtocol` by
`authGMWWordProtocolOfBC n cap` over an explicit slot-`0` ideal broadcast subroutine
(`fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap`), slot-`1` `fMultiHComWord`, and pairwise
`fHComMulWord` slots into the uncapped target `authGMWWordTarget`, which imposes no
`Computational.ExecCap` on the untruncated ideal execution (`#10521`). This module restates the
emulation into the existing `Computational.Profile.execCut` target `authGMWExecCutTarget`
(publicly re-exported from `AuthGMWMultiParty.AuthGMWExecCut`) and certifies that both untruncated
closed executions have uniform strict-PPT output laws (`#1212`).

## Where the caps come from

* **Ideal `ProtocolCap` and `ExecCap`.** Every routed reply of `fAuthGMWWord n cap` encodes in at
  most `authGMWDummyReplyBound n` bits, so `protocolCap_fAuthGMWWord`,
  `tests_authGMWExecCutTarget_iff`, `execCap_fAuthGMWWord_of_cost`, and
  `execCap_fAuthGMWWord_compSim_of_cost` (all re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`) apply directly for every `cap : ℕ → ℕ` (including
  super-polynomial and uncomputable schedules).
* **Environment restriction.** Because a strict-PPT certificate bounds a reply only relative to the
  incoming request and stored state, an environment feeding replies back as requests can double
  their length each round. The simulator-, adversary-, protocol-, capacity-, and
  corruption-set-independent source profile `authGMWWordOfBCExecCutSource` therefore restricts
  environments to those with a polynomial-time computable unary bound on their total
  `WordInterface.requestCost` (definitionally equal to `HasPolyRequestCost`, written out directly
  so `UC.PPT.Concrete` stays a private import, matching `AuthGMWExecCut`,
  `AuthGMWWordOfHCom2OTExecCut`, and `MultiHComWordOfBCExecCut`).
* **Real `ExecCap`.** Because the underlying `fMultiHComWord` and `fHComMulWord` subroutines have
  query- and state-dependent replies (and `fHComMulWord` is opaque outside `HComMulWordState`),
  `execCap_authGMWWordProtocolOfBC_of_cost` transports the environment's request-cost bound through
  any strict-PPT `AdversaryRequestCostBounded` adversary `A` via
  `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `authGMWWordProtocolOfBC_isPPT`. This requires neither `SteadyAdversaryAdmissible`, nor
  `Environment.IsPPT`, nor `PolynomiallyBounded cap` (admitting e.g. `cap κ = 2 ^ κ`).
* **Closed strict-PPT output laws.** `isPPT_real_exec_authGMWWordOfBC_execCut` invokes
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_authGMWWordOfBC_execCut` absorbs `A` into
  `Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary`, then applies `isPPT_exec_of_reachable` to
  `authGMWSimWordOfBC n cap`, so `compSim (authGMWSimWordOfBC n cap) A` itself need not be strict
  PPT. Neither theorem requires `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

The protocol, relay, simulators, and pointwise statistical advantage bound
`cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` are unchanged from
`AuthGMWMultiParty.AuthGMWWordOfBC` (including the unconditional `n = 1` zero-error simulation via
`AuthGMWBCRelay.peekSim` and `AuthGMWBCRelay.relayOne`, with no `C.Nonempty ∨ cap κ = 0` guard).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption (`C : Finset (Fin n)`), pull-based, uniform strict-PPT word-port UC model, with
zero computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed. The `_of_syncBarrier` suffix marks the inherited synchronous barriers:

* **Synchronous barriers remain (`#1212`).** Only the shared transcript
  `AuthGMWWordState.HybridState.pub` is replaced by slot-`0` `fMultiBCWord`.
  `AuthGMWNetQ.finalizeWire` still checks all honest parties in one activation (branching directly
  on `i ∈ C` and implicitly relaying the input owner's `mpGMWPairLinIn` check) and updates every
  honest party's `ready` flag via `AuthGMWWordState.HybridState.setReadyAll`.
  `AuthGMWNetQ.abort` remains a `Finset.Nonempty`-gated synchronous abort across all honest parties
  via `AuthGMWWordState.HybridState.setAbortAll` (a no-op when `C = ∅`), not derived from
  `fMultiBCWord`.
* **Hybrid model (`#1212`).** Slot `0` (`fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap`),
  slot `1` (`fMultiHComWord n (authGMWMultiCap n cap)`), and the pairwise slots (pairwise-embedded
  `fHComMulWord (authGMWPairCap cap)`) remain ideal functionalities.
* **Adversaries (`#5293`).** `authGMWWordOfBCExecCutSource` inherits `SteadyAdversaryAdmissible`
  from `authGMWOfBCSource` (so `authGMWOfBCSource_eligible_dummy` applies definitionally) to
  certify `isPPT_compSim_authGMWSimWordOfBC` for target eligibility in the witness and emulation
  theorems. By contrast, `execCap_authGMWWordProtocolOfBC_of_cost`,
  `isPPT_ideal_exec_authGMWWordOfBC_execCut`, and `isPPT_real_exec_authGMWWordOfBC_execCut` require
  only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (not `SteadyAdversaryAdmissible`).
* **Environments (`#10521`).** The uniform polynomial-time computable unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding some strict-PPT environments admitted by `authGMWOfBCSource` (such as iterated
  reply-feedback environments).
* **Party count and capacity schedule.** `n ≥ 1` (`[NeZero n]`) is a fixed constant, not a function
  of `κ` (at `n = 0`, no total party or slot-`0` backdoor `WordPort` exists; at `n = 1`,
  `pairCount 1 = 0`, and `authGMWSimWordOfBC 1 cap` handles all `C` without a
  `C.Nonempty ∨ cap κ = 0` guard). Re-exported ideal-side cap theorems hold for arbitrary
  `cap : ℕ → ℕ`. The real-side execution cap and closed output laws assume
  `ComputableInPolyTime cap encUnary encNat` (admitting e.g. `cap κ = 2 ^ κ`, without
  `PolynomiallyBounded cap`). Only the asymptotic witness and emulation theorems additionally
  require `PolynomiallyBounded cap`.
* **Auxiliary input and computability.** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `authGMWWordOfBCExecCutSource` is
  `noncomputable` (inheriting from `authGMWOfBCSource`), while `authGMWWordProtocolOfBC` and
  `authGMWSimWordOfBC` remain computable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWWordOfBCExecCutSource`: `authGMWOfBCSource` restricted to
  environments with a uniform polynomial-time computable unary `WordInterface.requestCost` bound
  (pairing with `Cslib.Crypto.Protocols.UC.authGMWExecCutTarget`, re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `execCap_authGMWWordProtocolOfBC_of_cost`: real-side `Computational.ExecCap` under
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` alone (reusing `execCap_fAuthGMWWord_of_cost`
  and `execCap_fAuthGMWWord_compSim_of_cost` on the ideal side).
* `authGMWWordOfBC_execCut_dummy_witness_of_syncBarrier`,
  `authGMWWordOfBC_execCut_admissible_witness_of_syncBarrier`,
  `authGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier`: `Computational.Profile.execCut`
  witnesses and `Computational.EmulatesOn` for `(fAuthGMWWord n cap).toProtocol`.
* `isPPT_ideal_exec_authGMWWordOfBC_execCut`, `isPPT_real_exec_authGMWWordOfBC_execCut`: uniform
  closed strict-PPT output laws of the untruncated ideal and real executions without
  `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean-circuit evaluation context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): `authGMWOfBCSource n control` restricted to
environments whose total `WordInterface.requestCost` on
`WordInterface.exec (authGMWPartyPort n) control` is at most a polynomial-time computable
unary-encoded function of `(1^κ, z)`, whatever replies they receive (`#10521`). The condition
mentions neither the adversary, simulator, protocol, capacity schedule, nor corruption set;
`authGMWOfBCSource_eligible_dummy` establishes `dummyAdversary` eligibility definitionally. -/
@[expose] noncomputable def authGMWWordOfBCExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R :=
  { authGMWOfBCSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and an environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (requiring neither `Environment.IsPPT` nor a call
bound), the untruncated real execution of `authGMWWordProtocolOfBC n cap` (with the explicit
slot-`0` `fMultiBCWord` subroutine and retained synchronous barriers of `#1212`) carries full
`Computational.ExecCap` (`#10521`). `PolynomiallyBounded cap` is not required; `hcap` feeds
`authGMWWordProtocolOfBC_isPPT`. -/
theorem execCap_authGMWWordProtocolOfBC_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R}
    (hA : A.IsPPT (authGMWBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWBCRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWBCCompNetPort n) control
      (authGMWWordProtocolOfBC n cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((authGMWWordProtocolOfBC_isPPT n hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n) (authGMWBCRealNetPort n) control
        hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-barrier explicit-broadcast hybrid-model step of `#1212` (restrictions as in the
module docstring: explicit slot-`0` `fMultiBCWord`, slot-`1` `fMultiHComWord`, pairwise
`fHComMulWord`, retained synchronous `finalizeWire` and `abort` barriers, and polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): `authGMWSimWordOfBC n cap` simulates
`dummyAdversary` for every fixed `n ≥ 1` (including `n = 1` unconditionally) and every static
corruption set `C`, and carries full `Computational.ExecCap` into `authGMWExecCutTarget`. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem authGMWWordOfBC_execCut_dummy_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWBCRealNetPort n)
      (authGMWWordOfBCExecCutSource n (authGMWBCRealNetPort n))
      (authGMWExecCutTarget n cap (authGMWBCRealNetPort n))
      (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWBCRealQ n) (AuthGMWBCRealR n))
      (authGMWSimWordOfBC n cap) where
  eligible := ⟨authGMWSimWordOfBC_isPPT n hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap (authGMWSimWordOfBC_isPPT n hcap) C Z hZ.2⟩
  close C Z hZ :=
    (authGMWWordOfBCDummyWitness_of_syncBarrier n hcap hpoly).close C Z ⟨hZ.1, trivial⟩

/-- Synchronous-barrier explicit-broadcast hybrid-model step of `#1212` (restrictions as in the
module docstring, including `SteadyAdversaryAdmissible` `#5293` and polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
`compSim (authGMWSimWordOfBC n cap) A` simulates every `authGMWWordOfBCExecCutSource`-eligible
adversary `A` for every fixed `n ≥ 1` (including `n = 1` unconditionally) and every static
corruption set `C`, and carries full `Computational.ExecCap` into `authGMWExecCutTarget`. -/
theorem authGMWWordOfBC_execCut_admissible_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R}
    (hA : (authGMWWordOfBCExecCutSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWWordOfBCExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWSimWordOfBC n cap) A) where
  eligible := ⟨isPPT_compSim_authGMWSimWordOfBC n hcap hA.2, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_compSim_of_cost n cap (authGMWSimWordOfBC_isPPT n hcap) hA.1
      hA.2.requestCostBounded C Z hZ.2⟩
  close C Z hZ :=
    (authGMWWordOfBCWitness_of_syncBarrier n hcap hpoly control hA).close C Z ⟨hZ.1, trivial⟩

/-- Synchronous-barrier explicit-broadcast hybrid-model step of `#1212` (restrictions as in the
module docstring, including `SteadyAdversaryAdmissible` `#5293` and polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fAuthGMWWord n cap).toProtocol` by `authGMWWordProtocolOfBC n cap` into `authGMWExecCutTarget`,
for every fixed `n ≥ 1` (including `n = 1` unconditionally), every static corruption set `C`, every
control port, and every polynomially bounded, polynomial-time computable (`encUnary` to binary
`encNat`) `cap`. Unlike `authGMWWordOfBC_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`, the
simulator must keep the untruncated ideal execution within `Computational.ExecCap` (`#10521`). -/
theorem authGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWWordOfBCExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMWWordOfBC_execCut_admissible_witness_of_syncBarrier n hcap hpoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fAuthGMWWord n cap).toProtocol` with `compSim (authGMWSimWordOfBC n cap) A` (`#1212`, `#5293`,
`#10521`). Proved by absorbing `A` into `Z` along `exec_compSim` via
`Environment.IsPPT.absorbAdversary_of_reachable` and applying `isPPT_exec_of_reachable` to
`authGMWSimWordOfBC n cap`, so `compSim (authGMWSimWordOfBC n cap) A` itself need not be strict
PPT. `PolynomiallyBounded cap` is not required. -/
theorem isPPT_ideal_exec_authGMWWordOfBC_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R}
    (hA : A.IsPPT (authGMWBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWBCRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord n cap).toProtocol (compSim (authGMWSimWordOfBC n cap) A) C Z κ z) := by
  have hcapA := (hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost
  have hZA := hZ.absorbAdversary_of_reachable hA C hcapA
  have hcostZA := hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
    (authGMWBCRealNetPort n) control hcostA C Z hcost
  have hcaps := execCap_fAuthGMWWord_of_cost n cap (authGMWSimWordOfBC_isPPT n hcap) C _ hcostZA
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (fAuthGMWWord_isPPT n hcap).toProtocol (authGMWSimWordOfBC_isPPT n hcap) hZA C
    hcaps.1 hcaps.2).congr fun κ z => by rw [exec_compSim]

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`authGMWWordProtocolOfBC n cap` with `A` (explicit-broadcast, synchronous-barrier hybrid model of
`#1212`, `#5293`, `#10521`). `PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_authGMWWordOfBC_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R}
    (hA : A.IsPPT (authGMWBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWBCRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBC n cap) A C Z κ z) :=
  have hcaps := execCap_authGMWWordProtocolOfBC_of_cost n hcap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfBC_isPPT n hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
