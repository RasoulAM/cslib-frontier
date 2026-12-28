/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHComAnd
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Execution-Capped UC Emulation for Two-Party `fAuthGMWWord 2` over `(fHComAndWord, fMulOTWord)`

`AuthGMWFromHComMul.AuthGMW2WordOfHComAnd` emulates `(fAuthGMWWord 2 cap).toProtocol` by
`authGMW2WordProtocolOfHComAnd cap` (composing `authGMW2HybridWord cap` with
`hComMulWordProtocol (authGMW2MulCap cap)` over local ideal `fHComAndWord` and `fMulOTWord`) into
the uncapped target `authGMW2Target`, which imposes no `Computational.ExecCap` on the untruncated
ideal execution (`#10521`). This module restates the emulation into the existing
`Computational.Profile.execCut` target `authGMWExecCutTarget 2 cap control` (reused and publicly
re-exported from `AuthGMWMultiParty.AuthGMWExecCut`) and certifies that both untruncated closed
executions carry uniform strict-PPT output laws (`#1212`).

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
  corruption-set-independent source profile `authGMW2WordOfHComAndExecCutSource` therefore retains
  `SteadyAdversaryAdmissible` from `authGMW2OfHComAndSource` (so
  `authGMW2OfHComAndSource_eligible_dummy` applies definitionally) and restricts environments to
  those with a uniform polynomial-time computable unary bound on their total
  `WordInterface.requestCost` (definitionally equal to `HasPolyRequestCost`, written inline so
  `UC.PPT.Concrete` stays a private import).
* **Real `ExecCap`.** Because the underlying `fHComAndWord` and `fMulOTWord` subroutines have
  query- and state-dependent replies, `execCap_authGMW2WordProtocolOfHComAnd_of_cost` transports
  the environment's request-cost bound through any strict-PPT `AdversaryRequestCostBounded`
  adversary `A` via `hasPolyRequestCost_absorbAdversary` and applies
  `Machine.IsPPTFamily.replyCapOn_of_cost` to `authGMW2WordProtocolOfHComAnd_isPPT`. This requires
  neither `SteadyAdversaryAdmissible`, nor `Environment.IsPPT`, nor `PolynomiallyBounded cap`
  (admitting super-polynomial schedules such as `cap κ = 2 ^ κ`).
* **Closed strict-PPT output laws.** `isPPT_real_exec_authGMW2WordOfHComAnd_execCut` invokes
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut` absorbs `A`
  into `Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary`, then applies `execCap_fAuthGMWWord_of_cost` and
  `isPPT_exec_of_reachable` to `authGMW2WordSimOfHComAnd cap`, so
  `compSim (authGMW2WordSimOfHComAnd cap) A` itself need not be strict PPT. Neither theorem
  requires `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

The protocol, simulators, and statistical bounds are unchanged from
`AuthGMWFromHComMul.AuthGMW2WordOfHComAnd`: the pointwise distinguishing advantage remains at most
`(authGMW2MulCap cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` via
`advantage_authGMW2WordProtocolOfHComAnd_compSim_le` (with exact distributional equality via
`eval_exec_authGMW2WordProtocolOfHComAnd_eq` whenever `(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`, and no
call-count bound).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.
The remaining restrictions are:

* **Synchronous barrier (`_of_syncBarrier`).** Inherited from `authGMW2HybridWord`, the protocol
  retains the monolithic `AGMWNetQ.finalizeWire` activation (reading both honest parties'
  uncommunicated `wireCmd` lists, skipping corrupted parties, and marking honest `ready` logs in
  one step) and `Finset.Nonempty`-gated `AGMWNetQ.abort`. All witness and emulation theorems carry
  the `_of_syncBarrier` suffix.
* **Hybrid functionalities (`#1212`).** `fHComAndWord` and `fMulOTWord` remain local ideal
  functionalities inside `hComMulWordProtocol (authGMW2MulCap cap)`; realizing them from bit
  oblivious transfer is handled in downstream modules under `#1212`.
* **Adversaries (`#5293`).** `authGMW2WordOfHComAndExecCutSource` (and hence the admissible
  witness and `Computational.EmulatesOn`, which certify strict PPT of
  `compSim (authGMW2WordSimOfHComAnd cap) A` via `isPPT_compSim_authGMW2WordSimOfHComAnd`) retains
  `SteadyAdversaryAdmissible` from `authGMW2OfHComAndSource` (`dummyAdversary` is covered directly
  by `authGMW2OfHComAndSource_eligible_dummy` and the dummy witness, without
  `SteadyAdversaryAdmissible`). By contrast, `execCap_authGMW2WordProtocolOfHComAnd_of_cost`,
  `isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut`, and
  `isPPT_real_exec_authGMW2WordOfHComAnd_execCut` drop `SteadyAdversaryAdmissible` and require only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded`.
* **Environments (`#10521`).** The uniform polynomial-time computable unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding iterated reply-feedback environments admitted by `authGMW2OfHComAndSource`.
* **Ideal endpoint.** Only word-state `fAuthGMWWord 2 cap` is targeted, matching
  `authGMWExecCutTarget`; abstract `fAuthGMW 2 cap` stores total functions on `ℕ` and carries no
  `WordCodec` or `IdealFunctionality.IsPPT` certificate.
* **Capacity schedule and auxiliary input.** Reused `protocolCap_fAuthGMWWord`,
  `tests_authGMWExecCutTarget_iff`, `execCap_fAuthGMWWord_of_cost`, and
  `execCap_fAuthGMWWord_compSim_of_cost` hold for arbitrary `cap : ℕ → ℕ`. The real-side execution
  cap and both closed output-law theorems require only `ComputableInPolyTime cap encUnary encNat`
  (admitting super-polynomial schedules such as `cap κ = 2 ^ κ`, without `PolynomiallyBounded cap`).
  Only the asymptotic witnesses and emulation additionally require `PolynomiallyBounded cap` so the
  statistical error vanishes. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `authGMW2WordOfHComAndExecCutSource` is
  `noncomputable` (inheriting from `authGMW2OfHComAndSource` and `authGMW2OfHComAndRealNetPort`),
  while `authGMW2WordProtocolOfHComAnd` and `authGMW2WordSimOfHComAnd` remain computable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2WordOfHComAndExecCutSource`: `authGMW2OfHComAndSource` with
  its tester predicate replaced by a simulator-, adversary-, protocol-, capacity-, and
  corruption-set-independent polynomial-time computable unary `WordInterface.requestCost` bound on
  the environment (pairing with `Cslib.Crypto.Protocols.UC.authGMWExecCutTarget` re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `execCap_authGMW2WordProtocolOfHComAnd_of_cost`: real-side `Computational.ExecCap` requiring only
  `Adversary.IsPPT`, `AdversaryRequestCostBounded`, and `ComputableInPolyTime cap encUnary encNat`
  (reusing `execCap_fAuthGMWWord_of_cost` and `execCap_fAuthGMWWord_compSim_of_cost` on the ideal
  side).
* `authGMW2WordOfHComAnd_execCut_dummy_witness_of_syncBarrier`,
  `authGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier`,
  `authGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier`:
  `Computational.Profile.execCut` witnesses and `Computational.EmulatesOn` for
  `(fAuthGMWWord 2 cap).toProtocol` over `(fHComAndWord, fMulOTWord)`.
* `isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut`,
  `isPPT_real_exec_authGMW2WordOfHComAnd_execCut`: uniform closed strict-PPT output laws for the
  untruncated ideal and real executions without `SteadyAdversaryAdmissible` or
  `PolynomiallyBounded cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped source profile -/

/-- Library definition (no cited definition): `authGMW2OfHComAndSource control` with its tester
predicate replaced by a uniform polynomial-time computable unary `WordInterface.requestCost` bound
on `WordInterface.exec (authGMWPartyPort 2) control`, whatever replies the environment receives
(`#10521`, `#5293`). The condition mentions neither the adversary, simulator, protocol, capacity
schedule, nor corruption set; `authGMW2OfHComAndSource_eligible_dummy` establishes `dummyAdversary`
eligibility definitionally. -/
@[expose] noncomputable def authGMW2WordOfHComAndExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R :=
  { authGMW2OfHComAndSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### 2. Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and an environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound (requiring neither `Environment.IsPPT` nor a
call bound), the untruncated real execution of `authGMW2WordProtocolOfHComAnd cap` carries full
`Computational.ExecCap` (`#10521`). `PolynomiallyBounded cap` is not required; `hcap` feeds
`authGMW2WordProtocolOfHComAnd_isPPT`. -/
theorem execCap_authGMW2WordProtocolOfHComAnd_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R}
    (hA : A.IsPPT authGMW2OfHComAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfHComAndRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort control
      (authGMW2WordProtocolOfHComAnd cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort 2)).replyCapOn_of_cost C Z hcost,
    ((authGMW2WordProtocolOfHComAnd_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort 2))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfHComAndRealNetPort control
        hAcost C Z hcost)⟩

/-! ### 3. Emulation into the execution-capped target -/

/-- Intermediate synchronous-barrier step of `#1212` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; static corruption `C : Finset (Fin 2)`,
pull-based word-port model over local ideal `fHComAndWord` and `fMulOTWord`, `authGMW2HybridWord`'s
monolithic `AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated `AGMWNetQ.abort`, and
uniform polynomial-time unary `WordInterface.requestCost` environment budget `#10521`):
`authGMW2WordSimOfHComAnd cap` simulates `dummyAdversary` against
`authGMW2WordProtocolOfHComAnd cap` for `(fAuthGMWWord 2 cap).toProtocol` across all four static
corruption sets and carries full `Computational.ExecCap` into
`authGMWExecCutTarget 2 cap authGMW2OfHComAndRealNetPort`. No `SteadyAdversaryAdmissible` premise
is required. -/
theorem authGMW2WordOfHComAnd_execCut_dummy_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort 2) authGMW2OfHComAndRealNetPort
      (authGMW2WordOfHComAndExecCutSource authGMW2OfHComAndRealNetPort)
      (authGMWExecCutTarget 2 cap authGMW2OfHComAndRealNetPort)
      (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
        (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR))
      (authGMW2WordSimOfHComAnd cap) where
  eligible := ⟨authGMW2WordSimOfHComAnd_isPPT hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_of_cost 2 cap (authGMW2WordSimOfHComAnd_isPPT hcap) C Z hZ.2⟩
  close C Z hZ :=
    (authGMW2OfHComAndDummyWitness_of_syncBarrier hcap hcapPoly).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate synchronous-barrier step of `#1212` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; static corruption `C : Finset (Fin 2)`,
pull-based word-port model over local ideal `fHComAndWord` and `fMulOTWord`, `authGMW2HybridWord`'s
monolithic `AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated `AGMWNetQ.abort`,
`SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time unary
`WordInterface.requestCost` environment budget `#10521`):
`compSim (authGMW2WordSimOfHComAnd cap) A` simulates every
`authGMW2WordOfHComAndExecCutSource`-eligible adversary `A` against
`authGMW2WordProtocolOfHComAnd cap` for `(fAuthGMWWord 2 cap).toProtocol` across all four static
corruption sets and carries full `Computational.ExecCap` into
`authGMWExecCutTarget 2 cap control`. -/
theorem authGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R}
    (hA : (authGMW2WordOfHComAndExecCutSource control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control
      (authGMW2WordOfHComAndExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (authGMW2WordSimOfHComAnd cap) A) where
  eligible := ⟨isPPT_compSim_authGMW2WordSimOfHComAnd hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fAuthGMWWord_of_cost 2 cap
    (isPPT_compSim_authGMW2WordSimOfHComAnd hcap hA.2) C Z hZ.2⟩
  close C Z _ draw _ :=
    negligible_of_le (negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded hcapPoly))
      fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        advantage_authGMW2WordProtocolOfHComAnd_compSim_le cap A C Z κ z

/-- Intermediate synchronous-barrier step of `#1212` proving asymptotic `Computational.EmulatesOn`
(not unrestricted `Computational.Realizes`, `Computational.BoundedEmulation`, or ITM UC
[Canetti2020]; static corruption `C : Finset (Fin 2)`, pull-based word-port model over local ideal
`fHComAndWord` and `fMulOTWord`, `authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` barrier
and `Finset.Nonempty`-gated `AGMWNetQ.abort`, `SteadyAdversaryAdmissible` adversaries `#5293`, and
uniform polynomial-time unary `WordInterface.requestCost` environment budget `#10521`): uniform
strict-PPT emulation of `(fAuthGMWWord 2 cap).toProtocol` by `authGMW2WordProtocolOfHComAnd cap`
into `authGMWExecCutTarget 2 cap control`, for every static corruption set
`C ∈ {∅, {0}, {1}, {0, 1}}` and every control port. -/
theorem authGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMW2WordOfHComAndExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier hcap hcapPoly control hA⟩

/-! ### 4. Strict-PPT output laws of the untruncated executions -/

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and any strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound (synchronous-barrier /
`(fHComAndWord, fMulOTWord)` model boundary of `#1212`, `#10521`), one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fAuthGMWWord 2 cap).toProtocol` with `compSim (authGMW2WordSimOfHComAnd cap) A`. Absorbs `A` into
`Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` so
`compSim (authGMW2WordSimOfHComAnd cap) A` itself need not be strict PPT. `PolynomiallyBounded cap`
is not required. -/
theorem isPPT_ideal_exec_authGMW2WordOfHComAnd_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R}
    (hA : A.IsPPT authGMW2OfHComAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfHComAndRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 cap).toProtocol
      (compSim (authGMW2WordSimOfHComAnd cap) A) C Z κ z) := by
  have hS := authGMW2WordSimOfHComAnd_isPPT hcap
  have hcaps := execCap_fAuthGMWWord_of_cost 2 cap hS C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfHComAndRealNetPort
      control hAcost C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort 2))
    (fAuthGMWWord_isPPT 2 hcap).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := authGMWPartyPort 2)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and any strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound (synchronous-barrier /
`(fHComAndWord, fMulOTWord)` model boundary of `#1212`, `#10521`), one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`authGMW2WordProtocolOfHComAnd cap` with `A`. `PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_authGMW2WordOfHComAnd_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R}
    (hA : A.IsPPT authGMW2OfHComAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfHComAndRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfHComAnd cap) A C Z κ z) :=
  have hcaps := execCap_authGMW2WordProtocolOfHComAnd_of_cost hcap hA hAcost C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort 2))
    (authGMW2WordProtocolOfHComAnd_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
