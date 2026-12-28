/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls

/-!
# Execution-Capped UC Emulation for Two-Party `fAuthGMWWord 2` over Bit OT

`AuthGMWFromHComMul.AuthGMW2WordOfBitOT` emulates `(fAuthGMWWord 2 cap).toProtocol` by
`authGMW2WordProtocolOfBitOT cap` directly over 1-out-of-2 bit OT (`fot Bool`, including
`(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT inside `hCom2BitOTWordProtocol`), into the
uncapped target `authGMW2Target`, which imposes no `Computational.ExecCap` on the untruncated
ideal execution (`#10521`). This module restates the emulation into the
`Computational.Profile.execCut` target `authGMWExecCutTarget 2 cap control` (reused and publicly
re-exported from `AuthGMWMultiParty.AuthGMWExecCut`) and certifies that both untruncated closed
executions have uniform strict-PPT output laws (`#1212`).

## Where the caps come from

* **Ideal `ProtocolCap` and `ExecCap`.** Every routed reply of `fAuthGMWWord 2 cap` encodes in at
  most `authGMWDummyReplyBound 2` bits, so `protocolCap_fAuthGMWWord` and
  `execCap_fAuthGMWWord_of_cost` (reused from `AuthGMWMultiParty.AuthGMWExecCut`) discharge full
  ideal-side `Computational.ExecCap` for every `cap : ℕ → ℕ` and every strict-PPT simulator
  against any environment with a uniform polynomial-time computable unary
  `WordInterface.requestCost` bound, and `tests_authGMWExecCutTarget_iff` reduces target admission
  to strict PPT of the environment together with `Computational.AdversaryCap`.
* **Environment restriction and `C = {1}` closure.** Because a strict-PPT certificate bounds a
  reply only relative to the request and stored state, an environment feeding replies back as
  requests can double their length per round. The simulator-, adversary-, protocol-, and
  corruption-set-independent source profile `authGMW2WordOfBitOTExecCutSource` therefore retains
  `SteadyAdversaryAdmissible` and restricts environments to those with a polynomial-time computable
  unary bound on their total `WordInterface.requestCost`. Transporting that bound through
  `hasPolyRequestCost_absorbAdversary` to `absorbAdversary C A Z`, applying
  `exists_polynomiallyBounded_calls_of_requestCost` yields a polynomially bounded external-query
  schedule (`ProbOracleComp.IsQueryBounded`, private coins uncharged) across the support of every
  uniform strict-PPT auxiliary-input sampler, and `exists_isQueryBounded_env_advantage_le` fixes
  private coins to an `OracleComp.IsQueryBounded` distinguisher without lowering `advantage`. This
  discharges the call-budget premise of `advantage_authGMW2WordProtocolOfBitOT_dummy_le` (including
  at `C = {1}`) without any extra `C`- or `A`-dependent condition in the source profile.
* **Real `ExecCap` and closed output PPT.** `execCap_authGMW2WordProtocolOfBitOT_of_cost`,
  `isPPT_ideal_exec_authGMW2WordOfBitOT_execCut`, and `isPPT_real_exec_authGMW2WordOfBitOT_execCut`
  require only `Adversary.IsPPT` and `AdversaryRequestCostBounded` on the adversary (not
  `SteadyAdversaryAdmissible`), transporting the environment's request-cost bound via
  `hasPolyRequestCost_absorbAdversary`. On the real side, `Machine.IsPPTFamily.replyCapOn_of_cost`
  applies to `authGMW2WordProtocolOfBitOT_isPPT` and `isPPT_exec_of_reachable` closes the output
  law. On the ideal side, `isPPT_ideal_exec_authGMW2WordOfBitOT_execCut` absorbs `A` into `Z` along
  `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and applies
  `execCap_fAuthGMWWord_of_cost` and `isPPT_exec_of_reachable` to `authGMW2WordSimOfBitOT cap`, so
  `compSim (authGMW2WordSimOfBitOT cap) A` itself need not be strict PPT (matching the re-exported
  `execCap_fAuthGMWWord_compSim_of_cost`).

The protocol and simulators are unchanged from `AuthGMWFromHComMul.AuthGMW2WordOfBitOT`, so the
pointwise distinguishing advantage remains bounded by `authGMW2OfBitOTTotalErr cap κ q` (and by
`authGMW2OfBitOTErr cap κ` whenever `C ≠ {1}`, tightening to
`mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` when `(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.
The remaining restrictions are:

* **Synchronous barrier (`_of_syncBarrier`).** Inherited from `authGMW2HybridWord`, the protocol
  retains the monolithic `AGMWNetQ.finalizeWire` activation (reading both honest parties'
  uncommunicated `wireCmd` lists, skipping corrupted parties, and marking honest ready logs in one
  step) and `Finset.Nonempty`-gated `AGMWNetQ.abort`. All witness and emulation theorems carry the
  `_of_syncBarrier` suffix.
* **Hybrid functionality and inline channels (`#1212`).** The only remaining ideal subroutine is
  `fot Bool` (across nested dynamic-SID sessions, plus `(fot Bool).embedPair 1 0 _` for `1 → 0`
  bit OT; no OT reversal and no ideal commitment or string-OT hybrid remains). Authenticated
  channels in `hComHybrid0Word`, `stringOTHybrid`, and `comAndHybridWord` are modelled inline, and
  challenge deliveries in the committed-AND and committed-multiplication layers accept
  adversary-supplied bit lists.
* **Adversaries (`#5293`).** `authGMW2WordOfBitOTExecCutSource` (and hence the admissible witness
  and `Computational.EmulatesOn`, which certify strict PPT of
  `compSim (authGMW2WordSimOfBitOT cap) A`) retains `SteadyAdversaryAdmissible` from
  `authGMW2OfBitOTSource` (`dummyAdversary` is covered directly by
  `authGMW2OfBitOTSource_eligible_dummy` and the dummy witness). By contrast,
  `execCap_authGMW2WordProtocolOfBitOT_of_cost`, `isPPT_ideal_exec_authGMW2WordOfBitOT_execCut`, and
  `isPPT_real_exec_authGMW2WordOfBitOT_execCut` require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on the adversary (not `SteadyAdversaryAdmissible`).
* **Environments (`#10521`).** The uniform polynomial-time unary `WordInterface.requestCost` bound
  holds over every sequence of oracle replies, not only reachable ones, excluding environments with
  unbounded reply feedback that `authGMW2OfBitOTSource` admits.
* **Capacity schedule and auxiliary input.** Reused `protocolCap_fAuthGMWWord`,
  `tests_authGMWExecCutTarget_iff`, and `execCap_fAuthGMWWord_of_cost` hold for arbitrary
  `cap : ℕ → ℕ` (including super-polynomial `cap κ = 2 ^ κ` and `cap κ = 2 ^ 2 ^ κ`). The real-side
  cap, witnesses, emulation, and closed-execution PPT theorems require
  `ComputableInPolyTime cap encUnary encUnary` (inherited from `authGMW2WordProtocolOfBitOT_isPPT`
  and `authGMW2WordSimOfBitOT_isPPT`, matching the bit-OT string width).
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice. `authGMW2WordOfBitOTExecCutSource` is `noncomputable` (inheriting from
  `authGMW2OfBitOTRealNetPort`), while `authGMW2WordProtocolOfBitOT` and `authGMW2WordSimOfBitOT`
  remain unchanged from `AuthGMW2WordOfBitOT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2WordOfBitOTExecCutSource`: `authGMW2OfBitOTSource` with its
  tester predicate replaced by a simulator-, adversary-, protocol-, and corruption-set-independent
  polynomial-time computable unary `WordInterface.requestCost` bound on the environment (pairing
  with `Cslib.Crypto.Protocols.UC.authGMWExecCutTarget` re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `execCap_authGMW2WordProtocolOfBitOT_of_cost`: real-side execution cap requiring only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` (reusing `execCap_fAuthGMWWord_of_cost` on
  the ideal side).
* `authGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `authGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier`: `Profile.execCut` witnesses
  and `Computational.EmulatesOn` for `(fAuthGMWWord 2 cap).toProtocol` directly over `fot Bool`.
* `isPPT_ideal_exec_authGMW2WordOfBitOT_execCut`,
  `isPPT_real_exec_authGMW2WordOfBitOT_execCut`: uniform closed strict-PPT output laws for the
  untruncated ideal and real executions, requiring only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on the adversary (not `SteadyAdversaryAdmissible`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped source profile -/

/-- Library definition (no cited definition): `authGMW2OfBitOTSource control` with its tester
predicate replaced by a uniform polynomial-time computable unary `WordInterface.requestCost` bound
on `WordInterface.exec (authGMWPartyPort 2) control`, whatever replies the environment receives
(`#10521`, `#5293`). The condition mentions neither the adversary, simulator, protocol, nor
corruption set. -/
@[expose] noncomputable def authGMW2WordOfBitOTExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R :=
  { authGMW2OfBitOTSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### 2. Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and an environment with a uniform polynomial-time computable unary
`WordInterface.requestCost` bound, the untruncated real execution of
`authGMW2WordProtocolOfBitOT cap` carries full `Computational.ExecCap` (`#10521`). -/
theorem execCap_authGMW2WordProtocolOfBitOT_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort 2) authGMW2OfBitOTCompNetPort control
      (authGMW2WordProtocolOfBitOT cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort 2)).replyCapOn_of_cost C Z hcost,
    ((authGMW2WordProtocolOfBitOT_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort 2))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort control
        hAcost C Z hcost)⟩

/-! ### 3. Emulation into the execution-capped target -/

private theorem close_authGMW2WordOfBitOT_of_cost {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (hcost : HasPolyRequestCost (authGMWPartyPort 2) control Z) :
    Computational.Close (exec (authGMW2WordProtocolOfBitOT cap) A C Z)
      (exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2WordSimOfBitOT cap) A) C Z) := by
  intro draw hdraw
  obtain ⟨q, hqPoly, hq⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort control
      hAcost C Z hcost) hdraw
  refine negligible_of_le (negligible_authGMW2OfBitOTTotalErr hcap hqPoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  change advantage (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol A
    (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z ≤ _
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le
    (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
    (dummyAdversary 2 _ _) (authGMW2WordSimOfBitOT cap) C (absorbAdversary C A Z) (hq κ z hz)
  exact hle.trans
    (advantage_authGMW2WordProtocolOfBitOT_dummy_le cap C (fun _ _ => prog) κ (q κ) z hprog)

/-- Intermediate synchronous-barrier step of `#1212` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; static corruption `C : Finset (Fin 2)`,
pull-based word-port model directly over `fot Bool` with inline authenticated channels,
`authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated
`AGMWNetQ.abort`, `authGMW2WordOfBitOTExecCutSource`'s `SteadyAdversaryAdmissible` adversary class
`#5293` specialized here to `dummyAdversary`, and uniform polynomial-time unary
`WordInterface.requestCost` environment budget `#10521`): `authGMW2WordSimOfBitOT cap` simulates
`dummyAdversary` against `authGMW2WordProtocolOfBitOT cap` for `(fAuthGMWWord 2 cap).toProtocol`
across all four static corruption sets and carries full `Computational.ExecCap` into
`authGMWExecCutTarget 2 cap authGMW2OfBitOTRealNetPort`. -/
theorem authGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort
      (authGMW2WordOfBitOTExecCutSource authGMW2OfBitOTRealNetPort)
      (authGMWExecCutTarget 2 cap authGMW2OfBitOTRealNetPort)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
        (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR))
      (authGMW2WordSimOfBitOT cap) where
  eligible := ⟨authGMW2WordSimOfBitOT_isPPT hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_of_cost 2 cap (authGMW2WordSimOfBitOT_isPPT hcap) C Z hZ.2⟩
  close C Z hZ :=
    (close_authGMW2WordOfBitOT_of_cost hcap.polynomiallyBounded
      authGMW2OfBitOTSource_eligible_dummy.2.requestCostBounded C Z hZ.2).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate synchronous-barrier step of `#1212` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; static corruption `C : Finset (Fin 2)`,
pull-based word-port model directly over `fot Bool` with inline authenticated channels,
`authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated
`AGMWNetQ.abort`, `SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time
unary `WordInterface.requestCost` environment budget `#10521`):
`compSim (authGMW2WordSimOfBitOT cap) A` simulates every
`authGMW2WordOfBitOTExecCutSource`-eligible adversary `A` against
`authGMW2WordProtocolOfBitOT cap` for `(fAuthGMWWord 2 cap).toProtocol` across all four static
corruption sets and carries full `Computational.ExecCap` into
`authGMWExecCutTarget 2 cap control`. -/
theorem authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : (authGMW2WordOfBitOTExecCutSource control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control
      (authGMW2WordOfBitOTExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (authGMW2WordSimOfBitOT cap) A) where
  eligible := ⟨isPPT_compSim_authGMW2WordSimOfBitOT hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fAuthGMWWord_of_cost 2 cap
    (isPPT_compSim_authGMW2WordSimOfBitOT hcap hA.2) C Z hZ.2⟩
  close C Z hZ :=
    close_authGMW2WordOfBitOT_of_cost hcap.polynomiallyBounded hA.2.requestCostBounded C Z hZ.2

/-- Intermediate synchronous-barrier step of `#1212` proving asymptotic `Computational.EmulatesOn`
(not unrestricted `Computational.Realizes`, `Computational.BoundedEmulation`, or ITM UC
[Canetti2020]; static corruption `C : Finset (Fin 2)`, pull-based word-port model directly over
`fot Bool` with inline authenticated channels, `authGMW2HybridWord`'s monolithic
`AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated `AGMWNetQ.abort`,
`SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time unary
`WordInterface.requestCost` environment budget `#10521`): uniform strict-PPT emulation of
`(fAuthGMWWord 2 cap).toProtocol` by `authGMW2WordProtocolOfBitOT cap` into
`authGMWExecCutTarget 2 cap control`, for every static corruption set `C ∈ {∅, {0}, {1}, {0, 1}}`
and every control port. -/
theorem authGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMW2WordOfBitOTExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier hcap control hA⟩

/-! ### 4. Strict-PPT output laws of the untruncated executions -/

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and any strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound (synchronous-barrier / `fot Bool` model boundary
of `#1212`, `#10521`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law
of the untruncated ideal execution of `(fAuthGMWWord 2 cap).toProtocol` with
`compSim (authGMW2WordSimOfBitOT cap) A`. Absorbs `A` into `Z` along `exec_compSim` so
`compSim (authGMW2WordSimOfBitOT cap) A` itself need not be strict PPT. -/
theorem isPPT_ideal_exec_authGMW2WordOfBitOT_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 cap).toProtocol
      (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z) := by
  have hS := authGMW2WordSimOfBitOT_isPPT hcap
  have hcaps := execCap_fAuthGMWWord_of_cost 2 cap hS C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort
      control hAcost C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort 2))
    (fAuthGMWWord_isPPT 2 (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := authGMWPartyPort 2)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and any strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound (synchronous-barrier / `fot Bool` model boundary
of `#1212`, `#10521`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law
of the untruncated real execution of `authGMW2WordProtocolOfBitOT cap` with `A`. -/
theorem isPPT_real_exec_authGMW2WordOfBitOT_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfBitOT cap) A C Z κ z) :=
  have hcaps := execCap_authGMW2WordProtocolOfBitOT_of_cost hcap hA hAcost C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort 2))
    (authGMW2WordProtocolOfBitOT_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
