/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.Negligible

/-!
# Execution-Capped UC Emulation for `n`-Party Authenticated GMW over `(fHCom2Word, fHComMulWord)`

`AuthGMWMultiParty.AuthGMWWordOfHCom2` instantiates slot `0` (`fMultiHComWord`) of
`authGMWHybridWord` with `multiHComWordProtocol` over ideal pairwise `fHCom2Word` sessions while
keeping the pairwise `fHComMulWord` tail slots, certifying `SteadyAdversaryAdmissible` emulation of
`authGMWWordProtocol n cap` by `authGMWWordProtocolOfHCom2 n cap` from `authGMWOfHCom2Source` into
the uncapped target `authGMWOfHCom2Target` (`#10521`). This module composes the slot-`0` simulator
`authGMWWordSimOfHCom2 n cap` with `authGMWSimWord n cap` into `authGMWSimWordOfHCom2 n cap`,
certifies emulation of `(fAuthGMWWord n cap).toProtocol` by `authGMWWordProtocolOfHCom2 n cap` into
the existing `Computational.Profile.execCut` target `authGMWExecCutTarget` (publicly re-exported
from `AuthGMWMultiParty.AuthGMWExecCut`) for all `SteadyAdversaryAdmissible` adversaries, and proves
that both untruncated closed executions carry uniform strict-PPT output laws (`#1212`).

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
  corruption-set-independent source profile `authGMWWordOfHCom2ExecCutSource` restricts environments
  to those with a polynomial-time computable unary bound on their total `WordInterface.requestCost`
  (definitionally equal to `HasPolyRequestCost`, written out directly so `UC.PPT.Concrete` stays a
  private import, matching `AuthGMWExecCut`, `AuthGMWWordOfBCExecCut`, and
  `AuthGMWWordOfHCom2OTExecCut`).
* **Real `ExecCap`.** Because the underlying `fHCom2Word` and `fHComMulWord` subroutines have
  query- and state-dependent replies (and `fHComMulWord` is opaque outside `HComMulWordState`),
  `execCap_authGMWWordProtocolOfHCom2_of_cost` transports the environment's request-cost bound
  through any strict-PPT `AdversaryRequestCostBounded` adversary `A` via
  `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `authGMWWordProtocolOfHCom2_isPPT`. This requires neither `SteadyAdversaryAdmissible`, nor
  `Environment.IsPPT`, nor `PolynomiallyBounded cap` (admitting e.g. `cap κ = 2 ^ κ`).
* **Closed strict-PPT output laws.** `isPPT_real_exec_authGMWWordOfHCom2_execCut` invokes
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_authGMWWordOfHCom2_execCut` absorbs `A` into
  `Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary`, then applies `isPPT_exec_of_reachable` to
  `authGMWSimWordOfHCom2 n cap`, so `compSim (authGMWSimWordOfHCom2 n cap) A` itself need not be
  strict PPT. Neither theorem requires `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

The pointwise statistical advantage bound
`advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le` glues
`advantage_authGMWWordProtocolOfHCom2_compSim_le` and `advantage_authGMWWord_compSim_le` by
`advantage_triangle` into `n * authGMWMultiCap n cap κ * 2⁻¹ ^ (κ + 1)` plus
`cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, with no call-count bound (`#1212`).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption (`C : Finset (Fin n)`), pull-based, uniform strict-PPT word-port UC model, with
zero computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed. The `_of_syncBarrier` suffix marks the inherited synchronous-barrier and
implicit-broadcast stand-ins:

* **Synchronous barriers and implicit broadcast (`#1212`).** Inherits `authGMWHybridWord`'s
  monolithic `AuthGMWNetQ.finalizeWire` (branching directly on `i ∈ C` and implicitly relaying the
  input owner's `mpGMWPairLinIn` check) and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers
  plus shared write-once public transcript (`AuthGMWHybridState.pub`), together with
  `multiHComHybridWord`'s implicit non-equivocating authenticated broadcast
  (`MultiHComHybridWordState.pub`, not an explicit `fbc` subroutine) and `Finset.Nonempty`-gated
  synchronous abort (`MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`, no-op when
  `C = ∅`).
* **Local hybrid functionalities (`#1212`).** Slot `0` runs `multiHComWordProtocol` over
  `pairCount n` local ideal pairwise `fHCom2Word` sessions, and the remaining tail slots keep local
  ideal pairwise `fHComMulWord` sessions; realizing those functionalities from bit OT and replacing
  implicit broadcast with explicit `fbc` are separate steps under `#1212`.
* **Adversaries (`#5293`).** `authGMWWordOfHCom2ExecCutSource` inherits `SteadyAdversaryAdmissible`
  from `authGMWOfHCom2Source` (with `dummyAdversary` eligible definitionally via
  `authGMWOfHCom2Source_eligible_dummy`) to certify `SteadyAdversaryAdmissible.isPPT_compSim` for
  target eligibility in the witness and emulation theorems. By contrast,
  `execCap_authGMWWordProtocolOfHCom2_of_cost`, `isPPT_ideal_exec_authGMWWordOfHCom2_execCut`, and
  `isPPT_real_exec_authGMWWordOfHCom2_execCut` require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` (not `SteadyAdversaryAdmissible`).
* **Environments (`#10521`).** The uniform polynomial-time computable unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding iterated reply-feedback environments admitted by uncapped profiles.
* **Ideal endpoint.** Only word-state `fAuthGMWWord n cap` is targeted, matching
  `authGMWExecCutTarget`; abstract `fAuthGMW n cap` stores total functions on `ℕ` and carries no
  `WordCodec` or `IdealFunctionality.IsPPT` certificate.
* **Party count and capacity schedule.** `n ≥ 1` (`[NeZero n]`) is a fixed constant for ports,
  profiles, and strict-PPT theorems (at `n = 0`, no total party `WordPort` exists; at `n = 1`,
  `pairCount 1 = 0`, and `advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le` holds for
  all `n : ℕ` including `n = 0` and vanishes when `n = 0` or `cap κ = 0`). Re-exported ideal-side
  caps hold for arbitrary `cap : ℕ → ℕ`. Simulator certificates, real-side `ExecCap`, and closed
  output laws assume only `ComputableInPolyTime cap encUnary encNat` (admitting e.g.
  `cap κ = 2 ^ κ`, without `PolynomiallyBounded cap`); only the asymptotic witnesses and emulation
  additionally require `PolynomiallyBounded cap`.
* **Auxiliary input and computability.** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `authGMWWordOfHCom2ExecCutSource` is
  `noncomputable` (inheriting from `authGMWOfHCom2Source` and `authGMWOfHCom2RealNetPort`), while
  `authGMWSimWordOfHCom2`, `authGMWWordProtocolOfHCom2`, and `authGMWWordSimOfHCom2` are computable.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `authGMWSimWordOfHCom2`: composed straight-line dummy-adversary simulator
  `compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap)` for
  `authGMWWordProtocolOfHCom2 n cap` against `(fAuthGMWWord n cap).toProtocol`.
* `authGMWWordOfHCom2ExecCutSource`: `authGMWOfHCom2Source` restricted to environments with a
  polynomial-time computable unary `WordInterface.requestCost` bound (pairing with
  `authGMWExecCutTarget`, re-exported from `AuthGMWMultiParty.AuthGMWExecCut`, with dummy-adversary
  eligibility inherited definitionally from `authGMWOfHCom2Source_eligible_dummy`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `steadyAdversaryAdmissible_authGMWSimWordOfHCom2`, `authGMWSimWordOfHCom2_isPPT`: simulator
  steadiness and strict-PPT certificates.
* `advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le`: unconditional pointwise
  statistical distinguishing-advantage bound for `authGMWWordProtocolOfHCom2 n cap` against
  `(fAuthGMWWord n cap).toProtocol` with `compSim (authGMWSimWordOfHCom2 n cap) A`.
* `execCap_authGMWWordProtocolOfHCom2_of_cost`: real-side `Computational.ExecCap` under
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` alone (reusing `execCap_fAuthGMWWord_of_cost`
  and `execCap_fAuthGMWWord_compSim_of_cost` on the ideal side).
* `authGMWWordOfHCom2_execCut_dummy_witness_of_syncBarrier`,
  `authGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier`,
  `authGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier`: `Computational.Profile.execCut`
  witnesses and `Computational.EmulatesOn` for `(fAuthGMWWord n cap).toProtocol`.
* `isPPT_ideal_exec_authGMWWordOfHCom2_execCut`, `isPPT_real_exec_authGMWWordOfHCom2_execCut`:
  uniform closed strict-PPT output laws of the untruncated ideal and real executions without
  `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Section 6.1
  (pp. 58–62): UC realization and hybrid composition, adapted here to this library's
  static-corruption pull-based word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean-circuit evaluation context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Composed simulator and execution-capped source profile -/

/-- Library construction (no cited definition): composed straight-line dummy-adversary simulator
for `authGMWWordProtocolOfHCom2 n cap` against `(fAuthGMWWord n cap).toProtocol`, composing
`authGMWSimWord n cap` with the slot-`0` simulator `authGMWWordSimOfHCom2 n cap` (`#1212`). -/
@[expose] def authGMWSimWordOfHCom2 (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n) :=
  compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap)

/-- Library definition (no cited definition): `authGMWOfHCom2Source n control` restricted to
environments whose total `WordInterface.requestCost` on
`WordInterface.exec (authGMWPartyPort n) control` is at most a polynomial-time computable
unary-encoded function of `(1^κ, z)`, whatever replies they receive (`#1212`, `#5293`, `#10521`).
The `tester` predicate mentions neither the adversary, simulator, protocol, capacity schedule, nor
corruption set; `authGMWOfHCom2Source_eligible_dummy` establishes `dummyAdversary` eligibility
definitionally. -/
@[expose] noncomputable def authGMWWordOfHCom2ExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) Q R :=
  { authGMWOfHCom2Source n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Simulator certificates and pointwise statistical bound -/

/-- `authGMWSimWordOfHCom2 n cap` is `SteadyAdversaryAdmissible` against `authGMWIdealNetPort n`
whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat` (without
requiring `PolynomiallyBounded cap`). -/
theorem steadyAdversaryAdmissible_authGMWSimWordOfHCom2 (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (authGMWIdealNetPort n) (authGMWOfHCom2RealNetPort n)
      (authGMWSimWordOfHCom2 n cap) :=
  (steadyAdversaryAdmissible_authGMWWordSimOfHCom2 n hcap).compSim
    (steadyAdversaryAdmissible_authGMWSimWord n hcap)

/-- `authGMWSimWordOfHCom2 n cap` is uniform strict PPT over `authGMWIdealNetPort n` and
`authGMWOfHCom2RealNetPort n` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat` (without requiring `PolynomiallyBounded cap`). -/
theorem authGMWSimWordOfHCom2_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWSimWordOfHCom2 n cap).IsPPT (authGMWIdealNetPort n) (authGMWOfHCom2RealNetPort n) :=
  let ⟨cert, _⟩ := (steadyAdversaryAdmissible_authGMWSimWordOfHCom2 n hcap).steady
  ⟨cert⟩

/-- Intermediate step of `#1212` (retains the synchronous-barrier and implicit-broadcast stand-ins
of `authGMWHybridWord` and `multiHComHybridWord` over ideal pairwise `fHCom2Word` and
`fHComMulWord`; not ITM UC [Canetti2020]): for every `n : ℕ` (including `n = 0`), capacity schedule
`cap`, possibly unbounded adversary `A` and environment `Z`, static corruption set `C`, security
parameter `κ`, and auxiliary input `z`, `authGMWWordProtocolOfHCom2 n cap` under `A` is within
`n * authGMWMultiCap n cap κ * 2⁻¹ ^ (κ + 1)` plus
`cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` of `(fAuthGMWWord n cap).toProtocol`
under `compSim (authGMWSimWordOfHCom2 n cap) A`. -/
theorem advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le (n : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfHCom2 n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWSimWordOfHCom2 n cap) A) C Z κ z ≤
      ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
        (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage_compSim]
  have h1 := advantage_authGMWWordProtocolOfHCom2_compSim_le n cap (dummyAdversary n _ _) C
    (absorbAdversary C A Z) κ z
  rw [advantage_compSim_dummy] at h1
  exact (advantage_triangle (authGMWWordProtocolOfHCom2 n cap) (authGMWWordProtocol n cap)
      (fAuthGMWWord n cap).toProtocol (dummyAdversary n _ _) (authGMWWordSimOfHCom2 n cap)
      (authGMWSimWordOfHCom2 n cap) C (absorbAdversary C A Z) κ z).trans
    (add_le_add h1 (advantage_authGMWWord_compSim_le n cap (authGMWWordSimOfHCom2 n cap) C
      (absorbAdversary C A Z) κ z))

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and an environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (requiring neither `Environment.IsPPT` nor a call
bound), the untruncated real execution of `authGMWWordProtocolOfHCom2 n cap` (with the
synchronous-barrier, implicit-broadcast, and `(fHCom2Word, fHComMulWord)` model boundary of
`#1212`) carries full `Computational.ExecCap` (`#10521`). `PolynomiallyBounded cap` is not required;
`hcap` feeds `authGMWWordProtocolOfHCom2_isPPT`. -/
theorem execCap_authGMWWordProtocolOfHCom2_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2RealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2RealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWOfHCom2CompNetPort n) control
      (authGMWWordProtocolOfHCom2 n cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((authGMWWordProtocolOfHCom2_isPPT n hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)
        control hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fHComMulWord` (restrictions as in the module docstring, including
`SteadyAdversaryAdmissible` `#5293` and the polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
`compSim (authGMWSimWordOfHCom2 n cap) A` simulates every
`authGMWWordOfHCom2ExecCutSource`-eligible adversary `A` for every fixed `n ≥ 1` and every static
corruption set `C`, and carries full `Computational.ExecCap` into `authGMWExecCutTarget`. -/
theorem authGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) Q R}
    (hA : (authGMWWordOfHCom2ExecCutSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWWordOfHCom2ExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfHCom2 n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWSimWordOfHCom2 n cap) A) where
  eligible := ⟨hA.2.isPPT_compSim (authGMWSimWordOfHCom2_isPPT n hcap), trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_compSim_of_cost n cap (authGMWSimWordOfHCom2_isPPT n hcap) hA.1
      hA.2.requestCostBounded C Z hZ.2⟩
  close C Z _ draw _ := by
    have _ := authGMWMultiCap_polynomiallyBounded n hpoly
    have _ : Negligible (fun κ => authGMWWordErr n cap κ) := negligible_authGMWWordErr n hpoly
    negligible using fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le n cap A C Z κ z).trans
        (add_le_add le_rfl (corruptErr_le_authGMWWordErr cap C κ))

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fHComMulWord` (restrictions as in the module docstring, including the
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
`authGMWSimWordOfHCom2 n cap` simulates `dummyAdversary` for every fixed `n ≥ 1` and every static
corruption set `C`, and carries full `Computational.ExecCap` into `authGMWExecCutTarget`. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem authGMWWordOfHCom2_execCut_dummy_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)
      (authGMWWordOfHCom2ExecCutSource n (authGMWOfHCom2RealNetPort n))
      (authGMWExecCutTarget n cap (authGMWOfHCom2RealNetPort n))
      (authGMWWordProtocolOfHCom2 n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n))
      (authGMWSimWordOfHCom2 n cap) :=
  ⟨⟨authGMWSimWordOfHCom2_isPPT n hcap, trivial⟩,
    fun C Z hZ =>
      ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap (authGMWSimWordOfHCom2_isPPT n hcap) C Z hZ.2⟩,
    fun C Z hZ =>
      ((authGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier n hcap hpoly _
        (authGMWOfHCom2Source_eligible_dummy n)).close C Z hZ).trans
        (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fHComMulWord` (restrictions as in the module docstring, including
`SteadyAdversaryAdmissible` `#5293` and the polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fAuthGMWWord n cap).toProtocol` by `authGMWWordProtocolOfHCom2 n cap` into
`authGMWExecCutTarget`, for every fixed `n ≥ 1`, every static corruption set `C`, every control
port, and every polynomially bounded, polynomial-time computable (`encUnary` to binary `encNat`)
`cap`. -/
theorem authGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWWordOfHCom2ExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfHCom2 n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier n hcap hpoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fAuthGMWWord n cap).toProtocol` with `compSim (authGMWSimWordOfHCom2 n cap) A` (`#1212`, `#5293`,
`#10521`). Proved by absorbing `A` into `Z` along `exec_compSim` via
`Environment.IsPPT.absorbAdversary_of_reachable` and applying `isPPT_exec_of_reachable` to
`authGMWSimWordOfHCom2 n cap`, so `compSim (authGMWSimWordOfHCom2 n cap) A` itself need not be
strict PPT. `PolynomiallyBounded cap` is not required. -/
theorem isPPT_ideal_exec_authGMWWordOfHCom2_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2RealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2RealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord n cap).toProtocol (compSim (authGMWSimWordOfHCom2 n cap) A) C Z κ z) :=
  have hS := authGMWSimWordOfHCom2_isPPT n hcap
  have hcaps := execCap_fAuthGMWWord_of_cost n cap hS C _
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)
      control hcostA C Z hcost)
  (isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (fAuthGMWWord_isPPT n hcap).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2).congr fun κ z =>
      congrArg ProbComp.eval (exec_compSim _ _ _ _ _ κ z).symm

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`authGMWWordProtocolOfHCom2 n cap` with `A` (synchronous-barrier, implicit-broadcast,
`(fHCom2Word, fHComMulWord)` hybrid model of `#1212`, `#5293`, `#10521`). `PolynomiallyBounded cap`
is not required. -/
theorem isPPT_real_exec_authGMWWordOfHCom2_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2RealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2RealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2 n cap) A C Z κ z) :=
  have hcaps := execCap_authGMWWordProtocolOfHCom2_of_cost n hcap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfHCom2_isPPT n hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
