/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCutProtocolBridge
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OTExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped `Profile.execCut` Hardening for `hComMulWordProtocolOfHCom2`

`HComMulWordOfHCom2.lean` emulates `fHComMulWord` by `hComMulWordProtocolOfHCom2` over ideal
two-party homomorphic commitments `fHCom2Word` and ideal string oblivious transfer `fMulOTWord`
into the uncapped target `hComMulTarget`, which imposes no `Computational.ExecCap` on the
untruncated ideal execution (`#10521`). This module hardens that asymptotic emulation into the
canonical `Computational.Profile.execCut` target for `(fHComMulWord cap).toProtocol` (definitionally
equal to `hComMulExecCutTarget` in `HComMulWordOfHCom2OTExecCut.lean`, written out directly so the
downstream bit-OT string-OT layer stays out of this module's public imports), proves a
schedule-independent real-side `Computational.ExecCap`, and certifies uniform strict-PPT output laws
(`IsPPT encBool`) for both untruncated closed executions (`#1212`, `#10521`).

## Where the caps and closeness come from

* **Ideal `Computational.ExecCap`.** `fHComMulWord` echoes queried slot indices, index lists, and
  stored multiplication metadata, so it is not globally `Machine.IsReplyBounded`. Reusing
  `execCap_fHComMulWord_of_cost` (via a private import of `HComMulWordOfHCom2OTExecCut.lean`) gives
  full ideal-side `Computational.ExecCap` for every strict-PPT, `AdversaryRequestCostBounded`
  simulator and every environment with a polynomial-time computable unary
  `WordInterface.requestCost` bound, for arbitrary `cap : ℕ → ℕ`. Here
  `hComMulWordSimOfHCom2` obtains its request-cost bound by composing
  `steadyAdversaryAdmissible_hComMulSimWord` and
  `steadyAdversaryAdmissible_hComMulWordSlotSimOfHCom2` via
  `SteadyAdversaryAdmissible.requestCostBounded` and `AdversaryRequestCostBounded.compSim`.
* **Environment restriction.** A strict-PPT certificate bounds a reply only relative to the incoming
  request and stored state, so an environment feeding replies back as requests can double their
  length in each round. `hComMulWordOfHCom2ExecCutSource` therefore replaces the `tester` of
  `hComMulOfHCom2Source` by a polynomial-time computable unary-encoded (hence polynomially bounded)
  bound on the environment's total `WordInterface.requestCost` over
  `WordInterface.exec hcomMulPartyPort control` (definitionally equal to `HasPolyRequestCost`,
  written out directly so `Concrete.lean` stays a private import). The predicate depends only on the
  environment and mentions neither the adversary, simulator, protocol, capacity schedule, nor
  corruption set.
* **Schedule-independent real `Computational.ExecCap`.**
  `execCap_hComMulWordProtocolOfHCom2_of_cost` transports the environment's request-cost bound
  through any strict-PPT `AdversaryRequestCostBounded` adversary via
  `hasPolyRequestCost_absorbAdversary` and applies
  `exists_repliesFitOn_of_hComMulWordProtocolOfHCom2_empty` (from
  `HComMulWordExecCutProtocolBridge.lean`). It holds for every capacity schedule `cap : ℕ → ℕ`
  without any computability or `PolynomiallyBounded` assumption on `cap`, and requires neither
  `SteadyAdversaryAdmissible` nor `Environment.IsPPT`.
* **Closed strict-PPT output laws.** Both `isPPT_ideal_exec_hComMulWordOfHCom2_execCut` and
  `isPPT_real_exec_hComMulWordOfHCom2_execCut` assume only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on the adversary (neither `SteadyAdversaryAdmissible` nor
  `PolynomiallyBounded` on `cap`). On the ideal side, absorbing the adversary into the environment
  along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary` lets `isPPT_exec_of_reachable` run directly on
  `hComMulWordSimOfHCom2`, so `compSim (hComMulWordSimOfHCom2 cap) A` itself need not be strict PPT.

The protocol `hComMulWordProtocolOfHCom2`, simulators `hComMulWordSimOfHCom2` and
`compSim (hComMulWordSimOfHCom2 cap) A`, and pointwise statistical error `hComMulOfHCom2Err`
(tightening to `mulExtCap cap κ * 2⁻¹ ^ κ` when `(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`) are unchanged
from `HComMulWordOfHCom2.lean`. Unlike the bit-OT layers, no call-count bound is needed at
`C = {1}`.

## Model boundary and scope

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with no computational
hardness assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Hybrid functionalities and inline checks (`#1212`):** `fHCom2Word` (at capacity
  `extCap (mulExtCap cap)` on session `0`, inside `comAndWordProtocol`) and `fMulOTWord` (at string
  width `mulOTLen` on session `1`) remain ideal. `comAndHybridWord` retains the authenticated
  proof-announcement check of `ComAndNetQ.sendChallenge`, the challenge deliveries of both
  `comAndHybridWord` and `hComMulHybridWord` accept adversary-supplied bit lists, and
  `MulNetQ.abortParty` allows selective per-party abort.
* **Adversaries (`#5293`):** `hComMulWordOfHCom2ExecCutSource` retains `SteadyAdversaryAdmissible`
  from `hComMulOfHCom2Source` (so `hComMulOfHCom2Source_eligible_dummy` applies definitionally) to
  discharge `isPPT_compSim_hComMulWordSimOfHCom2` for target eligibility in
  `hComMulWordOfHCom2_execCut_admissible_witness` and
  `hComMulWordOfHCom2_emulatesOn_execCut_admissible`: `comAndSimWordHandle` returns stored challenge
  lists and proof announcements without re-checking their length on arbitrary off-trace states, and
  `hComMulSimWord` returns state-dependent `HComAndWordState.stepBackdoor` replies, so
  `hComMulWordSimOfHCom2` has no state-independent reply bound. By contrast,
  `execCap_hComMulWordProtocolOfHCom2_of_cost`, `hComMulWordOfHCom2_execCut_dummy_witness`,
  `isPPT_ideal_exec_hComMulWordOfHCom2_execCut`, and `isPPT_real_exec_hComMulWordOfHCom2_execCut`
  take no `SteadyAdversaryAdmissible` hypothesis.
* **Environments (`#10521`):** the unary `WordInterface.requestCost` bound holds over every sequence
  of oracle replies, not only reachable ones, excluding reply-feedback strict-PPT environments
  admitted by `hComMulOfHCom2Source`.
* **Ideal endpoint and concrete emulation:** only the word-state `fHComMulWord` endpoint is
  targeted; the abstract `fHComMul` stores function-valued `HComMulState.mulSlots` and carries no
  `WordCodec` or `IdealFunctionality.IsPPT` certificate (its execution law agrees with
  `fHComMulWord` via `eval_exec_fHComMulWord_eq`). Uncapped `Computational.RuntimeBudget`-indexed
  concrete emulation remains in `HComMulWordOfHCom2.lean`.
* **Capacity schedule:** `execCap_hComMulWordProtocolOfHCom2_of_cost` (like
  `execCap_fHComMulWord_of_cost`) holds for every `cap : ℕ → ℕ`, including non-computable and
  super-exponential schedules. Both closed output-law theorems assume only
  `ComputableInPolyTime cap encUnary encNat` (admitting super-polynomial schedules such as
  `2 ^ κ`, without `PolynomiallyBounded`). Only the asymptotic witness and emulation theorems
  additionally require `PolynomiallyBounded cap` for `negligible_hComMulOfHCom2Err`.
* **Auxiliary input and computability:** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers (`IsPPTOn encUnary encBits`) rather than non-uniform advice.
  `hComMulWordOfHCom2ExecCutSource` is `noncomputable` (inheriting from `hComMulOfHCom2Source` and
  `hComMulOfHCom2RealNetPort`), and `hComMulWordProtocolOfHCom2` and `hComMulWordSimOfHCom2` are
  declared inside a `noncomputable section` in `HComMulWordOfHCom2.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2ExecCutSource`: `hComMulOfHCom2Source` with its
  `tester` replaced by a simulator-, adversary-, protocol-, capacity-, and
  corruption-set-independent polynomial-time computable unary `WordInterface.requestCost` bound.

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_hComMulWordProtocolOfHCom2_of_cost`: real-side
  `Computational.ExecCap` for arbitrary `cap : ℕ → ℕ` under `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` alone.
* `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2_emulatesOn_execCut_admissible`: asymptotic
  `Computational.Witness`es and `Computational.EmulatesOn` into `Computational.Profile.execCut` for
  `(fHComMulWord cap).toProtocol` across all four static corruption sets `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_hComMulWordOfHCom2_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_hComMulWordOfHCom2_execCut`: uniform closed strict-PPT
  output laws (`IsPPT encBool`) of the untruncated ideal and real executions under `Adversary.IsPPT`
  and `AdversaryRequestCostBounded`, without `SteadyAdversaryAdmissible` or `PolynomiallyBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and composition in the hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped source profile -/

/-- Library definition (no cited definition): `hComMulOfHCom2Source control` restricted to
environments whose total `WordInterface.requestCost` on
`WordInterface.exec hcomMulPartyPort control` is bounded by a uniform polynomial-time computable
unary-encoded (hence polynomially bounded) function of `(1^κ, z)`, whatever replies they receive
(`#10521`, `#5293`). It retains `SteadyAdversaryAdmissible` on adversaries (so
`hComMulOfHCom2Source_eligible_dummy` applies definitionally) and keeps the `tester` independent of
the adversary, simulator, protocol, capacity schedule, and corruption set. -/
@[expose] noncomputable def hComMulWordOfHCom2ExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R :=
  { hComMulOfHCom2Source control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-! ### 2. Schedule-independent real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and an environment `Z` of polynomially bounded unary-computable
`WordInterface.requestCost` (not requiring `Environment.IsPPT`), the untruncated real execution of
`hComMulWordProtocolOfHCom2 cap` carries full `Computational.ExecCap` for an arbitrary capacity
schedule `cap : ℕ → ℕ` (no computability or `PolynomiallyBounded` hypothesis on `cap`) across every
static corruption set (`#10521`, `#5293`). -/
theorem execCap_hComMulWordProtocolOfHCom2_of_cost (cap : ℕ → ℕ) {Q R : Type}
    {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R}
    (hA : A.IsPPT hComMulOfHCom2RealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComMulOfHCom2RealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomMulPartyPort hComMulOfHCom2CompNetPort control
      (hComMulWordProtocolOfHCom2 cap) A C Z := by
  obtain ⟨B, hB, hZ⟩ := hasPolyRequestCost_absorbAdversary hcomMulPartyPort
    hComMulOfHCom2RealNetPort control hAcost C Z hcost
  obtain ⟨c₁, d₁, hfit⟩ := exists_repliesFitOn_of_hComMulWordProtocolOfHCom2_empty cap
  refine ⟨(hA.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost,
    fun e => 4 * B (e.secParam, e.aux) + 2 * e.secParam + c₁ * (e.secParam + 1) ^ d₁ + 56,
    by realize_ppt, fun e _ _ sO _ hs₀ =>
      hfit (absorbAdversary C A Z e.secParam e.aux) hs₀ (hZ e.secParam e.aux) sO⟩

/-! ### 3. Emulation into the execution-capped target -/

private theorem hComMulWordSimOfHCom2_requestCostBounded {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    AdversaryRequestCostBounded hcomMulIdealNetPort hComMulOfHCom2RealNetPort
      (hComMulWordSimOfHCom2 cap) :=
  (steadyAdversaryAdmissible_hComMulSimWord hcap).requestCostBounded.compSim
    (steadyAdversaryAdmissible_hComMulWordSlotSimOfHCom2 hcap).requestCostBounded

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fHCom2Word` and `fMulOTWord`, with the inline proof-announcement check of
`ComAndNetQ.sendChallenge`, adversary-supplied challenge bit lists, and polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `hComMulWordSimOfHCom2 cap` itself simulates
`dummyAdversary` across all four static corruption sets and carries full `Computational.ExecCap`
into `Computational.Profile.execCut` for `(fHComMulWord cap).toProtocol`. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem hComMulWordOfHCom2_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomMulPartyPort hComMulOfHCom2RealNetPort
      (hComMulWordOfHCom2ExecCutSource hComMulOfHCom2RealNetPort)
      (Computational.Profile.execCut hcomMulPartyPort hcomMulBackPort hComMulOfHCom2RealNetPort
        (fHComMulWord cap).toProtocol)
      (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 HComMulOfHCom2RealQ HComMulOfHCom2RealR)
      (hComMulWordSimOfHCom2 cap) :=
  (hComMulWordOfHCom2DummyWitness hcap hcapPoly).mono id (fun _ _ hZ => ⟨hZ.1, trivial⟩)
    fun C Z hZ _ => ⟨hZ.1, execCap_fHComMulWord_of_cost cap
      (hComMulWordSimOfHCom2_isPPT hcap)
      (hComMulWordSimOfHCom2_requestCostBounded hcap) C Z hZ.2⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fHCom2Word` and `fMulOTWord`, with the inline proof-announcement check of
`ComAndNetQ.sendChallenge`, adversary-supplied challenge bit lists, `SteadyAdversaryAdmissible`
adversaries `#5293`, and polynomial-time unary environment `WordInterface.requestCost` bound
`#10521`; neither `Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC
[Canetti2020]): asymptotic `Computational.Witness` pairing every
`hComMulWordOfHCom2ExecCutSource`-eligible adversary `A` with
`compSim (hComMulWordSimOfHCom2 cap) A` into `Computational.Profile.execCut` for
`(fHComMulWord cap).toProtocol` across all four static corruption sets. -/
theorem hComMulWordOfHCom2_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R}
    (hA : (hComMulWordOfHCom2ExecCutSource control).Eligible control A) :
    Computational.Witness hcomMulPartyPort control
      (hComMulWordOfHCom2ExecCutSource control)
      (Computational.Profile.execCut hcomMulPartyPort hcomMulBackPort control
        (fHComMulWord cap).toProtocol)
      (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2 cap) A) :=
  ((hComMulWordOfHCom2_concreteWitness hcap control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_hComMulOfHCom2Err hcapPoly).mono id (fun _ _ hZ => ⟨hZ.1, trivial⟩)
    fun C Z hZ _ => ⟨hZ.1, execCap_fHComMulWord_of_cost cap
      (isPPT_compSim_hComMulWordSimOfHCom2 hcap hA.2)
      ((hComMulWordSimOfHCom2_requestCostBounded hcap).compSim hA.2.requestCostBounded) C Z hZ.2⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fHCom2Word` and `fMulOTWord`, with the inline proof-announcement check of
`ComAndNetQ.sendChallenge`, adversary-supplied challenge bit lists, `SteadyAdversaryAdmissible`
adversaries `#5293`, and polynomial-time unary environment `WordInterface.requestCost` bound
`#10521`; neither `Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC
[Canetti2020]): uniform strict-PPT emulation of `(fHComMulWord cap).toProtocol` by
`hComMulWordProtocolOfHCom2 cap` from `hComMulWordOfHCom2ExecCutSource control` into
`Computational.Profile.execCut` across all four static corruption sets `C : Finset (Fin 2)` and
every control port. -/
theorem hComMulWordOfHCom2_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control
      (hComMulWordOfHCom2ExecCutSource control)
      (Computational.Profile.execCut hcomMulPartyPort hcomMulBackPort control
        (fHComMulWord cap).toProtocol)
      (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol :=
  fun _ hA => ⟨_, hComMulWordOfHCom2_execCut_admissible_witness hcap hcapPoly control hA⟩

/-! ### 4. Uniform strict-PPT closed execution laws -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fHComMulWord cap).toProtocol` with `compSim (hComMulWordSimOfHCom2 cap) A`, across every static
corruption set (`#1212`, `#10521`, `#5293`; not ITM UC [Canetti2020]). `PolynomiallyBounded cap` is
not required. -/
theorem isPPT_ideal_exec_hComMulWordOfHCom2_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R}
    (hA : A.IsPPT hComMulOfHCom2RealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComMulOfHCom2RealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComMulInput HComMulOutput Q R}
    (hZ : Z.IsPPT hcomMulPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z =>
      exec (fHComMulWord cap).toProtocol (compSim (hComMulWordSimOfHCom2 cap) A) C Z κ z := by
  have hS := hComMulWordSimOfHCom2_isPPT hcap
  have hcaps := execCap_fHComMulWord_of_cost cap hS
    (hComMulWordSimOfHCom2_requestCostBounded hcap) C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary hcomMulPartyPort hComMulOfHCom2RealNetPort control
      hAcost C Z hcost)
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomMulIn)
    (fHComMulWord_isPPT hcap).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2).congr fun κ z => by rw [exec_compSim]

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`hComMulWordProtocolOfHCom2 cap` with `A`, across every static corruption set (`#1212`, `#10521`,
`#5293`; not ITM UC [Canetti2020]). `PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_hComMulWordOfHCom2_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R}
    (hA : A.IsPPT hComMulOfHCom2RealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComMulOfHCom2RealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComMulInput HComMulOutput Q R}
    (hZ : Z.IsPPT hcomMulPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z => exec (hComMulWordProtocolOfHCom2 cap) A C Z κ z :=
  have hcaps := execCap_hComMulWordProtocolOfHCom2_of_cost cap hA hAcost C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomMulIn)
    (hComMulWordProtocolOfHCom2_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
