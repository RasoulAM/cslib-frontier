/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OTExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls

/-!
# Execution-Capped `Profile.execCut` Hardening for `hComMulWordProtocolOfBitOT`

`AuthGMWFromHComAnd.HComMulWordOfBitOT` emulates `fHComMulWord cap` by
`hComMulWordProtocolOfBitOT cap` directly over 1-out-of-2 bit OT `fot Bool` (including
`(fot Bool).embedPair 1 0 _`) into the uncapped targets `hComMulTarget` and `hComMulCallTarget`,
which impose no `Computational.ExecCap` on the untruncated ideal execution (`#10521`). This module
hardens that emulation into the shared `Computational.Profile.execCut` target
`hComMulExecCutTarget` (and its call-indexed counterpart `hComMulExecCutCallTarget`, both publicly
re-exported from `AuthGMWFromHComAnd.HComMulWordOfHCom2OTExecCut`) and certifies uniform strict-PPT
output laws (`IsPPT encBool`) for both untruncated closed executions (`#1212`, `#10521`).

## Where the caps and closeness come from

* **Ideal `ExecCap`.** `fHComMulWord cap` echoes queried slot indices, index lists, and stored
  proof/multiplication metadata, so it is not globally reply-bounded. Reusing
  `execCap_fHComMulWord_of_cost` (from `AuthGMWFromHComAnd.HComMulWordOfHCom2OTExecCut`) supplies
  full ideal-side `Computational.ExecCap` for every strict-PPT, `AdversaryRequestCostBounded`
  simulator against any environment with a polynomial-time computable unary
  `WordInterface.requestCost` bound. Here `hComMulWordSimOfBitOT cap` gets its request-cost bound
  from `steadyAdversaryAdmissible_hComMulWordSimOfBitOT` and
  `SteadyAdversaryAdmissible.requestCostBounded`, and `compSim (hComMulWordSimOfBitOT cap) A`
  composes it with `A` via `AdversaryRequestCostBounded.compSim`.
* **Environment restriction and `AdversaryCap`.** A strict-PPT certificate bounds a reply only
  relative to the incoming request and stored state, so an environment feeding replies back as
  requests can double their length in each round. `hComMulWordOfBitOTExecCutSource` therefore
  replaces the `tester` of `hComMulOfBitOTSource` by a polynomial-time computable unary-encoded
  (hence polynomially bounded) bound on the environment's total `WordInterface.requestCost` over
  `WordInterface.exec hcomMulPartyPort control` (definitionally equal to `HasPolyRequestCost`,
  written out directly so `UC.PPT.Concrete` stays a private import). The condition depends only on
  the environment and mentions neither the adversary, simulator, protocol, capacity schedule, nor
  corruption set.
* **Real `ExecCap`.** On the real side, `execCap_hComMulWordProtocolOfBitOT_of_cost` transports the
  environment's request-cost bound through any strict-PPT `AdversaryRequestCostBounded` adversary
  via `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `hComMulWordProtocolOfBitOT_isPPT`, requiring neither `SteadyAdversaryAdmissible`, nor
  `Environment.IsPPT`, nor a call bound.
* **Concrete and asymptotic closeness without a separate `C = {1}` call bound.**
  `hComMulWordOfBitOTExecCutCallSource` indexes concrete emulation by the external-query count
  `ProbOracleComp.IsQueryBounded` (private coins uncharged) at `C = {1}`. Coin fixing
  (`exists_isQueryBounded_env_advantage_le`) reduces each absorbed run to a deterministic-coin
  program with the same total-call bound (`OracleComp.IsQueryBounded`) without lowering `advantage`,
  discharging `advantage_hComMulWordProtocolOfBitOT_dummy_le` in
  `hComMulWordOfBitOT_execCut_concreteWitness` (while `C ≠ {1}` uses
  `advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact` with no call bound). For asymptotic
  emulation, `hasPolyRequestCost_absorbAdversary` and
  `exists_polynomiallyBounded_calls_of_requestCost` extract a polynomially bounded external-call
  schedule across the support of every uniform strict-PPT auxiliary-input sampler, so
  `hComMulWordOfBitOTExecCutSource` drops the `C = {1}` `Environment.PolyBounded` clause of
  `hComMulOfBitOTSource` across all four static corruption sets.
* **Closed strict-PPT output laws.** Both `isPPT_ideal_exec_hComMulWordOfBitOT_execCut` and
  `isPPT_real_exec_hComMulWordOfBitOT_execCut` require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on `A` (neither `SteadyAdversaryAdmissible` nor a call bound). On
  the ideal side, rewriting along `exec_compSim` absorbs `A` into `Z` via
  `Environment.IsPPT.absorbAdversary_of_reachable` and `hasPolyRequestCost_absorbAdversary`, so
  `compSim (hComMulWordSimOfBitOT cap) A` itself need not be strict PPT.

The protocol `hComMulWordProtocolOfBitOT`, simulators `hComMulWordSimOfBitOT` and
`compSim (hComMulWordSimOfBitOT cap) A`, and statistical error `hComMulOfBitOTTotalErr` are
unchanged from `AuthGMWFromHComAnd.HComMulWordOfBitOT` (with `hComMulOfBitOTErr` when
`(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C`, and `mulExtCap cap κ * 2⁻¹ ^ κ` when
`(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`; no exact simulation is claimed).

## Model boundary and scope

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C ∈ {∅, {0}, {1}, {0, 1}}`), pull-based, uniform strict-PPT word-port UC model, with no
computational hardness assumption. No equivalence with interactive Turing machine UC [Canetti2020]
is claimed.

* **Hybrid functionality and inline channels (`#1212`):** the only remaining ideal subroutine is
  local (non-global) 1-out-of-2 bit OT `fot Bool` (across nested dynamic-SID sessions in
  `hComBitOTWordProtocol` and `dynStringOTWordProtocol`, plus the party-swapped
  `(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT in session `1` of `hCom2BitOTWordProtocol`; no OT
  reversal, and no ideal commitment or string-OT functionality remains). Authenticated channels in
  `hComHybrid0Word`, `stringOTHybrid`, and `comAndHybridWord` are modeled inline, and the challenge
  deliveries of `comAndHybridWord` and `hComMulHybridWord` accept adversary-supplied bit lists.
* **Adversaries (`#5293`):** `hComMulWordOfBitOTExecCutSource` (and
  `hComMulWordOfBitOTExecCutCallSource`) retains `SteadyAdversaryAdmissible` from
  `hComMulOfBitOTSource` so `isPPT_compSim_hComMulWordSimOfBitOT` proves target eligibility
  (`hComMulOfBitOTSource_eligible_dummy` applies definitionally to `dummyAdversary`). The standalone
  real-side `ExecCap` and both closed output-law theorems drop steadiness and require only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded`.
* **Environments (`#10521`):** the unary `WordInterface.requestCost` bound holds over every sequence
  of oracle replies, not only reachable ones, excluding reply-feedback strict-PPT environments
  admitted by `hComMulOfBitOTSource`. At `C = {1}`, `hComMulWordOfBitOTExecCutSource` is
  incomparable with `hComMulOfBitOTSource`: it excludes reply-feedback environments even when
  call-bounded, while dropping the `z`-independent `Environment.PolyBounded` clause so environments
  whose query or private-coin count scales polynomially with `z.length` are admitted.
* **Ideal endpoint:** only the word-state `fHComMulWord cap` is targeted, matching
  `hComMulExecCutTarget`; the abstract functionality `fHComMul cap` stores function-valued
  `HComMulState.mulSlots` and carries no `WordCodec` or `IdealFunctionality.IsPPT` certificate (its
  execution law agrees with `fHComMulWord cap` via `eval_exec_fHComMulWord_eq`).
* **Capacity schedule:** all theorems in this module assume
  `ComputableInPolyTime cap encUnary encUnary` (which implies `PolynomiallyBounded cap`, so no
  separate growth hypothesis is taken). Unlike `hComMulWordProtocolOfHCom2OT`, the inner
  `hCom2BitOTWordProtocol` uses strings of length `extCap (mulExtCap cap) κ + κ` and setup
  challenges of `κ` strings of length `extCap (mulExtCap cap) κ`, so super-polynomial `cap` is
  excluded; `execCap_hComMulWordProtocolOfBitOT_of_cost` assumes unary-to-unary polynomial-time
  computability to invoke `hComMulWordProtocolOfBitOT_isPPT`, matching
  `execCap_hCom2BitOTWordProtocol_of_cost` (the re-exported ideal-side
  `execCap_fHComMulWord_of_cost` remains unconditional in `cap`).
* **Auxiliary input and computability:** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers (`IsPPTOn encUnary encBits`) rather than non-uniform advice.
  `hComMulWordOfBitOTExecCutSource` is `noncomputable` (inheriting from `hComMulOfBitOTSource` and
  `hComMulOfBitOTRealNetPort`), and `hComMulWordProtocolOfBitOT` and `hComMulWordSimOfBitOT` are
  declared in a `noncomputable section` in `AuthGMWFromHComAnd.HComMulWordOfBitOT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOTExecCutSource`: `hComMulOfBitOTSource` with its
  `tester` replaced by a simulator-, adversary-, protocol-, capacity-, and
  corruption-set-independent polynomial-time computable unary `WordInterface.requestCost` bound
  (paired with `Cslib.Crypto.Protocols.UC.hComMulExecCutTarget`).
* `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOTExecCutCallSource`: call-indexed concrete source
  profile pairing `hComMulWordOfBitOTExecCutSource` tests with an external-call bound
  (`ProbOracleComp.IsQueryBounded`) at `C = {1}` (paired with
  `Cslib.Crypto.Protocols.UC.hComMulExecCutCallTarget`).

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_hComMulWordProtocolOfBitOT_of_cost`: real-side
  `Computational.ExecCap` under `Adversary.IsPPT` and `AdversaryRequestCostBounded` (reusing
  `Cslib.Crypto.Protocols.UC.execCap_fHComMulWord_of_cost` on the ideal side).
* `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_execCut_concreteEmulates`: call-indexed concrete
  emulation into `hComMulExecCutCallTarget` with error `hComMulOfBitOTTotalErr cap`.
* `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_emulatesOn_execCut_admissible`: asymptotic
  `Computational.Profile.execCut` witnesses and emulation into `hComMulExecCutTarget` across all
  four static corruption sets `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_hComMulWordOfBitOT_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_hComMulWordOfBitOT_execCut`: uniform closed strict-PPT
  output laws (`IsPPT encBool`) of the untruncated ideal and real executions under `Adversary.IsPPT`
  and `AdversaryRequestCostBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and composition in the hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface context.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped source profiles -/

/-- Library definition (no cited definition): `hComMulOfBitOTSource control` with its `tester`
replaced by a uniform polynomial-time computable unary-encoded (hence polynomially bounded) bound on
the environment's total `WordInterface.requestCost` over
`WordInterface.exec hcomMulPartyPort control`, whatever replies it receives (`#10521`, `#5293`). It
retains `SteadyAdversaryAdmissible` on adversaries (so `hComMulOfBitOTSource_eligible_dummy` applies
definitionally), drops the `C = {1}` `Environment.PolyBounded` clause, and keeps the `tester`
independent of the adversary, simulator, protocol, capacity schedule, and corruption set. -/
@[expose] noncomputable def hComMulWordOfBitOTExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R :=
  { hComMulOfBitOTSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): `hComMulWordOfBitOTExecCutSource control` indexed by
the number of external calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged) that the
environment and adversary make together at `C = {1}` (`#10521`, `#5293`). -/
@[expose] def hComMulWordOfBitOTExecCutCallSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R ℕ where
  adversary := (hComMulWordOfBitOTExecCutSource control).Eligible control
  tester κ q A C Z draw :=
    (hComMulWordOfBitOTExecCutSource control).Tests hcomMulPartyPort control A C Z ∧
      (((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) ∨
        ∀ z ∈ (draw κ).eval.support,
          ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q)

/-! ### 2. Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and an environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (requiring neither `Environment.IsPPT` nor a call
bound), the untruncated real execution of `hComMulWordProtocolOfBitOT cap` carries full
`Computational.ExecCap` across every static corruption set (`#10521`, `#5293`). The premise `hcap`
supplies `hComMulWordProtocolOfBitOT_isPPT`; the ideal-side counterpart is
`execCap_fHComMulWord_of_cost`. -/
theorem execCap_hComMulWordProtocolOfBitOT_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R}
    (hA : A.IsPPT hComMulOfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComMulOfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomMulPartyPort hComMulOfBitOTCompNetPort control
      (hComMulWordProtocolOfBitOT cap) A C Z :=
  ⟨(hA.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost,
    ((hComMulWordProtocolOfBitOT_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex hcomMulIn)).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary hcomMulPartyPort hComMulOfBitOTRealNetPort control
        hAcost C Z hcost)⟩

/-! ### 3. Concrete and asymptotic emulation into the execution-capped target -/

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over local ideal `fot Bool` with inline authenticated channels and adversary-supplied
challenge bit lists; `SteadyAdversaryAdmissible` adversaries `#5293`, polynomial-time unary
environment `WordInterface.requestCost` bound and external-call index at `C = {1}` `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteWitness` into `hComMulExecCutCallTarget cap control`, pairing every eligible
adversary `A` with `compSim (hComMulWordSimOfBitOT cap) A` and error `hComMulOfBitOTTotalErr cap`.
-/
theorem hComMulWordOfBitOT_execCut_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R}
    (hA : (hComMulWordOfBitOTExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness (hComMulWordOfBitOTExecCutCallSource control)
      (hComMulExecCutCallTarget cap control) (hComMulWordProtocolOfBitOT cap)
      (fHComMulWord cap).toProtocol A (compSim (hComMulWordSimOfBitOT cap) A)
      (fun _ q => q) (hComMulOfBitOTTotalErr cap) where
  eligible := ⟨isPPT_compSim_hComMulWordSimOfBitOT hcap hA.2, trivial⟩
  carry _ _ C Z _ h :=
    ⟨h.1.1, execCap_fHComMulWord_of_cost cap
      (isPPT_compSim_hComMulWordSimOfBitOT hcap hA.2)
      ((steadyAdversaryAdmissible_hComMulWordSimOfBitOT hcap).requestCostBounded.compSim
        hA.2.requestCostBounded) C Z h.1.2⟩
  bound κ q C Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.2.elim
      (fun hC => (advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact cap A hC Z κ z).trans
        (le_add_of_nonneg_right zero_le))
      fun hq => by
        change advantage _ _ A _ C Z κ z ≤ _
        rw [advantage_compSim]
        obtain ⟨prog, hprog, hle⟩ :=
          exists_isQueryBounded_env_advantage_le _ _ _ _ C _ (hq z hz)
        exact hle.trans (advantage_hComMulWordProtocolOfBitOT_dummy_le cap C
          (fun _ _ => prog) κ q z hprog)

/-- Intermediate step toward `#1212` (same model boundary as
`hComMulWordOfBitOT_execCut_concreteWitness`: local ideal `fot Bool`, inline authenticated channels,
static corruption, `SteadyAdversaryAdmissible` `#5293`, unary `WordInterface.requestCost` bound and
external-call index at `C = {1}` `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `Computational.ConcreteEmulates` of
`(fHComMulWord cap).toProtocol` by `hComMulWordProtocolOfBitOT cap` into
`hComMulExecCutCallTarget cap control`, with error `hComMulOfBitOTTotalErr cap` uniform in the
adversary. -/
theorem hComMulWordOfBitOT_execCut_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComMulWordOfBitOTExecCutCallSource control)
      (hComMulExecCutCallTarget cap control) (hComMulWordProtocolOfBitOT cap)
      (fHComMulWord cap).toProtocol (fun _ q => q) (hComMulOfBitOTTotalErr cap) :=
  fun _ hA => ⟨_, hComMulWordOfBitOT_execCut_concreteWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over local ideal `fot Bool` with inline authenticated channels and adversary-supplied
challenge bit lists; `SteadyAdversaryAdmissible` adversaries `#5293` and polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): asymptotic `Computational.Witness` pairing
every `hComMulWordOfBitOTExecCutSource`-eligible adversary `A` with
`compSim (hComMulWordSimOfBitOT cap) A` into `hComMulExecCutTarget cap control` across all four
static corruption sets, with no separate call-bound clause at `C = {1}`. -/
theorem hComMulWordOfBitOT_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R}
    (hA : (hComMulWordOfBitOTExecCutSource control).Eligible control A) :
    Computational.Witness hcomMulPartyPort control
      (hComMulWordOfBitOTExecCutSource control) (hComMulExecCutTarget cap control)
      (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfBitOT cap) A) := by
  have w := hComMulWordOfBitOT_execCut_concreteWitness hcap control hA
  refine ⟨w.eligible, fun C Z hZ => ⟨hZ.1, execCap_fHComMulWord_of_cost cap w.eligible.1
      ((steadyAdversaryAdmissible_hComMulWordSimOfBitOT hcap).requestCostBounded.compSim
        hA.2.requestCostBounded) C Z hZ.2⟩,
    fun C Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary hcomMulPartyPort hComMulOfBitOTRealNetPort control
      hA.2.requestCostBounded C Z hZ.2) hdraw
  exact negligible_of_le (negligible_hComMulOfBitOTTotalErr hcap.polynomiallyBounded hq)
    fun κ => w.bound κ (q κ) C Z draw ⟨hZ, .inr (hcalls κ)⟩

/-- Intermediate step toward `#1212` (same model boundary over local ideal `fot Bool` with inline
authenticated channels, static corruption, and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`, specialized to `dummyAdversary`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]):
`hComMulWordSimOfBitOT cap` itself simulates `dummyAdversary` across all four static corruption
sets and carries full `Computational.ExecCap` into `hComMulExecCutTarget`. -/
theorem hComMulWordOfBitOT_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomMulPartyPort hComMulOfBitOTRealNetPort
      (hComMulWordOfBitOTExecCutSource hComMulOfBitOTRealNetPort)
      (hComMulExecCutTarget cap hComMulOfBitOTRealNetPort)
      (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR)
      (hComMulWordSimOfBitOT cap) :=
  have hS := hComMulWordSimOfBitOT_isPPT hcap
  have w := hComMulWordOfBitOT_execCut_admissible_witness hcap hComMulOfBitOTRealNetPort
    hComMulOfBitOTSource_eligible_dummy
  ⟨⟨hS, trivial⟩,
    fun C Z hZ => ⟨hZ.1, execCap_fHComMulWord_of_cost cap hS
      (steadyAdversaryAdmissible_hComMulWordSimOfBitOT hcap).requestCostBounded C Z hZ.2⟩,
    fun C Z hZ => (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over local ideal `fot Bool` with inline authenticated channels and adversary-supplied
challenge bit lists; `SteadyAdversaryAdmissible` adversaries `#5293` and polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fHComMulWord cap).toProtocol` by `hComMulWordProtocolOfBitOT cap` from
`hComMulWordOfBitOTExecCutSource control` into `hComMulExecCutTarget cap control` across all four
static corruption sets `C : Finset (Fin 2)` and every control port. -/
theorem hComMulWordOfBitOT_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control
      (hComMulWordOfBitOTExecCutSource control) (hComMulExecCutTarget cap control)
      (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol :=
  fun _ hA => ⟨_, hComMulWordOfBitOT_execCut_admissible_witness hcap control hA⟩

/-! ### 4. Uniform strict-PPT closed execution laws -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and every environment `Z` passing
`(hComMulWordOfBitOTExecCutSource control).Tests` (which checks only `Environment.IsPPT` and the
unary `WordInterface.requestCost` bound, not `A`'s eligibility), one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fHComMulWord cap).toProtocol` with `compSim (hComMulWordSimOfBitOT cap) A`, across every static
corruption set (`#1212`, `#10521`, `#5293`; not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_hComMulWordOfBitOT_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R}
    (hA : A.IsPPT hComMulOfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComMulOfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComMulInput HComMulOutput Q R}
    (hZ : (hComMulWordOfBitOTExecCutSource control).Tests hcomMulPartyPort control A C Z) :
    IsPPT encBool fun κ z =>
      exec (fHComMulWord cap).toProtocol (compSim (hComMulWordSimOfBitOT cap) A) C Z κ z := by
  have hS := hComMulWordSimOfBitOT_isPPT hcap
  have hcaps := execCap_fHComMulWord_of_cost cap hS
    (steadyAdversaryAdmissible_hComMulWordSimOfBitOT hcap).requestCostBounded C
    (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary hcomMulPartyPort hComMulOfBitOTRealNetPort control
      hAcost C Z hZ.2)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomMulIn)
    (fHComMulWord_isPPT (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hS
    (hZ.1.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hZ.2))
    C hcaps.1 hcaps.2

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and every environment `Z` passing
`(hComMulWordOfBitOTExecCutSource control).Tests` (which checks only `Environment.IsPPT` and the
unary `WordInterface.requestCost` bound, not `A`'s eligibility), one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`hComMulWordProtocolOfBitOT cap` with `A`, across every static corruption set (`#1212`, `#10521`,
`#5293`; not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_hComMulWordOfBitOT_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R}
    (hA : A.IsPPT hComMulOfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComMulOfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComMulInput HComMulOutput Q R}
    (hZ : (hComMulWordOfBitOTExecCutSource control).Tests hcomMulPartyPort control A C Z) :
    IsPPT encBool fun κ z => exec (hComMulWordProtocolOfBitOT cap) A C Z κ z :=
  have hcaps := execCap_hComMulWordProtocolOfBitOT_of_cost hcap hA hAcost C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomMulIn)
    (hComMulWordProtocolOfBitOT_isPPT hcap) hA hZ.1 C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
