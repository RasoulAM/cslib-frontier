/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCutBridge
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped `Profile.execCut` Hardening for `hComMulWordProtocol`

`AuthGMWFromHComAnd.HComMulWordRealize` emulates `(fHComMulWord cap).toProtocol` by
`hComMulWordProtocol cap` over the two-session heterogeneous ideal subroutine family
`hComMulWordIdealSubs cap` (`fHComAndWord (mulExtCap cap)` on session `0` and
`fMulOTWord mulOTLen` on session `1`) into the uncapped targets `hComMulTarget` and
`hComMulRuntimeTarget`, which impose no `Computational.ExecCap` on the untruncated ideal execution
(`#10521`). This base-layer module defines the shared `fHComMulWord` execution-cut targets
(`hComMulExecCutTarget`, `hComMulExecCutCallTarget`, and `execCap_fHComMulWord_of_cost`, relocated
here from `HComMulWordOfHCom2OTExecCut` so base-layer consumers avoid downstream heavy-leaf public
imports), restates both the `Computational.RuntimeBudget`-indexed concrete emulation and the
asymptotic emulation of `hComMulWordProtocol cap` into `hComMulExecCutTarget`, and certifies that
both untruncated closed executions have uniform strict-PPT output laws (`#1212`, `#10521`).

## Where the caps come from

* **Ideal `ExecCap`.** `fHComMulWord cap` echoes queried slot indices, index lists, and stored
  proof/multiplication metadata, so it is not globally reply-bounded. Because
  `eval_exec_fHComMulWord_eq` equates the exact execution traces of `fHComMulWord cap` and
  `fHComMul cap` and `repliesFitOn_of_fHComMulWord_empty` bounds ideal replies by `64 * B + 258`
  independently of `cap`, `execCap_fHComMulWord_of_cost` supplies full ideal-side
  `Computational.ExecCap` for every strict-PPT, `AdversaryRequestCostBounded` simulator and every
  arbitrary capacity schedule `cap : ℕ → ℕ` (no computability or growth hypothesis on `cap`, and no
  `SteadyAdversaryAdmissible` or `Environment.IsPPT` requirement) against any environment with a
  polynomial-time computable unary `WordInterface.requestCost` bound. Here `hComMulSimWord cap`
  obtains its request-cost bound from `steadyAdversaryAdmissible_hComMulSimWord` and
  `SteadyAdversaryAdmissible.requestCostBounded`, and `compSim (hComMulSimWord cap) A` composes it
  with `A` via `AdversaryRequestCostBounded.compSim`.
* **Environment restriction.** Because a strict-PPT certificate bounds a reply only relative to the
  incoming request and stored state, an environment feeding replies back as requests can double
  their length each round. The simulator-, adversary-, protocol-, capacity-, and
  corruption-set-independent source profile `hComMulExecCutSource` therefore restricts environments
  to those with a polynomial-time computable unary bound on their total `WordInterface.requestCost`
  over `WordInterface.exec hcomMulPartyPort control` (definitionally equal to `HasPolyRequestCost`,
  written out directly so `UC.PPT.Concrete` stays a private import).
* **Real `ExecCap`.** `hComMulWordProtocol cap` runs `hComMulHybridWord cap` over ideal
  `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, whose exact execution agrees with
  `hComMulProtocol cap` via `eval_exec_hComMulWordProtocol_eq`. Using the `cap`-independent linear
  reply bound `256 * B + 4 * κ + 1024` from `repliesFitOn_of_hComMulWordProtocol_empty`
  (`HComMulWordExecCutBridge`), `execCap_hComMulWordProtocol_of_cost` supplies full real-side
  `Computational.ExecCap` for every arbitrary `cap : ℕ → ℕ` (without any computability or growth
  hypothesis on `cap`), every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without
  `SteadyAdversaryAdmissible`), and every unary-cost-bounded environment `Z` (without
  `Environment.IsPPT`).
* **Closed strict-PPT output laws.** `isPPT_real_exec_hComMulWord_execCut` invokes
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_hComMulWord_execCut` absorbs `A` into `Z`
  along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary`, then applies `isPPT_exec_of_reachable` to
  `hComMulSimWord cap` with `execCap_fHComMulWord_of_cost`, so `compSim (hComMulSimWord cap) A`
  itself need not be strict PPT. Neither theorem requires `SteadyAdversaryAdmissible` or
  `PolynomiallyBounded cap`.

The protocol `hComMulWordProtocol`, simulators `hComMulSimWord` and
`compSim (hComMulSimWord cap) A`, exact both-honest / both-corrupt execution equalities
(`eval_exec_hComMulWord_bothHonest`, `eval_exec_hComMulWord_bothCorrupt`), and pointwise
statistical error `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` are unchanged from
`AuthGMWFromHComAnd.HComMulWordRealize`.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's fixed two-party, single-session,
static-corruption (`C ∈ {∅, {0}, {1}, {0, 1}}`), pull-based, uniform strict-PPT word-port UC
model, with zero computational hardness assumptions. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed.

* **Hybrid functionalities (`#1212`):** `hComMulWordProtocol cap` runs over ideal
  `hComMulWordIdealSubs cap`: `fHComAndWord (mulExtCap cap)` on session `0` and
  `fMulOTWord mulOTLen` on session `1`.
* **Party isolation, outer channel, and selective abort:** `hComMulHybridWord` keeps
  `MulP0WordState` and `MulP1WordState` isolated (no synchronous barrier). Challenge deliveries in
  `MulNetQ.respondChal1` and `MulNetQ.respondChal2` accept adversary-supplied bit lists
  (unauthenticated on the outer network port), and `MulNetQ.abortParty` may abort an undelivered
  requested session selectively per party (including at `C = ∅`), matching
  `HComMulBackdoor.abortMul`.
* **Adversaries (`#5293`):** `hComMulExecCutSource` (and `hComMulExecCutRuntimeSource`) retains
  `SteadyAdversaryAdmissible` from `hComMulSource` (so `hComMulSource_eligible_dummy` applies
  definitionally) to certify `isPPT_compSim_hComMulSimWord` for target eligibility in the concrete
  and asymptotic witness and emulation theorems. By contrast, `execCap_fHComMulWord_of_cost`,
  `execCap_hComMulWordProtocol_of_cost`, `isPPT_ideal_exec_hComMulWord_execCut`, and
  `isPPT_real_exec_hComMulWord_execCut` require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` (not `SteadyAdversaryAdmissible`).
* **Environments (`#10521`):** the uniform polynomial-time computable unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding reply-feedback strict-PPT environments admitted by `hComMulSource`.
* **Ideal endpoint:** only the word-state `fHComMulWord cap` is targeted, matching
  `hComMulExecCutTarget`; the abstract functionality `fHComMul cap` stores function-valued tables
  and carries no `WordCodec` or `IdealFunctionality.IsPPT` certificate (its execution law agrees
  with `fHComMulWord cap` via `eval_exec_fHComMulWord_eq`).
* **Capacity schedule:** both `execCap_fHComMulWord_of_cost` and
  `execCap_hComMulWordProtocol_of_cost` hold for arbitrary `cap : ℕ → ℕ` (including non-computable
  and super-polynomial schedules). The concrete `RuntimeBudget` emulation theorems and both closed
  strict-PPT output laws assume `ComputableInPolyTime cap encUnary encNat` (admitting e.g.
  `cap κ = 2 ^ κ`, without `PolynomiallyBounded cap`) to certify strict-PPT execution of
  `hComMulWordProtocol`, `fHComMulWord`, and `hComMulSimWord`. Only the asymptotic witness and
  emulation theorems additionally require `PolynomiallyBounded cap` so the statistical error is
  negligible.
* **Auxiliary input and computability:** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers (`IsPPTOn encUnary encBits`) rather than non-uniform advice.
  `hComMulExecCutSource` and `hComMulExecCutRuntimeSource` are `noncomputable` (inheriting from
  `hComMulSource` and `HComMulSimWord.hcomMulRealNetPort`), while `hComMulWordProtocol`,
  `hComMulSimWord`, `hComMulExecCutTarget`, `hComMulExecCutCallTarget`, and
  `hComMulExecCutRuntimeTarget` remain computable.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `hComMulExecCutTarget`, `hComMulExecCutCallTarget`: shared `Computational.Profile.execCut` ideal
  target profile for `(fHComMulWord cap).toProtocol` and its trivially call-indexed counterpart
  (relocated here from `HComMulWordOfHCom2OTExecCut`).
* `hComMulExecCutSource`: `hComMulSource` restricted to environments with a uniform polynomial-time
  computable unary `WordInterface.requestCost` bound.
* `hComMulExecCutRuntimeSource`, `hComMulExecCutRuntimeTarget`: `Computational.RuntimeBudget`
  concrete profiles lifting `hComMulExecCutSource` and `hComMulExecCutTarget` with reply-cap floor
  `0`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `execCap_fHComMulWord_of_cost`, `execCap_hComMulWordProtocol_of_cost`: ideal-side and real-side
  `Computational.ExecCap` for arbitrary `cap : ℕ → ℕ` under `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` alone.
* `hComMulWord_execCut_concreteWitness`, `hComMulWord_execCut_concreteEmulates`:
  `Computational.RuntimeBudget`-indexed concrete emulation into `hComMulExecCutRuntimeTarget` with
  the identity budget map and statistical error `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` (no
  `PolynomiallyBounded cap` required).
* `hComMulWord_execCut_dummy_witness`, `hComMulWord_execCut_admissible_witness`,
  `hComMulWord_emulatesOn_execCut_admissible`: asymptotic `Computational.Profile.execCut` witnesses
  and `Computational.EmulatesOn` for `(fHComMulWord cap).toProtocol`.
* `isPPT_ideal_exec_hComMulWord_execCut`, `isPPT_real_exec_hComMulWord_execCut`: uniform closed
  strict-PPT output laws (`IsPPT encBool`) of the untruncated ideal and real executions without
  `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (printed pp. 1056–1061): ideal 1-out-of-2 oblivious transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface extended by `fHComMul`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing Turing.MultiTapeTM
  HComMulSimWord
open scoped NNReal

/-! ### 1. Execution-capped profiles -/

/-- Library definition (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `(fHComMulWord cap).toProtocol` at control port `control` (#10521). Excludes
simulators violating ideal-side `ExecCap` and supplies the target-side reply caps required by
`Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def hComMulExecCutTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR Q R :=
  Computational.Profile.execCut hcomMulPartyPort hcomMulBackPort control
    (fHComMulWord cap).toProtocol

/-- Library definition (no cited definition): `hComMulExecCutTarget cap control` with a trivial call
index `ℕ`, for call-indexed concrete emulation into the execution-capped target. Every admitted test
is strict PPT and carries `Computational.ExecCap` on the untruncated ideal execution (#10521). -/
@[expose] def hComMulExecCutCallTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      Q R ℕ where
  adversary := (hComMulExecCutTarget cap control).Eligible control
  tester _ _ S C Z _ := (hComMulExecCutTarget cap control).Tests hcomMulPartyPort control S C Z

/-- Library definition (no cited definition): `hComMulSource control` restricted to environments
whose total `WordInterface.requestCost` on `WordInterface.exec hcomMulPartyPort control` is at most
a polynomial-time computable unary-encoded function of `(1^κ, z)`, whatever replies they receive
(`#10521`, `#5293`). The condition mentions neither the adversary, simulator, protocol, capacity
schedule, nor corruption set; `hComMulSource_eligible_dummy` establishes `dummyAdversary`
eligibility definitionally. -/
@[expose] noncomputable def hComMulExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R :=
  { hComMulSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): `hComMulExecCutSource control` indexed by
`Computational.RuntimeBudget` with reply-cap floor `0` (`#11047`, `#10521`, `#1212`). -/
@[expose] noncomputable def hComMulExecCutRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomMulPartyPort control (hComMulExecCutSource control)
    (fun _ => 0)

/-- Library definition (no cited definition): `hComMulExecCutTarget cap control` indexed by
`Computational.RuntimeBudget` with reply-cap floor `0` (`#11047`, `#10521`, `#1212`). -/
@[expose] def hComMulExecCutRuntimeTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomMulPartyPort control
    (hComMulExecCutTarget cap control) (fun _ => 0)

/-! ### 2. `cap`-independent ideal and real execution caps -/

/-- For an `AdversaryRequestCostBounded` strict-PPT simulator `S` and an environment `Z` of
polynomially bounded unary-computable `WordInterface.requestCost`, the untruncated ideal execution
of `(fHComMulWord cap).toProtocol` carries full `Computational.ExecCap` for every arbitrary
`cap : ℕ → ℕ` (no computability or growth hypothesis on `cap`, and no `SteadyAdversaryAdmissible`
or `Environment.IsPPT` requirement) (`#1212`, `#10521`). -/
theorem execCap_fHComMulWord_of_cost (cap : ℕ → ℕ) {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR Q R}
    (hS : S.IsPPT hcomMulIdealNetPort control)
    (hScost : AdversaryRequestCostBounded hcomMulIdealNetPort control S)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomMulPartyPort hcomMulBackPort control
      (fHComMulWord cap).toProtocol S C Z := by
  obtain ⟨B, hB, hZ⟩ := hasPolyRequestCost_absorbAdversary hcomMulPartyPort hcomMulIdealNetPort
    control hScost C Z hcost
  refine ⟨(hS.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost,
    fun e => 64 * B (e.secParam, e.aux) + 258, by realize_ppt, fun e State oracle sO s₀ hs₀ => ?_⟩
  exact repliesFitOn_of_fHComMulWord_empty (absorbAdversary C S Z e.secParam e.aux)
    hs₀ (hZ e.secParam e.aux) sO

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and an environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (requiring neither `Environment.IsPPT` nor a call
bound), the untruncated real execution of `hComMulWordProtocol cap` carries full
`Computational.ExecCap` across every static corruption set and every arbitrary capacity schedule
`cap : ℕ → ℕ` (no computability or growth hypothesis on `cap`) (`#1212`, `#10521`, `#5293`). -/
theorem execCap_hComMulWordProtocol_of_cost (cap : ℕ → ℕ) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : A.IsPPT hcomMulRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hcomMulRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomMulPartyPort hcomMulCompNetPort control
      (hComMulWordProtocol cap) A C Z := by
  obtain ⟨B, hB, hZ⟩ := hasPolyRequestCost_absorbAdversary hcomMulPartyPort hcomMulRealNetPort
    control hAcost C Z hcost
  refine ⟨(hA.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost,
    fun e => 256 * B (e.secParam, e.aux) + 4 * e.secParam + 1024, by realize_ppt,
    fun e State oracle sO s₀ hs₀ => ?_⟩
  exact repliesFitOn_of_hComMulWordProtocol_empty (absorbAdversary C A Z e.secParam e.aux)
    hs₀ (hZ e.secParam e.aux) sO

/-! ### 3. Concrete `RuntimeBudget`-indexed and asymptotic execution-capped emulation -/

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, with isolated
party states, adversary-supplied challenge bit lists, selective per-party abort,
`SteadyAdversaryAdmissible` adversaries `#5293`, and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` into `hComMulExecCutRuntimeTarget cap control`, pairing every
`hComMulExecCutSource`-eligible adversary `A` with `compSim (hComMulSimWord cap) A`, identity
budget map, and statistical error `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. `PolynomiallyBounded cap` is
not required. -/
theorem hComMulWord_execCut_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : (hComMulExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness (hComMulExecCutRuntimeSource control)
      (hComMulExecCutRuntimeTarget cap control) (hComMulWordProtocol cap)
      (fHComMulWord cap).toProtocol A (compSim (hComMulSimWord cap) A) (fun _ b => b)
      (fun κ _ => (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_hComMulSimWord hcap hA.2, trivial⟩
  carry _ _ C Z _ h :=
    ⟨execCap_fHComMulWord_of_cost cap (isPPT_compSim_hComMulSimWord hcap hA.2)
        ((steadyAdversaryAdmissible_hComMulSimWord hcap).requestCostBounded.compSim
          hA.2.requestCostBounded) C Z h.1,
      h.2⟩
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_hComMulWord_compSim_le cap A C Z κ z

/-- Intermediate step toward `#1212` (same model boundary as `hComMulWord_execCut_concreteWitness`:
ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, static corruption,
`SteadyAdversaryAdmissible` `#5293`, and unary `WordInterface.requestCost` bound `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates` of
`(fHComMulWord cap).toProtocol` by `hComMulWordProtocol cap` into
`hComMulExecCutRuntimeTarget cap control`, with identity budget map and statistical error
`cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. `PolynomiallyBounded cap` is not required. -/
theorem hComMulWord_execCut_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComMulExecCutRuntimeSource control)
      (hComMulExecCutRuntimeTarget cap control) (hComMulWordProtocol cap)
      (fHComMulWord cap).toProtocol (fun _ b => b)
      (fun κ _ => (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨_, hComMulWord_execCut_concreteWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (two-party static-corruption pull-based word-port UC over
ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, with polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `hComMulSimWord cap` directly simulates
`dummyAdversary` across all four static corruption sets `C : Finset (Fin 2)` and carries full
`Computational.ExecCap` into `hComMulExecCutTarget`. No `SteadyAdversaryAdmissible` premise is
required. -/
theorem hComMulWord_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomMulPartyPort hcomMulRealNetPort
      (hComMulExecCutSource hcomMulRealNetPort)
      (hComMulExecCutTarget cap hcomMulRealNetPort)
      (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR))
      (hComMulSimWord cap) where
  eligible := ⟨hComMulSimWord_isPPT hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fHComMulWord_of_cost cap (hComMulSimWord_isPPT hcap)
      (steadyAdversaryAdmissible_hComMulSimWord hcap).requestCostBounded C Z hZ.2⟩
  close C Z hZ := (hComMulWordDummyWitness hcap hcapPoly).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212` (same model boundary as `hComMulWord_execCut_concreteWitness`,
including `SteadyAdversaryAdmissible` `#5293` and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): asymptotic `Computational.Witness` pairing
every `hComMulExecCutSource`-eligible adversary `A` with `compSim (hComMulSimWord cap) A` into
`hComMulExecCutTarget cap control` across all four static corruption sets, derived from
`hComMulWord_execCut_concreteWitness` via `Computational.ConcreteWitness.toWitness_runtime`. -/
theorem hComMulWord_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : (hComMulExecCutSource control).Eligible control A) :
    Computational.Witness hcomMulPartyPort control
      (hComMulExecCutSource control) (hComMulExecCutTarget cap control)
      (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol
      A (compSim (hComMulSimWord cap) A) :=
  (hComMulWord_execCut_concreteWitness hcap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_hComMulWord_error hcapPoly

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, restricting
adversaries to `SteadyAdversaryAdmissible` `#5293` and environments to a polynomial-time unary
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): uniform strict-PPT `Computational.EmulatesOn`
of `(fHComMulWord cap).toProtocol` by `hComMulWordProtocol cap` from `hComMulExecCutSource control`
into `hComMulExecCutTarget cap control` across all four static corruption sets and every control
port. Unlike `hComMulWord_emulatesOn_fHComMulWord_admissible`, the simulator must keep the
untruncated ideal execution within `Computational.ExecCap` (`#10521`). -/
theorem hComMulWord_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control
      (hComMulExecCutSource control) (hComMulExecCutTarget cap control)
      (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol :=
  (hComMulWord_execCut_concreteEmulates hcap control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_hComMulWord_error hcapPoly

/-! ### 4. Uniform strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fHComMulWord cap).toProtocol` with `compSim (hComMulSimWord cap) A` across every static
corruption set (`#1212`, `#5293`, `#10521`; not ITM UC [Canetti2020]). Proved by absorbing `A` into
`Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and applying
`isPPT_exec_of_reachable` to `hComMulSimWord cap`, so `compSim (hComMulSimWord cap) A` itself need
not be strict PPT. `PolynomiallyBounded cap` is not required. -/
theorem isPPT_ideal_exec_hComMulWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : A.IsPPT hcomMulRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hcomMulRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComMulInput HComMulOutput Q R}
    (hZ : Z.IsPPT hcomMulPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z =>
      exec (fHComMulWord cap).toProtocol (compSim (hComMulSimWord cap) A) C Z κ z := by
  have hS := hComMulSimWord_isPPT hcap
  have hcapA := (hA.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost
  have hZA := hZ.absorbAdversary_of_reachable hA C hcapA
  have hcostZA := hasPolyRequestCost_absorbAdversary hcomMulPartyPort hcomMulRealNetPort control
    hAcost C Z hcost
  have hcaps := execCap_fHComMulWord_of_cost cap hS
    (steadyAdversaryAdmissible_hComMulSimWord hcap).requestCostBounded C _ hcostZA
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomMulIn)
    (fHComMulWord_isPPT hcap).toProtocol hS hZA C hcaps.1 hcaps.2).congr fun κ z => by
      rw [exec_compSim]

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of `hComMulWordProtocol cap`
with `A` across every static corruption set (`#1212`, `#5293`, `#10521`; not ITM UC [Canetti2020]).
`PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_hComMulWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : A.IsPPT hcomMulRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hcomMulRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComMulInput HComMulOutput Q R}
    (hZ : Z.IsPPT hcomMulPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z => exec (hComMulWordProtocol cap) A C Z κ z :=
  have hcaps := execCap_hComMulWordProtocol_of_cost cap hA hAcost C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomMulIn)
    (hComMulWordProtocol_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
