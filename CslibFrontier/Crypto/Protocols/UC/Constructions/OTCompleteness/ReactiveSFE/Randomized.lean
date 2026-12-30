/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Semantics
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Functionality
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Simulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Multi-Round Reactive Polynomial-Time `n`-Party SFE over Ideal Bit OT

Original library construction (no cited external theorem; historical background `#1212`, `#5285`,
`#5293`, and `#10521`) realizing stateful, randomized multi-round reactive polynomial-time `n`-party
SFE with abort (`fReactiveRandSFE n cfg wRand F`) both:

1. **Over ideal deterministic `fReactiveSFE`** (`reactiveRandProtocol`, error `0`), by combining the
   stateless per-round XOR coin-sharing hybrid `reactiveRandHybrid` with exact multi-round coupling
   (`ReactiveSFE.Randomized.Simulation`) into `Computational.Profile.execCut`; and
2. **End-to-end over local ideal pairwise bit OT `fot Bool` alone** (`reactiveRandProtocolOfBitOT`,
   suffix `_of_syncBarrier`), by compiling the deterministic coin-XOR transition
   `reactiveRandDetF n cfg wRand F` **once** into a uniform transition-circuit family `C` via
   `exists_reactiveSFECircuitFamily` (before quantifying over control ports, adversaries, corruption
   sets, environments, or auxiliary-input samplers) and composing `reactiveRandHybrid` with
   `reactiveSFEProtocolOfBitOT`.

## Model boundary

Every theorem below operates in this library's constant-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model with zero computational hardness assumptions;
neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation` nor equivalence
with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers, implicit broadcast, and local hybrids.** The bit-OT witness and emulation
  theorems carry the `_of_syncBarrier` suffix marking the stand-ins inherited from
  `ReactiveSFE.OfBitOT` (via `authGMWHybridWord` and `multiHComHybridWord`): monolithic
  `AuthGMWNetQ.finalizeWire`, `Finset.Nonempty`-gated synchronous abort (`AuthGMWNetQ.abort` and
  `MultiHComNetQ.abort`), direct corruption-set branching, implicit relay of `mpGMWPairLinIn`,
  implicit non-equivocating authenticated broadcast via shared write-once transcripts
  (`AuthGMWHybridState.pub` and `MultiHComHybridWordState.pub`, not an explicit broadcast
  subroutine), inline authenticated point-to-point channels, and local (non-global) pairwise
  `fot Bool` invoked in both directions via nested dynamic-SID sessions (no OT reversal). The
  ideal-`fReactiveSFE` reduction (`reactiveRandProtocol`, `reactiveRand_emulatesOn_execCut`) uses
  ideal deterministic `fReactiveSFE` as its subroutine and does not use those bit-OT stand-ins.
* **Per-round uniform tapes and constant party count.** Each completed round `r < cfg.maxRounds κ`
  draws a fresh exact fixed-length uniform tape `BitString.uniformBits (wRand κ)` independent across
  rounds and inputs; non-dyadic distributions outside fixed-length uniform-tape sampling are not
  treated. Party count `n` is a fixed constant (not `n(κ)`). Pointwise advantage bounds,
  `negligible_reactiveRandOfBitOTErr`, `eval_exec_reactiveRandSim_eq`, and zero-tape recovery hold
  for all `n : ℕ` (including `n = 0`); word-port, strict-PPT, and emulation results require
  `[NeZero n]`.
* **Adversaries, environments, and targets.** Emulation and concrete witnesses require
  `SteadyAdversaryAdmissible` adversaries (at `Finset.univ`, both simulators run the real protocol
  locally via `fullCorruptionSim`; `dummyAdversary` is eligible). Execution-cut profiles restrict
  environments solely by `HasPolyRequestCost` (dropping any `Environment.PolyBounded` call bound for
  every corruption set, including non-downward-closed sets, via
  `hasPolyRequestCost_absorbAdversary`, `exists_polynomiallyBounded_calls_of_requestCost`, and coin
  fixing). Real-side `ExecCap` and both
  closed untruncated `IsPPT` output laws drop steadiness and require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`. Over ideal `fReactiveSFE`, the concrete witness uses
  `Computational.ConcreteProfile.ofRuntime` of `Profile.execCut` (floor `0`, error `0`). Over bit
  OT, call-indexed `ConcreteWitness` targets uncapped `reactiveSFECallTarget`, while the designated
  `Witness` and `EmulatesOn` headlines target `Profile.execCut`. `Computational.Close` quantifies
  over uniform strict-PPT auxiliary-input samplers.
* **Computability.** `reactiveRandProtocol`, `reactiveRandSim`, `reactiveRandExecCutSource`, and
  `reactiveRandExecCutTarget` are computable; the bit-OT ports, protocol, simulator, error bound,
  and profiles are `noncomputable` (inherited from `ReactiveSFE.OfBitOT` and `ℝ≥0`), while the
  strict-PPT certificates supply explicit polynomial-time machines and codecs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveRandExecCutSource`,
  `Cslib.Crypto.Protocols.UC.reactiveRandExecCutTarget`: execution-cut source and target profiles
  for the ideal-`fReactiveSFE` reduction.
* `Cslib.Crypto.Protocols.UC.ReactiveRandOfBitOTNetQ`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandOfBitOTNetR`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOTNetPort`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOTRealNetPort`,
  `Cslib.Crypto.Protocols.UC.reactiveRandProtocolOfBitOT`,
  `Cslib.Crypto.Protocols.UC.reactiveRandSimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOTErr`: bit-OT network ports, protocol, simulator, and
  call-indexed statistical error.
* `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOTExecCutSource`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOTCallSource`: bit-OT request-cost-bounded and
  call-indexed source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_fReactiveRandSFE_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_reactiveRandProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.reactiveRand_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.reactiveRand_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.reactiveRand_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_reactiveRand_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_reactiveRand_of_cost`: zero-error `Profile.execCut`
  realization over ideal deterministic `fReactiveSFE` and steadiness-free closed output laws.
* `Cslib.Crypto.Protocols.UC.advantage_reactiveRandOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_reactiveRandOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.negligible_reactiveRandOfBitOTErr`: pointwise bit-OT advantage bounds
  and negligibility for all `n : ℕ`.
* `Cslib.Crypto.Protocols.UC.reactiveRandProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.reactiveRandSimOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.execCap_reactiveRandProtocolOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfBitOT_emulatesOn_execCut_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_reactiveRandOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_reactiveRandOfBitOT_of_cost`: bit-OT strict PPT,
  concrete and `Profile.execCut` emulation, and steadiness-free closed output laws.
* `Cslib.Crypto.Protocols.UC.exists_reactiveRandSFEOfBitOT_emulatesOn_of_syncBarrier`: end-to-end
  existential realization compiling `F` once for every randomized polynomial-time reactive
  transition.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC emulation and
  composition background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin-share
  reduction for randomized functionalities.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation
  background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Zero-error `Profile.execCut` realization over ideal deterministic `fReactiveSFE` -/

/-- Execution-cut source profile for `reactiveRandProtocol`: `SteadyAdversaryAdmissible`
adversaries and `HasPolyRequestCost` environments. -/
@[expose] def reactiveRandExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ ReactiveSFEIdealQ n) (Unit ⊕ ReactiveSFEIdealR n) AdvQ AdvR where
  network := reactiveRandRealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveRandRealNetPort n) ctl
  tester _ _ Z := HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z

/-- Execution-cut target profile for `fReactiveRandSFE n cfg wRand F`, admitting only environments
with polynomially bounded untruncated ideal executions (`Computational.ExecCap`). -/
@[expose] def reactiveRandExecCutTarget (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool) {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
    (fReactiveRandSFE n cfg wRand F).toProtocol

/-- `dummyAdversary` is eligible in `reactiveRandExecCutSource`. -/
theorem reactiveRandExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (reactiveRandExecCutSource n (reactiveRandRealNetPort n)).Eligible
      (reactiveRandRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-- Ideal-side `Computational.ExecCap` of `fReactiveRandSFE n cfg wRand F` for every strict-PPT
simulator and every `HasPolyRequestCost` environment, assuming only `PolynomiallyBounded cfg.wOut`
(no uniformity on `maxRounds`, `wState`, `wIn`, `wRand`, or `F`). -/
theorem execCap_fReactiveRandSFE_of_cost (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool) (hwOut : PolynomiallyBounded cfg.wOut)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {S : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) ctl) (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveRandSFE n cfg wRand F).toProtocol S Cset Z :=
  ⟨(hS.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hZ,
    fReactiveRandSFE_replyCap n cfg wRand F hwOut Cset _⟩

section IdealHybrid

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
  (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

include hR hwS hwI hwR hwO hF

/-- Real-side `Computational.ExecCap` of `reactiveRandProtocol` for every strict-PPT,
`AdversaryRequestCostBounded` adversary (no steadiness needed) and every `HasPolyRequestCost`
environment. -/
theorem execCap_reactiveRandProtocol_of_cost
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ ReactiveSFEIdealQ n) (Unit ⊕ ReactiveSFEIdealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (reactiveSFEIdealNetPort n)) ctl
      (reactiveRandProtocol n cfg wRand F) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocol_isPPT n hR hwS hwI hwR hwO hF) hA hcostA Cset Z hZ

/-- Runtime-budget `Computational.ConcreteWitness` for `reactiveRandProtocol` into
`Profile.execCut` of `fReactiveRandSFE` (over ideal deterministic `fReactiveSFE`, error `0`,
unchanged runtime budget, reply-cap floor `0`). -/
theorem reactiveRand_execCut_concreteWitness
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ ReactiveSFEIdealQ n) (Unit ⊕ ReactiveSFEIdealR n) AdvQ AdvR}
    (hA : (reactiveRandExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandExecCutSource n ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandExecCutTarget n cfg wRand F ctl) (fun _ => 0))
      (reactiveRandProtocol n cfg wRand F) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSim n cfg wRand F) A) (fun _ b => b) (fun _ _ => 0) :=
  have hS := hA.2.isPPT_compSim (reactiveRandSim_isPPT n hR hwS hwI hwR hwO hF)
  Computational.ConcreteWitness.of_eval_eq ⟨hS, trivial⟩
    (fun _ _ Cset _ _ h => ⟨execCap_fReactiveRandSFE_of_cost n cfg wRand F hwO.polynomiallyBounded
      hS Cset h.1, h.2⟩)
    (eval_exec_reactiveRand_compSim_eq n cfg wRand F A)

/-- Direct dummy-adversary `Computational.Witness` for `reactiveRandProtocol` into
`Profile.execCut` of `fReactiveRandSFE`, using `reactiveRandSim` directly (error `0`). -/
theorem reactiveRand_execCut_dummy_witness :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveRandRealNetPort n)
      (reactiveRandExecCutSource n (reactiveRandRealNetPort n))
      (reactiveRandExecCutTarget n cfg wRand F (reactiveRandRealNetPort n))
      (reactiveRandProtocol n cfg wRand F) (fReactiveRandSFE n cfg wRand F).toProtocol
      (dummyAdversary n _ _) (reactiveRandSim n cfg wRand F) where
  eligible := ⟨reactiveRandSim_isPPT n hR hwS hwI hwR hwO hF, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fReactiveRandSFE_of_cost n cfg wRand F hwO.polynomiallyBounded
    (reactiveRandSim_isPPT n hR hwS hwI hwR hwO hF) Cset hZ.2⟩
  close Cset Z _ := Computational.Close.of_eval_eq fun κ =>
    eval_exec_reactiveRandSim_eq n cfg wRand F Cset Z κ

/-- Asymptotic `Computational.EmulatesOn` of `fReactiveRandSFE n cfg wRand F` by
`reactiveRandProtocol n cfg wRand F` into `Profile.execCut` over ideal deterministic
`fReactiveSFE` (error `0`, constant `n ≥ 1`, static corruption, pull-based word-port UC; not ITM
UC [Canetti2020]). -/
theorem reactiveRand_emulatesOn_execCut :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandExecCutSource n ctl) (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocol n cfg wRand F) (fReactiveRandSFE n cfg wRand F).toProtocol :=
  fun _ hA => ⟨_,
    (reactiveRand_execCut_concreteWitness n hR hwS hwI hwR hwO hF hA).toWitness_runtime
      (.const 0) fun _ _ => negligible_zero⟩

/-- Uniform closed strict-PPT output law for the untruncated real execution of
`reactiveRandProtocol` (steadiness-free: requires only `A.IsPPT` and
`AdversaryRequestCostBounded`). -/
theorem isPPT_real_exec_reactiveRand_of_cost
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ ReactiveSFEIdealQ n) (Unit ⊕ ReactiveSFEIdealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveRandProtocol n cfg wRand F) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocol_isPPT n hR hwS hwI hwR hwO hF) hA hcostA Cset hZ hcostZ

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveRandSFE` with `compSim (reactiveRandSim …) A` (steadiness-free). -/
theorem isPPT_ideal_exec_reactiveRand_of_cost
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ ReactiveSFEIdealQ n) (Unit ⊕ ReactiveSFEIdealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSim n cfg wRand F) A) Cset Z κ z) :=
  (isPPT_real_exec_reactiveRand_of_cost n hR hwS hwI hwR hwO hF hA hcostA Cset hZ hcostZ).congr
    fun κ z => eval_exec_reactiveRand_compSim_eq n cfg wRand F A Cset Z κ z

end IdealHybrid

/-! ### 2. End-to-end realization over local ideal pairwise bit OT (`_of_syncBarrier`) -/

/-- Raw network queries of `reactiveRandProtocolOfBitOT`. -/
abbrev ReactiveRandOfBitOTNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n)

/-- Raw network replies of `reactiveRandProtocolOfBitOT`. -/
abbrev ReactiveRandOfBitOTNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)

/-- Raw network word port of `reactiveRandProtocolOfBitOT`. -/
noncomputable abbrev reactiveRandOfBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (reactiveSFEOfBitOTRealNetPort n)

/-- Routed real-world network word port of `reactiveRandProtocolOfBitOT`. -/
noncomputable abbrev reactiveRandOfBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfBitOTNetR n)) :=
  WordPort.sum (reactiveSFEPartyPort n) (reactiveRandOfBitOTNetPort n)

/-- Randomized multi-round reactive `n`-party SFE protocol over local ideal pairwise `fot Bool`
alone, composing `reactiveRandHybrid n wRand` with `reactiveSFEProtocolOfBitOT` for the coin-XOR
transition circuit family `C` (inherits the synchronous-barrier and implicit-broadcast stand-ins of
`ReactiveSFE.OfBitOT`). -/
@[expose] noncomputable def reactiveRandProtocolOfBitOT (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) :=
  compose (reactiveRandHybrid n wRand)
    (reactiveSFEProtocolOfBitOT n (reactiveRandDetCfg cfg wRand) C)

/-- Straight-line dummy-adversary simulator for `reactiveRandProtocolOfBitOT` against
`fReactiveRandSFE`: layers `reactiveRandHonestSim` over `hybridSim` of `reactiveSFESimOfBitOT` when
some party is honest, and runs `reactiveRandProtocolOfBitOT` locally via `fullCorruptionSim` when
`Cset = Finset.univ`. -/
@[expose] noncomputable def reactiveRandSimOfBitOT (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfBitOTNetR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  fullCorruptionSim (reactiveRandProtocolOfBitOT n cfg wRand C)
    (compSim (reactiveRandHonestSim n cfg wRand)
      (hybridSim (reactiveSFESimOfBitOT n (reactiveRandDetCfg cfg wRand) C)))

/-- Call-indexed statistical error of `reactiveRandProtocolOfBitOT` when `q` calls enter the
composition: `reactiveRandHybrid` is exact and makes at most `2` calls per activation, giving
`reactiveSFEOfBitOTErr` at absorbed call count `ucAbsorbBound q 2`. -/
@[expose] noncomputable def reactiveRandOfBitOTErr (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ q : ℕ) : ℝ≥0 :=
  reactiveSFEOfBitOTErr n (reactiveRandDetCfg cfg wRand) C κ (ucAbsorbBound q 2)

/-- Execution-cut source profile for `reactiveRandProtocolOfBitOT`: `SteadyAdversaryAdmissible`
adversaries and `HasPolyRequestCost` environments (no call bound for any corruption set). -/
@[expose] noncomputable def reactiveRandOfBitOTExecCutSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR where
  network := reactiveRandOfBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveRandOfBitOTRealNetPort n) ctl
  tester _ _ Z := HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z

/-- Call-indexed concrete source profile for `reactiveRandProtocolOfBitOT`:
`SteadyAdversaryAdmissible` adversaries, and either downward-closed `Cset` or `q`-call-bounded
`absorbAdversary Cset A Z` on the support of `draw κ`. -/
@[expose] noncomputable def reactiveRandOfBitOTCallSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR ℕ where
  adversary := (reactiveRandOfBitOTExecCutSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- `dummyAdversary` is eligible in `reactiveRandOfBitOTExecCutSource` (and
`reactiveRandOfBitOTCallSource`) over `reactiveRandOfBitOTRealNetPort n`. -/
theorem reactiveRandOfBitOTExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (reactiveRandOfBitOTExecCutSource n (reactiveRandOfBitOTRealNetPort n)).Eligible
      (reactiveRandOfBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! #### Pointwise advantage bounds and negligibility (all `n : ℕ`) -/

private theorem advantage_reactiveRandOfBitOT_aux (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (h : Cset ≠ Finset.univ →
      advantage (reactiveSFEProtocolOfBitOT n (reactiveRandDetCfg cfg wRand) C)
        (fReactiveSFE n (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F)).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBitOT n (reactiveRandDetCfg cfg wRand) C) Cset
        (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) κ z ≤ ε) :
    advantage (reactiveRandProtocolOfBitOT n cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfBitOT n cfg wRand C) A) Cset Z κ z ≤ ε := by
  by_cases hCset : Cset = Finset.univ
  · subst hCset
    rw [advantage, exec_eq_exec_dummy, exec_compSim, reactiveRandSimOfBitOT,
      eval_exec_fullCorruptionSim_univ, Game.advantage_self]
    exact zero_le
  · refine (le_of_eq ?_).trans (h hCset)
    rw [advantage_compSim, reactiveRandProtocolOfBitOT, reactiveRandSimOfBitOT, ← advantage_compose,
      advantage, advantage, exec_fullCorruptionSim_of_ne _ _ _ hCset, exec_compSim,
      ← eval_exec_reactiveRandHonestSim_eq n cfg wRand F hCset,
      ← exec_eq_exec_dummy (reactiveRandProtocol n cfg wRand F)]
    rfl

/-- Pointwise general-adversary advantage bound for `reactiveRandProtocolOfBitOT` against
`fReactiveRandSFE` for every `n : ℕ` (including `n = 0`) and every `q`-call-bounded absorbed
environment (synchronous-barrier / implicit-broadcast model, not ITM UC [Canetti2020]). -/
theorem advantage_reactiveRandOfBitOT_compSim_le (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {F : ℕ × List Bool → List Bool} (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveRandProtocolOfBitOT n cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfBitOT n cfg wRand C) A) Cset Z κ z ≤
      reactiveRandOfBitOTErr n cfg wRand C κ q :=
  advantage_reactiveRandOfBitOT_aux n cfg wRand C A Cset Z κ z fun _ =>
    advantage_reactiveSFEOfBitOT_dummy_le n (reactiveRandDetCfg cfg wRand) C κ _ hCeval Cset _ z
      (Machine.isQueryBounded_link (isBounded_routeCorrupt Cset
        (isBounded_hybridWrap (isBounded_reactiveRandHybrid n wRand κ Cset))) hq)

/-- For downward-closed `Cset`, the pointwise advantage drops to `authGMWOfBitOTBaseErr` with no
call bound on `Z` (all `n : ℕ`, including `n = 0`). -/
theorem advantage_reactiveRandOfBitOT_compSim_le_of_exact (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveRandProtocolOfBitOT n cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfBitOT n cfg wRand C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ :=
  advantage_reactiveRandOfBitOT_aux n cfg wRand C A Cset Z κ z fun _ =>
    advantage_reactiveSFEOfBitOT_dummy_le_of_exact n (reactiveRandDetCfg cfg wRand) C κ hCeval
      hCset _ z

/-- `reactiveRandOfBitOTErr n cfg wRand C κ (q κ)` is negligible for every `n : ℕ` (including
`n = 0` and `cfg.maxRounds κ = 0`) whenever the compiled capacity and call schedule are
`PolynomiallyBounded`. -/
theorem negligible_reactiveRandOfBitOTErr (n : ℕ) {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {q : ℕ → ℕ} (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (hcap : PolynomiallyBounded (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C))
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => reactiveRandOfBitOTErr n cfg wRand C κ (q κ)) := by
  refine negligible_reactiveSFEOfBitOTErr n C hcap ?_
  unfold ucAbsorbBound
  fun_prop

/-! #### Strict-PPT certificates, bit-OT emulation, and closed output laws -/

section BitOTEmulation

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
  {F : ℕ × List Bool → List Bool}

/-- `reactiveRandProtocolOfBitOT n cfg wRand C` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveRandProtocolOfBitOT_isPPT
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveRandProtocolOfBitOT n cfg wRand C).IsPPT
      (reactiveSFEPartyPort n) (reactiveRandOfBitOTNetPort n) :=
  reactiveRandHybrid_isPPT_compose n hwR
    (reactiveSFEProtocolOfBitOT_isPPT n (cfg := reactiveRandDetCfg cfg wRand) C hR hwS
      (hwI.unary_add' hwR) hC)

/-- `reactiveRandSimOfBitOT n cfg wRand C` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveRandSimOfBitOT_isPPT
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveRandSimOfBitOT n cfg wRand C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveRandOfBitOTRealNetPort n) :=
  Adversary.IsPPT.fullCorruptionSim
    (Machine.IsPPTFamily.comp_of_replyBounded_subsingleton
      ((reactiveSFESimOfBitOT_isPPT n (cfg := reactiveRandDetCfg cfg wRand) C hR hwS
        (hwI.unary_add' hwR) hC).hybridSim (reactiveSFEPartyPort n)
          (WordPort.ofDecoder Decoder.unit Decoder.unit))
      (reactiveRandHonestSim_isPPT n hwI hwR)
      (reactiveRandHonestSim_isReplyBounded n cfg wRand)
      fun _ _ => inferInstanceAs (Subsingleton PUnit))
    (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfBitOT_isPPT n C hR hwS hwI hwR hC)

/-- Call-indexed `Computational.ConcreteWitness` for `reactiveRandProtocolOfBitOT` against
`fReactiveRandSFE` over local ideal pairwise `fot Bool` alone (synchronous-barrier /
implicit-broadcast model, uncapped `reactiveSFECallTarget`, not ITM UC [Canetti2020]). -/
theorem reactiveRandOfBitOT_concreteWitness_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR}
    (hA : (reactiveRandOfBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveRandOfBitOTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveRandProtocolOfBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfBitOT n cfg wRand C) A)
      (fun _ q => q) (reactiveRandOfBitOTErr n cfg wRand C) where
  eligible := ⟨hA.2.isPPT_compSim (reactiveRandSimOfBitOT_isPPT n C hR hwS hwI hwR hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_reactiveRandOfBitOT_compSim_le_of_exact n cfg wRand C κ (hCeval κ)
        A hCset Z z).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
      fun hq => advantage_reactiveRandOfBitOT_compSim_le n cfg wRand C κ q (hCeval κ) A Cset Z z
        (hq z hz)

/-- Real-side `Computational.ExecCap` of `reactiveRandProtocolOfBitOT` for every strict-PPT,
`AdversaryRequestCostBounded` adversary (no steadiness needed) and every `HasPolyRequestCost`
environment. -/
theorem execCap_reactiveRandProtocolOfBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveRandOfBitOTNetPort n) ctl
      (reactiveRandProtocolOfBitOT n cfg wRand C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfBitOT_isPPT n C hR hwS hwI hwR hC) hA hcostA Cset Z hZ

private theorem close_reactiveRandOfBitOT_of_cost
    (hcap : PolynomiallyBounded (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C))
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.Close
      (exec (reactiveRandProtocolOfBitOT n cfg wRand C) A Cset Z)
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfBitOT n cfg wRand C) A) Cset Z) := by
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveRandOfBitOTRealNetPort n) ctl hcostA Cset Z hcostZ) hdraw
  refine negligible_of_le (negligible_reactiveRandOfBitOTErr n C hcap hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  rw [show Game.advantage _ _ = advantage _ _ A _ Cset Z κ z from rfl, advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ :=
    exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ (hcalls κ z hz)
  have h := advantage_reactiveRandOfBitOT_compSim_le n cfg wRand C κ (q κ) (hCeval κ)
    (dummyAdversary n _ _) Cset (fun _ _ => prog) z (by rwa [absorbAdversary_dummy])
  rw [advantage_compSim, absorbAdversary_dummy] at h
  exact hle.trans h

/-- Direct dummy-adversary `Computational.Witness` for `reactiveRandProtocolOfBitOT` into
`Profile.execCut` of `fReactiveRandSFE` (synchronous-barrier / implicit-broadcast model,
`HasPolyRequestCost` environments, no call bound, not ITM UC [Canetti2020]). -/
theorem reactiveRandOfBitOT_execCut_dummy_witness_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveRandOfBitOTRealNetPort n)
      (reactiveRandOfBitOTExecCutSource n (reactiveRandOfBitOTRealNetPort n))
      (reactiveRandExecCutTarget n cfg wRand F (reactiveRandOfBitOTRealNetPort n))
      (reactiveRandProtocolOfBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      (dummyAdversary n _ _) (reactiveRandSimOfBitOT n cfg wRand C) where
  eligible := ⟨reactiveRandSimOfBitOT_isPPT n C hR hwS hwI hwR hC, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fReactiveRandSFE_of_cost n cfg wRand F
    (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
      hC).polynomiallyBounded
    (reactiveRandSimOfBitOT_isPPT n C hR hwS hwI hwR hC) Cset hZ.2⟩
  close Cset _ hZ :=
    (close_reactiveRandOfBitOT_of_cost n C
      (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand) hR hwS
        (hwI.unary_add' hwR) hC).polynomiallyBounded
      hCeval (reactiveRandOfBitOTExecCutSource_eligible_dummy n).2.requestCostBounded
      Cset hZ.2).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Designated `Computational.Witness` pairing every `SteadyAdversaryAdmissible` adversary `A` with
`compSim (reactiveRandSimOfBitOT n cfg wRand C) A` into `Profile.execCut` of `fReactiveRandSFE`
(synchronous-barrier / implicit-broadcast model, not ITM UC [Canetti2020]). -/
theorem reactiveRandOfBitOT_execCut_admissible_witness_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR}
    (hA : (reactiveRandOfBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveRandOfBitOTExecCutSource n ctl)
      (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocolOfBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfBitOT n cfg wRand C) A) where
  eligible := ⟨hA.2.isPPT_compSim (reactiveRandSimOfBitOT_isPPT n C hR hwS hwI hwR hC), trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fReactiveRandSFE_of_cost n cfg wRand F
    (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
      hC).polynomiallyBounded
    (hA.2.isPPT_compSim (reactiveRandSimOfBitOT_isPPT n C hR hwS hwI hwR hC)) Cset hZ.2⟩
  close Cset _ hZ := close_reactiveRandOfBitOT_of_cost n C
    (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand) hR hwS
      (hwI.unary_add' hwR) hC).polynomiallyBounded
    hCeval hA.2.requestCostBounded Cset hZ.2

/-- Asymptotic `Computational.EmulatesOn` of `fReactiveRandSFE n cfg wRand F` directly over local
ideal pairwise `fot Bool` alone into `Profile.execCut` (synchronous-barrier / implicit-broadcast
model, `SteadyAdversaryAdmissible` source, `HasPolyRequestCost` environments, neither
`Computational.Realizes` nor `BoundedEmulation` nor ITM UC [Canetti2020]). -/
theorem reactiveRandOfBitOT_emulatesOn_execCut_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandOfBitOTExecCutSource n ctl)
      (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocolOfBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol :=
  fun _ hA => ⟨_, reactiveRandOfBitOT_execCut_admissible_witness_of_syncBarrier n C hR hwS hwI hwR
    hC hCeval ctl hA⟩

/-- Uniform closed strict-PPT output law for the untruncated real execution of
`reactiveRandProtocolOfBitOT n cfg wRand C` (steadiness-free: requires only `A.IsPPT` and
`AdversaryRequestCostBounded`). -/
theorem isPPT_real_exec_reactiveRandOfBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveRandProtocolOfBitOT n cfg wRand C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfBitOT_isPPT n C hR hwS hwI hwR hC) hA hcostA Cset hZ hcostZ

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveRandSFE n cfg wRand F` with `compSim (reactiveRandSimOfBitOT n cfg wRand C) A`
(steadiness-free: absorbs `A` into `Z` and certifies `fReactiveRandSFE` directly). -/
theorem isPPT_ideal_exec_reactiveRandOfBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfBitOTNetQ n) (ReactiveRandOfBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfBitOT n cfg wRand C) A) Cset Z κ z) := by
  have hwO := computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS hC
  have hS := reactiveRandSimOfBitOT_isPPT n C hR hwS hwI hwR hC
  have hcaps := execCap_fReactiveRandSFE_of_cost n cfg wRand F hwO.polynomiallyBounded hS Cset
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveRandOfBitOTRealNetPort n) ctl hcostA Cset Z hcostZ)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (fReactiveRandSFE_isPPT n hR hwS (ComputableInPolyTime.unary_to_binary.comp hwI) hwR hwO
      hF).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2

end BitOTEmulation

/-! ### 3. Crown-jewel existential theorem for randomized poly-time reactive transitions -/

/-- **Randomized multi-round reactive polynomial-time `n`-party SFE over ideal bit OT**
(synchronous-barrier / implicit-broadcast stand-ins inherited from `ReactiveSFE.OfBitOT`, local
pairwise `fot Bool` with inline authenticated channels, exact per-round fixed-length uniform tapes
`BitString.uniformBits (wRand κ)`, fixed `n ≥ 1`, static corruption, single session,
corruption-gated abort, `SteadyAdversaryAdmissible` adversaries, `HasPolyRequestCost` environments,
zero computational hardness assumptions; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every randomized polynomial-time reactive transition `F` and unary-computable `maxRounds`,
`wState`, `wIn`, `wRand`, and `wOut`, there exists a single uniform transition-circuit family `C`
(compiled once from `reactiveRandDetF n cfg wRand F` before quantifying over `ctl`, `A`, `Cset`,
`Z`, and `draw`) such that `reactiveRandProtocolOfBitOT n cfg wRand C` is uniform strict PPT, has
negligible `reactiveRandOfBitOTErr` on every polynomial call schedule, admits the direct dummy
witness `reactiveRandSimOfBitOT n cfg wRand C`, emulates `fReactiveRandSFE n cfg wRand F` into
`Profile.execCut` over every control port and static corruption set, meets the call-indexed
concrete error bound (into uncapped `reactiveSFECallTarget`), and satisfies uniform closed
strict-PPT real and ideal execution output laws. -/
theorem exists_reactiveRandSFEOfBitOT_emulatesOn_of_syncBarrier (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (reactiveRandProtocolOfBitOT n cfg wRand C).IsPPT
        (reactiveSFEPartyPort n) (reactiveRandOfBitOTNetPort n) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => reactiveRandOfBitOTErr n cfg wRand C κ (q κ)) ∧
      Computational.Witness (reactiveSFEPartyPort n) (reactiveRandOfBitOTRealNetPort n)
        (reactiveRandOfBitOTExecCutSource n (reactiveRandOfBitOTRealNetPort n))
        (reactiveRandExecCutTarget n cfg wRand F (reactiveRandOfBitOTRealNetPort n))
        (reactiveRandProtocolOfBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
        (dummyAdversary n _ _) (reactiveRandSimOfBitOT n cfg wRand C) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
          (reactiveRandOfBitOTExecCutSource n ctl)
          (reactiveRandExecCutTarget n cfg wRand F ctl)
          (reactiveRandProtocolOfBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol ∧
        ∀ A, (reactiveRandOfBitOTExecCutSource n ctl).Eligible ctl A →
          Computational.ConcreteWitness (reactiveRandOfBitOTCallSource n ctl)
            (reactiveSFECallTarget n ctl)
            (reactiveRandProtocolOfBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
            A (compSim (reactiveRandSimOfBitOT n cfg wRand C) A) (fun _ q => q)
            (reactiveRandOfBitOTErr n cfg wRand C) ∧
          ∀ Cset Z, (reactiveRandOfBitOTExecCutSource n ctl).Tests
              (reactiveSFEPartyPort n) ctl A Cset Z →
            IsPPT encBool (fun κ z =>
              exec (reactiveRandProtocolOfBitOT n cfg wRand C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
              (compSim (reactiveRandSimOfBitOT n cfg wRand C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ :=
    exists_reactiveSFECircuitFamily n (cfg := reactiveRandDetCfg cfg wRand)
      hwS (hwI.unary_add' hwR) hwO (computable_reactiveRandDetF n hwS hwI hwR hF)
  have hcap := (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand)
    hR hwS (hwI.unary_add' hwR) hcode).polynomiallyBounded
  exact ⟨C, hcode, reactiveRandProtocolOfBitOT_isPPT n C hR hwS hwI hwR hcode,
    fun _ hq => negligible_reactiveRandOfBitOTErr n C hcap hq,
    reactiveRandOfBitOT_execCut_dummy_witness_of_syncBarrier n C hR hwS hwI hwR hcode hCeval,
    fun ctl => ⟨reactiveRandOfBitOT_emulatesOn_execCut_of_syncBarrier n C hR hwS hwI hwR hcode
        hCeval ctl,
      fun _ hA => ⟨reactiveRandOfBitOT_concreteWitness_of_syncBarrier n C hR hwS hwI hwR hcode
          hCeval ctl hA,
        fun Cset _ hZ =>
          ⟨isPPT_real_exec_reactiveRandOfBitOT_of_cost n C hR hwS hwI hwR hcode hA.1
              hA.2.requestCostBounded Cset hZ.1 hZ.2,
            isPPT_ideal_exec_reactiveRandOfBitOT_of_cost n C hR hwS hwI hwR hcode hF hA.1
              hA.2.requestCostBounded Cset hZ.1 hZ.2⟩⟩⟩⟩

/-! ### 4. Inline non-vacuity, boundary, and `#10521` separation witnesses -/

section InlineWitnesses

private def rrLatchCfg : ReactiveSFEParams where
  maxRounds := fun _ => 2
  wState := fun _ => 1
  wIn := fun _ => 1
  wOut := fun _ => 1

private def rrLatchF : ℕ × List Bool → List Bool := fun p =>
  let st := p.2.getD 0 false
  let x0 := p.2.getD 1 false
  let x1 := p.2.getD 2 false
  let r := p.2.getD 3 false
  let nxt := xor (xor st x0) r
  [nxt, nxt, xor x1 r]

private theorem rrLatchF_poly :
    ComputableInPolyTime rrLatchF (encProd encUnary encBits) encBits := by
  open ComputableInPolyTime in
  have hb := snd encUnary encBits
  have hst := bitsGetDWithInput hb (.const 0) false
  have hx0 := bitsGetDWithInput hb (.const 1) false
  have hx1 := bitsGetDWithInput hb (.const 2) false
  have hr := bitsGetDWithInput hb (.const 3) false
  have hnxt := bool_xor.comp ((bool_xor.comp (hst.prod hx0)).prod hr)
  have ho1 := bool_xor.comp (hx1.prod hr)
  have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (by fun_prop : ComputableInPolyTime (fun b : Bool => b) encBool encBool).of_enc_eq
      fun _ => rfl
  have hnxtS := hsingle.comp hnxt
  have ho1S := hsingle.comp ho1
  exact bitsFlatten ((cons encBits).comp (hnxtS.prod ((cons encBits).comp
    (hnxtS.prod ((cons encBits).comp (ho1S.prod (const [])))))))

private def rrProbeEnv {Q R : Type} :
    Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) Q R := fun _ _ => do
  let _ ← ProbOracleComp.query (.inl (0, .input 0 [true]))
  let _ ← ProbOracleComp.query (.inl (1, .input 0 [false]))
  let _ ← ProbOracleComp.query (.inl (0, .query 0))
  pure true

private theorem rrProbeEnv_isPPT {Q R : Type} (ctl : WordPort Q R) :
    (rrProbeEnv (Q := Q) (R := R)).IsPPT (reactiveSFEPartyPort 2) ctl := by
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have h0 := IsOraclePPTOn.query_take (Operation := Unit ⊕ Unit) (.inl ())
    (.const ((reactiveSFEPartyPort 2).query (0, .input 0 [true]))) hlim
  have h1 := IsOraclePPTOn.query_take (Operation := Unit ⊕ Unit) (.inl ())
    (.const ((reactiveSFEPartyPort 2).query (1, .input 0 [false]))) hlim
  have h2 := IsOraclePPTOn.query_take (Operation := Unit ⊕ Unit) (.inl ())
    (.const ((reactiveSFEPartyPort 2).query (0, .query 0))) hlim
  refine (h0.seq (h1.seq (h2.map (.const true)))).congr
    fun e _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [rrProbeEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.elim_inl,
    bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]

/-- Positive non-vacuity witness on the 2-party, 2-round randomized stateful latch `rrLatchF`
(genuinely carrying hidden state and sampling fresh 1-bit randomness per round): instantiates
`fReactiveRandSFE_isPPT`, ideal-`fReactiveSFE` `Profile.execCut` emulation, one-shot bit-OT
compilation (`exists_reactiveRandSFEOfBitOT_emulatesOn_of_syncBarrier`), and closed real/ideal
`IsPPT` output laws against the interactive `HasPolyRequestCost` environment `rrProbeEnv` at
non-downward-closed `Cset = {1}`. -/
private example :
    let pp := reactiveSFEPartyPort 2
    let np := reactiveRandOfBitOTRealNetPort 2
    let wR : ℕ → ℕ := fun _ => 1
    let idF := (fReactiveRandSFE 2 rrLatchCfg wR rrLatchF).toProtocol
    (fReactiveRandSFE 2 rrLatchCfg wR rrLatchF).IsPPT pp (reactiveSFEBackPort 2) ∧
    Computational.EmulatesOn pp dynEchoBitsPort
      (reactiveRandExecCutSource 2 dynEchoBitsPort)
      (reactiveRandExecCutTarget 2 rrLatchCfg wR rrLatchF dynEchoBitsPort)
      (reactiveRandProtocol 2 rrLatchCfg wR rrLatchF) idF ∧
    ∃ C : ReactiveSFECircuitFamily 2 (reactiveRandDetCfg rrLatchCfg wR),
      Computational.EmulatesOn pp np (reactiveRandOfBitOTExecCutSource 2 np)
        (reactiveRandExecCutTarget 2 rrLatchCfg wR rrLatchF np)
        (reactiveRandProtocolOfBitOT 2 rrLatchCfg wR C) idF ∧
      IsPPT encBool (fun κ z => exec (reactiveRandProtocolOfBitOT 2 rrLatchCfg wR C)
        (dummyAdversary 2 _ _) {1} rrProbeEnv κ z) ∧
      IsPPT encBool (fun κ z => exec idF
        (compSim (reactiveRandSimOfBitOT 2 rrLatchCfg wR C) (dummyAdversary 2 _ _))
        {1} rrProbeEnv κ z) := by
  have h2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := .const 2
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hD := reactiveRandOfBitOTExecCutSource_eligible_dummy 2
  let q0 := (reactiveSFEPartyPort 2).query (0, .input 0 [true])
  let q1 := (reactiveSFEPartyPort 2).query (1, .input 0 [false])
  let q2 := (reactiveSFEPartyPort 2).query (0, .query 0)
  have hcost : HasPolyRequestCost (reactiveSFEPartyPort 2) (reactiveRandOfBitOTRealNetPort 2)
      rrProbeEnv :=
    ⟨fun _ => q0.length + 1 + (q1.length + 1 + (q2.length + 1 + 0)), .const _, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  obtain ⟨C, _, _, _, _, hC⟩ := exists_reactiveRandSFEOfBitOT_emulatesOn_of_syncBarrier 2
    (cfg := rrLatchCfg) (wRand := fun _ => 1) h2 h1 h1 h1 h1 rrLatchF_poly
  obtain ⟨hEm, hAll⟩ := hC (reactiveRandOfBitOTRealNetPort 2)
  obtain ⟨_, hOut⟩ := hAll (dummyAdversary 2 _ _) hD
  obtain ⟨hReal, hIdeal⟩ := hOut {1} rrProbeEnv ⟨rrProbeEnv_isPPT _, hcost⟩
  exact ⟨fReactiveRandSFE_isPPT 2 h2 h1 (ComputableInPolyTime.unary_to_binary.comp h1) h1 h1
      rrLatchF_poly,
    reactiveRand_emulatesOn_execCut 2 (ComputableInPolyTime.unary_to_binary.comp h2) h1 h1 h1 h1
      rrLatchF_poly,
    C, hEm, hReal, hIdeal⟩

/-- Boundary witnesses: `n = 0` with `maxRounds = 0` (exact simulation, bit-OT advantage bound,
and negligibility), `n = 1` with `wState = 0` and `wRand = 1`, `n = 2` with `maxRounds = 0`, and
`n = 2` with `wRand = 0` recovering deterministic `fReactiveSFE` (both exact output law and
`Profile.execCut` witness transport). -/
private example (κ : ℕ) (z : List Bool) :
    let zCfg0 : ReactiveSFEParams :=
      { rrLatchCfg with maxRounds := fun _ => 0, wState := fun _ => 0 }
    let zCfg : ReactiveSFEParams := { rrLatchCfg with maxRounds := fun _ => 0 }
    let C0 : ReactiveSFECircuitFamily 0 (reactiveRandDetCfg zCfg0 (fun _ => 1)) := fun _ =>
      { size := 0, program := .empty, outputs := fun j => .input j }
    let slCfg : ReactiveSFEParams := { rrLatchCfg with wState := fun _ => 0 }
    let f0 := (fReactiveRandSFE 0 zCfg0 (fun _ => 1) rrLatchF).toProtocol
    (exec (reactiveRandProtocol 0 zCfg0 (fun _ => 1) rrLatchF) (dummyAdversary 0 _ _) ∅
        (fun _ _ => pure true) κ z).eval =
      (exec f0 (reactiveRandSim 0 zCfg0 (fun _ => 1) rrLatchF) ∅ (fun _ _ => pure true) κ z).eval ∧
    advantage (reactiveRandProtocolOfBitOT 0 zCfg0 (fun _ => 1) C0) f0
        (dummyAdversary 0 _ _) (compSim (reactiveRandSimOfBitOT 0 zCfg0 (fun _ => 1) C0)
          (dummyAdversary 0 _ _)) ∅ (fun _ _ => pure true) κ z ≤
      reactiveRandOfBitOTErr 0 zCfg0 (fun _ => 1) C0 κ 0 ∧
    Negligible (fun k => reactiveRandOfBitOTErr 0 zCfg0 (fun _ => 1) C0 k (k + 1)) ∧
    (∃ C1 : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg slCfg (fun _ => 1)),
      ComputableInPolyTime (fun k => (C1 k).code) encUnary Boolean.encCode) ∧
    (∃ C2 : ReactiveSFECircuitFamily 2 (reactiveRandDetCfg zCfg (fun _ => 1)),
      ComputableInPolyTime (fun k => (C2 k).code) encUnary Boolean.encCode) ∧
    (exec (fReactiveRandSFE 2 rrLatchCfg (fun _ => 0) rrLatchF).toProtocol
        (dummyAdversary 2 _ _) ∅ (fun _ _ => pure true) κ z).eval =
      (exec (fReactiveSFE 2 rrLatchCfg rrLatchF).toProtocol
        (dummyAdversary 2 _ _) ∅ (fun _ _ => pure true) κ z).eval ∧
    Computational.Witness (reactiveSFEPartyPort 2) (reactiveSFEIdealNetPort 2)
      (Computational.Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2)
        (reactiveSFEIdealNetPort 2)
        (fReactiveRandSFE 2 rrLatchCfg (fun _ => 0) rrLatchF).toProtocol)
      (Computational.Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2)
        (reactiveSFEIdealNetPort 2) (fReactiveSFE 2 rrLatchCfg rrLatchF).toProtocol)
      (fReactiveRandSFE 2 rrLatchCfg (fun _ => 0) rrLatchF).toProtocol
      (fReactiveSFE 2 rrLatchCfg rrLatchF).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) := by
  intro zCfg0 zCfg C0 slCfg f0
  have h0 : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encUnary := .const 0
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have h2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := .const 2
  obtain ⟨C1, hC1, _⟩ := exists_reactiveRandSFEOfBitOT_emulatesOn_of_syncBarrier 1
    (cfg := slCfg) (wRand := fun _ => 1) h2 h0 h1 h1 h1 rrLatchF_poly
  obtain ⟨C2, hC2, _⟩ := exists_reactiveRandSFEOfBitOT_emulatesOn_of_syncBarrier 2
    (cfg := zCfg) (wRand := fun _ => 1) h0 h1 h1 h1 h1 rrLatchF_poly
  exact ⟨eval_exec_reactiveRandSim_eq 0 zCfg0 (fun _ => 1) rrLatchF ∅ _ κ z,
    advantage_reactiveRandOfBitOT_compSim_le 0 zCfg0 (fun _ => 1) C0 κ 0
      (fun _ j => j.elim0) (dummyAdversary 0 _ _) ∅ _ z
      (by simpa [absorbAdversary_dummy] using OracleComp.IsCostBounded.pure _ 0),
    negligible_reactiveRandOfBitOTErr 0 C0
      ((PolynomiallyBounded.const 0).mono_of_le fun _ => by
        simp [reactiveSFECap, reactiveRandDetCfg, zCfg0])
      (PolynomiallyBounded.id.add (.const 1)),
    ⟨C1, hC1⟩, ⟨C2, hC2⟩,
    eval_exec_fReactiveRandSFE_eq_fReactiveSFE_of_wRand_eq_zero rrLatchF rfl _ ∅ _ z,
    witness_fReactiveRandSFE_fReactiveSFE_of_wRand_eq_zero rrLatchF (fun _ => rfl)
      (Adversary.isPPT_dummyAdversary 2 _)⟩

private theorem dynFeedbackEnv_absorb_queryBounded {NQ NR : Type} (Cset : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (absorbAdversary Cset (dynDoublingAdv 2 (RoutedNetQ 2 ReactiveSFEInput NQ)
        (RoutedNetR (SFEOutput (List Bool)) NR))
        (dynFeedbackEnv 2 ReactiveSFEInput (SFEOutput (List Bool))) κ z) 0 := by
  let M := liftAdversary (n := 2) (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
    (dynDoublingAdv 2 (RoutedNetQ 2 ReactiveSFEInput NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR) κ Cset)
  have hiter : ∀ k (w : List Bool) (u : M.State),
      OracleComp.IsQueryBounded (M.runFrom (OracleComp.iterate k (fun v =>
        ProbOracleComp.query (spec := execSpec 2 ReactiveSFEInput (SFEOutput (List Bool))
          (List Bool) (List Bool)) (.inr v)) w) u) 0 := by
    intro k
    induction k with
    | zero =>
      intro w u
      rw [OracleComp.iterate_zero, Machine.runFrom_pure]
      exact .pure _ 0
    | succ k ih =>
      intro w u
      rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, Machine.runFrom_query]
      exact ih (w ++ w) u
  have hbody (u : M.State) : OracleComp.IsQueryBounded
      (M.runFrom (OracleComp.iterate (κ + 1) (fun v =>
        ProbOracleComp.query (spec := execSpec 2 ReactiveSFEInput (SFEOutput (List Bool))
          (List Bool) (List Bool)) (.inr v)) [true] >>= fun _ => pure true) u) 0 := by
    rw [Machine.runFrom_bind]
    refine (hiter (κ + 1) [true] u).bind (m := 0) fun x => ?_
    rw [Machine.runFrom_pure]
    exact .pure _ 0
  simpa only [absorbAdversary, dynFeedbackEnv, Machine.link, Machine.run, StateT.run,
    M, liftAdversary, Machine.liftRight, dynDoublingAdv, ProbOracleComp.sample_pure, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def] using
      (hbody PUnit.unit).bind (m := 0) fun _ => .pure _ 0

/-- Sharp `#10521` echo-doubling separation for randomized reactive SFE over bit OT:
`dynDoublingAdv` is eligible and `dynFeedbackEnv` is admitted by `reactiveRandOfBitOTCallSource`
(at `q = 0`) with a `ConcreteWitness` into uncapped `reactiveSFECallTarget`, yet
`compSim (reactiveRandSimOfBitOT …) dynDoublingAdv` fails `Profile.execCut` of `fReactiveRandSFE`
and `reactiveRandOfBitOTExecCutSource` rejects `dynFeedbackEnv`. -/
private example (Cset : Finset (Fin 2)) :
    let pp := reactiveSFEPartyPort 2
    let wR : ℕ → ℕ := fun _ => 1
    let A := dynDoublingAdv 2 (RoutedNetQ 2 ReactiveSFEInput (ReactiveRandOfBitOTNetQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfBitOTNetR 2))
    let Z := dynFeedbackEnv 2 ReactiveSFEInput (SFEOutput (List Bool))
    let idF := (fReactiveRandSFE 2 rrLatchCfg wR rrLatchF).toProtocol
    ∃ C : ReactiveSFECircuitFamily 2 (reactiveRandDetCfg rrLatchCfg wR),
      let S := compSim (reactiveRandSimOfBitOT 2 rrLatchCfg wR C) A
      (reactiveRandOfBitOTExecCutSource 2 dynEchoBitsPort).Eligible dynEchoBitsPort A ∧
      (reactiveRandOfBitOTCallSource 2 dynEchoBitsPort).tester 0 0 A Cset Z (fun _ => pure []) ∧
      Computational.ConcreteWitness
        (reactiveRandOfBitOTCallSource 2 dynEchoBitsPort)
        (reactiveSFECallTarget 2 dynEchoBitsPort)
        (reactiveRandProtocolOfBitOT 2 rrLatchCfg wR C) idF A S
        (fun _ q => q) (reactiveRandOfBitOTErr 2 rrLatchCfg wR C) ∧
      ¬ (reactiveRandExecCutTarget 2 rrLatchCfg wR rrLatchF dynEchoBitsPort).Tests
          pp dynEchoBitsPort S Cset Z ∧
      ¬ (reactiveRandOfBitOTExecCutSource 2 dynEchoBitsPort).Tests
          pp dynEchoBitsPort A Cset Z := by
  have h2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := .const 2
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  obtain ⟨C, _, _, _, _, hC⟩ := exists_reactiveRandSFEOfBitOT_emulatesOn_of_syncBarrier 2
    (cfg := rrLatchCfg) (wRand := fun _ => 1) h2 h1 h1 h1 h1 rrLatchF_poly
  obtain ⟨_, hAll⟩ := hC dynEchoBitsPort
  have hA : (reactiveRandOfBitOTExecCutSource 2 dynEchoBitsPort).Eligible dynEchoBitsPort
      (dynDoublingAdv 2 _ _) :=
    ⟨dynDoublingAdv_isPPT 2 _, dynDoublingAdv_steady 2 _⟩
  obtain ⟨hcw, _⟩ := hAll _ hA
  have hnoS : ¬ Computational.AdversaryCap (reactiveSFEPartyPort 2) (reactiveSFEIdealNetPort 2)
      dynEchoBitsPort (compSim (reactiveRandSimOfBitOT 2 rrLatchCfg (fun _ => 1) C)
        (dynDoublingAdv 2 _ _)) Cset (dynFeedbackEnv 2 _ _) :=
    not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 2) (reactiveSFEIdealNetPort 2) Cset
      fun _ _ s => ⟨s, by
        simp only [compSim, Machine.comp, dynDoublingAdv, StateT.run, Machine.runFrom_pure,
          map_pure]
        rfl⟩
  refine ⟨C, hA, .inr fun z _ => dynFeedbackEnv_absorb_queryBounded Cset 0 z, hcw,
    fun ⟨_, hAdv, _⟩ => hnoS hAdv, fun h => ?_⟩
  have hcap := execCap_fReactiveRandSFE_of_cost 2 rrLatchCfg (fun _ => 1) rrLatchF (.const 1)
    hcw.eligible.1 Cset h.2
  exact hnoS hcap.1

end InlineWitnesses

end Cslib.Crypto.Protocols.UC

end
