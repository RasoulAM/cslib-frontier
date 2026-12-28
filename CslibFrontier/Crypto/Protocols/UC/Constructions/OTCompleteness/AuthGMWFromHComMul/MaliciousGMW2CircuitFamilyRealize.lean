/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition

/-!
# Uniform circuit-family two-party malicious GMW over `fHComMulWord`

Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (falls short of a
distributed, party-local, corruption-set-independent UC realization, unrestricted
`Computational.Realizes`, `Computational.BoundedEmulation`, and interactive Turing machine UC
[Canetti2020]; `#1212`, `#5285`, `#5293`, and `#10521` remain open). The composed protocol
`maliciousGMW2CircuitFamilyProtocol` inherits `authGMW2HybridWord`'s monolithic
`AGMWNetQ.finalizeWire` barrier (reading both honest parties' uncommunicated wire-command lists,
branching on corruption membership in `netMaybeCanFinalizeWord`, and atomically marking honest ready
logs via `agmwSetReadyWord`) and `Finset.Nonempty`-gated `AGMWNetQ.abort` (`agmwSetAbortWord`), and
runs over the local ideal hybrid `fHComMulWord`.

Within that boundary, this module composes `maliciousGMWCircuitFamilyHybrid` (at two parties) with
`authGMW2WordProtocol` at capacity `gmwCircuitFamilyCap` to emulate `fsfeCircuitFamily` for a
`κ`-indexed family of De Morgan Boolean circuits
`C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)` directly over
`fHComMulWord (authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C))`, with **exact zero error** across
all four static corruption sets `∅`, `{0}`, `{1}`, and `{0, 1}`, and **without**
`SteadyAdversaryAdmissible` in any profile or theorem.

## Exact simulation and steadiness-free composition

Both hops are exact (`eval_exec_maliciousGMWCircuitFamily_compSim_eq` and
`eval_exec_authGMW2Word_dummy_eq`). The computable straight-line simulator
`maliciousGMW2CircuitFamilyDummySim` lifts the slot-clamped `agmwClampedSimWord`
(`AuthGMWFromHComMul.WordExecCut`) through `hybridSim` on top of `maliciousGMWCircuitFamilySim`,
fixed by `(wIn, wOut, C)` before any control port, adversary, corruption set, environment, or
sampler; general adversaries use `compSim`. Because `eval_exec_agmwClampedSimWord_eq` shows the
clamp never alters reachable executions against `fAuthGMWWord`, the composite achieves exact
`ProbComp.eval` equality (advantage `0`) for every circuit family, adversary, corruption set,
environment, and auxiliary input. Combining `length_reply_maliciousGMWCircuitFamilySim_le` (constant
`3 * 2 + 14`) with `agmwClampedSimWord_reply_le` gives a state-independent linear-in-query reply
bound (`length_reply_maliciousGMW2CircuitFamilyDummySim_le`) with a `PolynomiallyBounded` offset in
`κ`, so `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply_poly` certifies `compSim` for
every strict-PPT `AdversaryRequestCostBounded` adversary without `SteadyAdversaryAdmissible`.

## Model boundary

Every result is an intermediate step (not a registered textbook endpoint), neither
`Computational.Realizes` nor `Computational.BoundedEmulation`, in this library's two-party,
single-session, static-corruption, pull-based, uniform strict-PPT word-port UC model, with zero
computational hardness assumptions and no claimed equivalence to ITM UC [Canetti2020]:

* **Synchronous barrier and ideal hybrid (`#1212`).** Retains `AGMWNetQ.finalizeWire` (checking
  both parties via `netMaybeCanFinalizeWord`) and `Finset.Nonempty`-gated `AGMWNetQ.abort` (making
  no `fHComMulWord` calls); all witness and emulation theorems carry `_of_syncBarrier`.
  `fHComMulWord` (at `authGMW2MulCap` of `gmwCircuitFamilyCap`) remains a local, simulator-emulated
  ideal hybrid; lowering it to `fHComAndWord`, `fHCom2Word`, `fMulOTWord`, and `fot` lives in
  sibling modules.
* **Adversaries (`#5293`).** Both source profiles and `isPPT_compSim_maliciousGMW2CircuitFamilySim`
  drop `SteadyAdversaryAdmissible` (admitting stateful reply-retaining adversaries) and require only
  strict PPT plus `AdversaryRequestCostBounded` (a `PolyBounded` per-activation request-cost bound
  over all states and untruncated replies; lifting it to `Computational.Profile.all` stays open in
  `#5293`). `dummyAdversary` is eligible and has direct witnesses without `compSim`.
* **Uncapped vs. execution-capped targets (`#10521`, `#11047`).** `maliciousGMW2CircuitFamilySource`
  and `maliciousGMW2CircuitFamilyRuntimeSource` target the reused uncapped
  `maliciousGMWCircuitFamilyTarget` and `maliciousGMWCircuitFamilyRuntimeTarget`.
  `maliciousGMW2CircuitFamilyExecCutSource` restricts environments to `HasPolyRequestCost` (total
  `WordInterface.requestCost` bounded over all reply sequences, not only reachable ones, excluding
  reply-feedback environments even for `dummyAdversary` since `sfeFamilyPartyPort` and
  `agmwRealNetPort` carry unbounded-length reply types) and targets the reused
  `Computational.Profile.execCut` profile `maliciousGMWCircuitFamilyExecCutTarget`.
  `Computational.ConcreteProfile.ofRuntime` bounds only
  `(Z, draw)` (reply-cap floor `0`, identity budget map). `Computational.Close` quantifies over
  uniform strict-PPT samplers rather than non-uniform advice, though the `ProbComp.eval` equalities
  hold pointwise for every `z : List Bool`.
* **Uniformity (`#5285`).** Strict-PPT, execution-cap, and emulation theorems assume only
  unary-to-unary polynomial-time `wIn` and polynomial-time `κ ↦ (C κ).code` into `Boolean.encCode`;
  bounds on `wOut` and `gmwCircuitFamilyCap` are derived.
  `execCap_maliciousGMW2CircuitFamilyProtocol_of_cost` keeps both premises to reuse
  `Computational.execCap_of_cost` (and drops `Environment.IsPPT`). Exact equalities, zero advantage,
  and `length_reply_maliciousGMW2CircuitFamilyDummySim_le` assume no uniformity. Fixed-circuit
  malicious-GMW realization modules are not imported directly or transitively.
* **Computability and visibility.** Every port, protocol, simulator, and source profile here is
  computable. `maliciousGMW2CircuitFamilyDummySim` is non-exposed so
  `AuthGMWFromHComMul.WordExecCut` remains a private import; callers use its strict-PPT,
  linear-reply, `compSim`, and exact-execution theorems.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyCompNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyRealNetPort`: computable unrouted and
  statically routed binary network word ports, independent of `κ` and the circuit family.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyProtocol`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyDummySim`: computable composed protocol over
  `fHComMulWord` and its computable straight-line slot-clamped simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilySource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyExecCutSource`: computable uncapped,
  `Computational.RuntimeBudget`-indexed, and execution-capped source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilySource_eligible_dummy`: `dummyAdversary`
  eligibility for both `maliciousGMW2CircuitFamilySource` and
  `maliciousGMW2CircuitFamilyExecCutSource`.
* `Cslib.Crypto.Protocols.UC.length_reply_maliciousGMW2CircuitFamilyDummySim_le`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2CircuitFamily_dummy_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2CircuitFamily_compSim_eq`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamily_compSim_eq_zero`: uniformity-free
  linear reply bound, exact zero-error execution equalities, and zero pointwise advantage.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyDummySim_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2CircuitFamilySim`: uniform strict-PPT
  certificates and steadiness-free `compSim` closure.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_emulatesOn_of_syncBarrier`: zero-error
  concrete and asymptotic emulation into the uncapped target.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMW2CircuitFamilyProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_execCut_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_execCut_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_execCut_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamily_emulatesOn_execCut_of_syncBarrier`:
  real-side `Computational.ExecCap` and zero-error concrete and asymptotic emulation into
  `maliciousGMWCircuitFamilyExecCutTarget`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMW2CircuitFamily_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMW2CircuitFamily_of_cost`: steadiness-free
  closed strict-PPT output laws for the untruncated ideal and real executions.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest Boolean-circuit evaluation
  background (this construction uses committed authenticated shares rather than the ZK compiler of
  Sections 7.5.3–7.5.4).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Ports, protocol, simulator, and source profiles -/

/-- Unrouted binary network port of `maliciousGMW2CircuitFamilyProtocol`: the outer `Unit` channel
beside `agmwRealNetPort`. Declared here to avoid importing fixed-circuit malicious-GMW realization
modules. -/
abbrev maliciousGMW2CircuitFamilyCompNetPort :
    WordPort (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) agmwRealNetPort

/-- Statically routed real-world binary network port of `maliciousGMW2CircuitFamilyProtocol`,
independent of `κ` and of the circuit family. -/
abbrev maliciousGMW2CircuitFamilyRealNetPort :
    WordPort (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AGMWRealR)) :=
  WordPort.sum (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyCompNetPort

/-- Library construction (no cited definition): two-party uniform circuit-family malicious GMW
protocol for `C` over local ideal `fHComMulWord`, composing `maliciousGMWCircuitFamilyHybrid` with
`authGMW2WordProtocol` at `gmwCircuitFamilyCap 2 wIn wOut C`. Inherits `authGMW2HybridWord`'s
monolithic `AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated `AGMWNetQ.abort`
(`#1212`, `#5285`). -/
@[expose] def maliciousGMW2CircuitFamilyProtocol (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) :=
  compose (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C)
    (authGMW2WordProtocol (gmwCircuitFamilyCap 2 wIn wOut C))

/-- Library construction (no cited definition): computable straight-line dummy-adversary simulator
for `maliciousGMW2CircuitFamilyProtocol wIn wOut C` against `fsfeCircuitFamily 2 wIn wOut C`,
lifting `agmwClampedSimWord` via `hybridSim` onto `maliciousGMWCircuitFamilySim`. Fixed before any
control port, adversary, corruption set, environment, or sampler; kept non-exposed so
`AuthGMWFromHComMul.WordExecCut` stays a private import. -/
def maliciousGMW2CircuitFamilyDummySim (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AGMWRealR))
      (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2) :=
  compSim (maliciousGMWCircuitFamilySim 2 wIn wOut C)
    (hybridSim (agmwClampedSimWord (gmwCircuitFamilyCap 2 wIn wOut C)))

/-- Library definition (no cited definition): uncapped real-world profile for
`maliciousGMW2CircuitFamilyProtocol` over `control`, requiring `AdversaryRequestCostBounded`
(without `SteadyAdversaryAdmissible`, `#5293`) and placing no extra condition on strict-PPT
environments. -/
@[expose] def maliciousGMW2CircuitFamilySource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R where
  network := maliciousGMW2CircuitFamilyRealNetPort
  adversary := AdversaryRequestCostBounded maliciousGMW2CircuitFamilyRealNetPort control
  tester _ _ _ := True

/-- Library definition (no cited definition): `maliciousGMW2CircuitFamilySource control` indexed by
`Computational.RuntimeBudget`, with reply-cap floor `0` (`#11047`). -/
@[expose] def maliciousGMW2CircuitFamilyRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
    (maliciousGMW2CircuitFamilySource control) (fun _ => 0)

/-- Library definition (no cited definition): `maliciousGMW2CircuitFamilySource control` restricted
to `HasPolyRequestCost` environments (`#10521`), independent of adversary, simulator, circuit
family, and corruption set, and without `SteadyAdversaryAdmissible` (`#5293`). -/
@[expose] def maliciousGMW2CircuitFamilyExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R :=
  { maliciousGMW2CircuitFamilySource control with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort 2) control Z }

/-- `dummyAdversary` is eligible for `maliciousGMW2CircuitFamilySource` (and definitionally for
`maliciousGMW2CircuitFamilyExecCutSource`) at `maliciousGMW2CircuitFamilyRealNetPort`. -/
theorem maliciousGMW2CircuitFamilySource_eligible_dummy :
    (maliciousGMW2CircuitFamilySource maliciousGMW2CircuitFamilyRealNetPort).Eligible
      maliciousGMW2CircuitFamilyRealNetPort (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 maliciousGMW2CircuitFamilyRealNetPort,
    adversaryRequestCostBounded_dummyAdversary 2 maliciousGMW2CircuitFamilyRealNetPort⟩

/-! ### Uniformity-free linear reply bound and exact execution identities -/

/-- State-independent linear-in-query reply-length bound for
`maliciousGMW2CircuitFamilyDummySim wIn wOut C`, holding for every (possibly non-uniform) circuit
family, (possibly unreachable) state `s`, and arbitrary oracle replies. -/
theorem length_reply_maliciousGMW2CircuitFamilyDummySim_le (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2))
    (q : RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AGMWRealQ))
    (s : (maliciousGMW2CircuitFamilyDummySim wIn wOut C κ Cset).State)
    {y : RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AGMWRealR) ×
      (maliciousGMW2CircuitFamilyDummySim wIn wOut C κ Cset).State}
    (hy : y ∈ OracleComp.support
      (((maliciousGMW2CircuitFamilyDummySim wIn wOut C κ Cset).handle q).run s)) :
    (maliciousGMW2CircuitFamilyRealNetPort.reply y.1).length ≤
      32 * (maliciousGMW2CircuitFamilyRealNetPort.query q).length +
        64 * (encNat (6 * gmwCircuitFamilyCap 2 wIn wOut C κ + 1)).length + 140 := by
  let cap := gmwCircuitFamilyCap 2 wIn wOut C
  let sOutM := maliciousGMWCircuitFamilySim 2 wIn wOut C κ Cset
  let sInM := hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) (agmwClampedSimWord cap) κ Cset
  rcases s with ⟨sIn, sOut⟩
  change y ∈ OracleComp.support (Equiv.prodAssoc _ _ _ <$>
    sOutM.runFrom ((sInM.handle q).run sIn) sOut) at hy
  have houter (q' : GMWCircuitFamilyRealQ 2)
      (hq : (sInM.handle q).run sIn = (StateT.lift (outerReply <$> queryNet q')).run sIn) :
      (maliciousGMW2CircuitFamilyRealNetPort.reply y.1).length ≤ 140 := by
    rw [hq, StateT.run_lift, bind_pure_comp, Functor.map_map, Machine.runFrom_map,
      Machine.runFrom_query, Functor.map_map] at hy
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have hlen := length_reply_maliciousGMWCircuitFamilySim_le 2 wIn wOut C κ Cset q' sOut hz
    change (maliciousGMW2CircuitFamilyRealNetPort.reply (outerReply z.1)).length ≤ 140
    rcases z with ⟨o | u | _, _⟩
    · change ((sfeFamilyPartyPort 2).reply o).length + 1 ≤ 140
      change ((sfeFamilyPartyPort 2).reply o).length + 1 ≤ 3 * 2 + 14 at hlen
      omega
    · cases u
      exact (show (2 : ℕ) ≤ 140 by omega)
    · change ((sfeFamilyPartyPort 2).reply none).length + 1 ≤ 140
      rw [length_sfeFamilyPartyPort_reply]
      decide
  rcases q with pq | u | subQ
  · exact (houter (.inl pq) rfl).trans (Nat.le_add_left _ _)
  · exact (houter (.inr (.inl u)) rfl).trans (Nat.le_add_left _ _)
  · obtain ⟨⟨⟨r, sIn'⟩, _⟩, hrun, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    let sIn₀ : (agmwClampedSimWord cap κ Cset).State := sIn
    let tag : AGMWRealR → RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AGMWRealR) :=
      fun r' => .inr (.inr r')
    have hsub : (r, sIn') ∈ OracleComp.support
        (liftSubNet ((tag <$> (agmwClampedSimWord cap κ Cset).handle subQ).run sIn₀)) :=
      sOutM.mem_support_runFrom_fst _ sOut hrun
    rw [liftSubNet, OracleComp.support, OracleComp.supportWith_interpret] at hsub
    have hmap := OracleComp.supportWith_mono (fun _ => Set.subset_univ _) _ hsub
    rw [StateT.run_map tag ((agmwClampedSimWord cap κ Cset).handle subQ) sIn₀] at hmap
    obtain ⟨u, hu, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hmap
    obtain rfl := (Prod.mk.inj heq).1
    have hrep := agmwClampedSimWord_reply_le cap κ Cset subQ sIn₀ hu
    change (agmwRealNetPort.reply u.1).length + 1 + 1 ≤
      32 * ((agmwRealNetPort.query subQ).length + 1 + 1) +
        64 * (encNat (6 * cap κ + 1)).length + 140
    omega

/-- Intermediate synchronous-barrier `#1212` step (retains `AGMWNetQ.finalizeWire` and
`Finset.Nonempty`-gated `AGMWNetQ.abort` over local ideal `fHComMulWord`; not ITM UC
[Canetti2020]): exact zero-error `ProbComp.eval` equality against `dummyAdversary` for every
(possibly non-uniform) circuit family, static corruption set `Cset`, environment `Z`, `κ`, and
`z`. -/
theorem eval_exec_maliciousGMW2CircuitFamily_dummy_eq (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AGMWRealR)))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
        (dummyAdversary 2 _ _) Cset Z κ z).eval =
      (exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (maliciousGMW2CircuitFamilyDummySim wIn wOut C) Cset Z κ z).eval := by
  have hclamp := eval_exec_agmwClampedSimWord_eq (gmwCircuitFamilyCap 2 wIn wOut C)
    (dummyAdversary 2 AGMWRealQ AGMWRealR) Cset
    (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C) Z) κ z
  simp only [exec_compSim, absorbAdversary_dummy] at hclamp
  unfold maliciousGMW2CircuitFamilyDummySim
  rw [maliciousGMW2CircuitFamilyProtocol, exec_compose_dummy, eval_exec_authGMW2Word_dummy_eq,
    ← hclamp, ← eval_exec_compose_hybridSim, ← maliciousGMWCircuitFamilyProtocol,
    eval_exec_maliciousGMWCircuitFamily_compSim_eq]

/-- Intermediate synchronous-barrier `#1212` step (retains `AGMWNetQ.finalizeWire` and
`Finset.Nonempty`-gated `AGMWNetQ.abort` over local ideal `fHComMulWord`; not ITM UC
[Canetti2020]): exact zero-error `ProbComp.eval` equality for any (possibly unbounded) adversary
`A` and `compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A`, across every circuit family,
static corruption set `Cset`, environment `Z`, `κ`, and `z`. -/
theorem eval_exec_maliciousGMW2CircuitFamily_compSim_eq (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2CircuitFamilyProtocol wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim]
  exact eval_exec_maliciousGMW2CircuitFamily_dummy_eq wIn wOut C Cset
    (absorbAdversary Cset A Z) κ z

/-- Intermediate synchronous-barrier `#1212` step (retains `AGMWNetQ.finalizeWire` and
`Finset.Nonempty`-gated `AGMWNetQ.abort` over local ideal `fHComMulWord`; not ITM UC
[Canetti2020]): exact zero pointwise distinguishing advantage for any adversary `A` and
`compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A`, across every circuit family, static
corruption set `Cset`, environment `Z`, `κ`, and `z`. -/
theorem advantage_maliciousGMW2CircuitFamily_compSim_eq_zero (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A) Cset Z κ z = 0 := by
  rw [advantage, eval_exec_maliciousGMW2CircuitFamily_compSim_eq, Game.advantage_self]

/-! ### Uniform strict-PPT certificates, emulation, and `Profile.execCut` hardening -/

section Uniform

variable {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)

include hwIn hC

/-- Uniform strict-PPT certificate for `maliciousGMW2CircuitFamilyProtocol wIn wOut C` over
`(sfeFamilyPartyPort 2, maliciousGMW2CircuitFamilyCompNetPort)` (retains `authGMW2HybridWord`'s
synchronous barrier over local ideal `fHComMulWord`; pull-based word-port model, not ITM UC
[Canetti2020]; `#1212`, `#5285`). -/
theorem maliciousGMW2CircuitFamilyProtocol_isPPT :
    (maliciousGMW2CircuitFamilyProtocol wIn wOut C).IsPPT
      (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyCompNetPort :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose 2 C hwIn hC
    (authGMW2WordProtocol_isPPT (computableInPolyTime_gmwCircuitFamilyCap 2 hwIn hC))

/-- Uniform strict-PPT certificate for `maliciousGMW2CircuitFamilyDummySim wIn wOut C` over
`(sfeFamilyIdealNetPort 2, maliciousGMW2CircuitFamilyRealNetPort)` (pull-based word-port model, not
ITM UC [Canetti2020]; `#1212`, `#5285`). -/
theorem maliciousGMW2CircuitFamilyDummySim_isPPT :
    (maliciousGMW2CircuitFamilyDummySim wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort 2) maliciousGMW2CircuitFamilyRealNetPort :=
  isPPT_compSim_maliciousGMWCircuitFamilySim 2 C hwIn hC _
    (Adversary.IsPPT.hybridSim (sfeFamilyPartyPort 2)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (agmwClampedSimWord_isPPT (computableInPolyTime_gmwCircuitFamilyCap 2 hwIn hC)))

/-- Every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without
`SteadyAdversaryAdmissible`, `#5293`) compiles via `maliciousGMW2CircuitFamilyDummySim wIn wOut C`
to a uniform strict-PPT adversary against `sfeFamilyIdealNetPort 2`. -/
theorem isPPT_compSim_maliciousGMW2CircuitFamilySim {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyRealNetPort control A) :
    (compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort 2) control := by
  have hcap := polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC
  have hoff : PolynomiallyBounded (fun κ =>
      64 * (encNat (6 * gmwCircuitFamilyCap 2 wIn wOut C κ + 1)).length + 140) :=
    PolynomiallyBounded.mono_of_le
      (g := fun κ => 64 * (6 * gmwCircuitFamilyCap 2 wIn wOut C κ + 1) + 140)
      (by fun_prop) fun _ => Nat.add_le_add_right
        (Nat.mul_le_mul_left 64 (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self)) 140
  exact hAcost.isPPT_compSim_of_linearReply_poly hA
    (maliciousGMW2CircuitFamilyDummySim_isPPT C hwIn hC) 32 _ hoff fun p q s _ hy =>
      length_reply_maliciousGMW2CircuitFamilyDummySim_le wIn wOut C p.secParam p.corrupted q s
        (ProbOracleComp.support_lowerWith_subset _ _ _ hy)

/-- Intermediate synchronous-barrier step toward `#1212` and `#5285` (not `Computational.Realizes`
or ITM UC [Canetti2020]; retains `AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal
`fHComMulWord`, `AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible` `#5293`, uncapped
target `#10521`, `RuntimeBudget` on `(Z, draw)` only `#11047`): zero-error
`Computational.ConcreteWitness` with identity budget map across all four static corruption sets. -/
theorem maliciousGMW2CircuitFamily_concreteWitness_of_syncBarrier
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2CircuitFamilySource control).Eligible control A) :
    Computational.ConcreteWitness (maliciousGMW2CircuitFamilyRuntimeSource control)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 control)
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A)
      (fun _ b => b) (fun _ _ => 0) :=
  .of_eval_eq ⟨isPPT_compSim_maliciousGMW2CircuitFamilySim C hwIn hC hA.1 hA.2, trivial⟩
    (fun _ _ _ _ _ h => h) (eval_exec_maliciousGMW2CircuitFamily_compSim_eq wIn wOut C A)

/-- Intermediate synchronous-barrier step toward `#1212` and `#5285` (not `Computational.Realizes`
or ITM UC [Canetti2020]; retains `AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal
`fHComMulWord`, `AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible` `#5293`, uncapped
target `#10521`, `RuntimeBudget` on `(Z, draw)` only `#11047`): zero-error
`Computational.ConcreteEmulates` with identity budget map across all four static corruption sets. -/
theorem maliciousGMW2CircuitFamily_concreteEmulates_of_syncBarrier
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyRuntimeSource control)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 control)
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, maliciousGMW2CircuitFamily_concreteWitness_of_syncBarrier C hwIn hC control hA⟩

/-- Intermediate synchronous-barrier step toward `#1212` and `#5285` (not `Computational.Realizes`
or ITM UC [Canetti2020]; retains `AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal
`fHComMulWord`, uncapped target `#10521`): asymptotic `Computational.Witness` pairing
`dummyAdversary` directly with `maliciousGMW2CircuitFamilyDummySim wIn wOut C` across all four
static corruption sets. -/
theorem maliciousGMW2CircuitFamily_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyRealNetPort
      (maliciousGMW2CircuitFamilySource maliciousGMW2CircuitFamilyRealNetPort)
      (maliciousGMWCircuitFamilyTarget 2 _ _)
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySim wIn wOut C) :=
  ⟨⟨maliciousGMW2CircuitFamilyDummySim_isPPT C hwIn hC, trivial⟩, fun _ _ h => h,
    fun Cset Z _ => .of_eval_eq (eval_exec_maliciousGMW2CircuitFamily_dummy_eq wIn wOut C Cset Z)⟩

/-- Intermediate synchronous-barrier step toward `#1212` and `#5285` (not `Computational.Realizes`
or ITM UC [Canetti2020]; retains `AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal
`fHComMulWord`, `AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible` `#5293`, uncapped
target `#10521`): asymptotic `Computational.Witness` pairing any eligible `A` with
`compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A` across all four static corruption
sets. -/
theorem maliciousGMW2CircuitFamily_witness_of_syncBarrier
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2CircuitFamilySource control).Eligible control A) :
    Computational.Witness (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilySource control) (maliciousGMWCircuitFamilyTarget 2 Q R)
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A) :=
  (maliciousGMW2CircuitFamily_concreteWitness_of_syncBarrier C hwIn hC control
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate synchronous-barrier step toward `#1212` and `#5285` (not `Computational.Realizes`
or ITM UC [Canetti2020]; retains `AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal
`fHComMulWord`, `AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible` `#5293`, uncapped
target `#10521`): asymptotic `Computational.EmulatesOn` of `fsfeCircuitFamily 2 wIn wOut C` by
`maliciousGMW2CircuitFamilyProtocol wIn wOut C` across all four static corruption sets. -/
theorem maliciousGMW2CircuitFamily_emulatesOn_of_syncBarrier
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilySource control) (maliciousGMWCircuitFamilyTarget 2 Q R)
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol :=
  (maliciousGMW2CircuitFamily_concreteEmulates_of_syncBarrier C hwIn hC
    control).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_zero

/-- Real-side `Computational.ExecCap` (`#10521`) for `maliciousGMW2CircuitFamilyProtocol wIn wOut C`
against any strict-PPT `AdversaryRequestCostBounded` adversary `A` (without
`SteadyAdversaryAdmissible`) and any `HasPolyRequestCost` environment `Z` (without
`Environment.IsPPT`). The ideal-side counterpart is `execCap_fsfeCircuitFamily_of_cost`. -/
theorem execCap_maliciousGMW2CircuitFamilyProtocol_of_cost {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyRealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyCompNetPort control
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C) A Cset Z :=
  Computational.execCap_of_cost (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyCompNetPort
    control (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMW2CircuitFamilyProtocol_isPPT C hwIn hC) hA hAcost Cset Z hcost

/-- Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]; retains
`AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal `fHComMulWord`,
`AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`
environments, `RuntimeBudget` on `(Z, draw)` only `#11047`): zero-error
`Computational.ConcreteWitness` between `Computational.ConcreteProfile.ofRuntime` lifts (reply-cap
floor `0`) into `maliciousGMWCircuitFamilyExecCutTarget`. -/
theorem maliciousGMW2CircuitFamily_execCut_concreteWitness_of_syncBarrier
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2CircuitFamilyExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyExecCutSource control) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
        (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control) (fun _ => 0))
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A)
      (fun _ b => b) (fun _ _ => 0) :=
  let hS := isPPT_compSim_maliciousGMW2CircuitFamilySim C hwIn hC hA.1 hA.2
  .of_eval_eq ⟨hS, trivial⟩
    (fun _ _ Cset _ _ ⟨hcost, hrest⟩ => ⟨execCap_fsfeCircuitFamily_of_cost 2 C
      (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) hS Cset hcost, hrest⟩)
    (eval_exec_maliciousGMW2CircuitFamily_compSim_eq wIn wOut C A)

/-- Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]; retains
`AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal `fHComMulWord`,
`AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`
environments, `RuntimeBudget` on `(Z, draw)` only `#11047`): zero-error
`Computational.ConcreteEmulates` into the `Computational.ConcreteProfile.ofRuntime` lift (reply-cap
floor `0`) of `maliciousGMWCircuitFamilyExecCutTarget`. -/
theorem maliciousGMW2CircuitFamily_execCut_concreteEmulates_of_syncBarrier
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyExecCutSource control) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
        (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control) (fun _ => 0))
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA =>
    ⟨_, maliciousGMW2CircuitFamily_execCut_concreteWitness_of_syncBarrier C hwIn hC control hA⟩

/-- Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]; retains
`AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal `fHComMulWord`, `HasPolyRequestCost`
environments): asymptotic `Computational.Witness` pairing `dummyAdversary` directly with
`maliciousGMW2CircuitFamilyDummySim wIn wOut C` into `maliciousGMWCircuitFamilyExecCutTarget`
across all four static corruption sets. -/
theorem maliciousGMW2CircuitFamily_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyRealNetPort
      (maliciousGMW2CircuitFamilyExecCutSource maliciousGMW2CircuitFamilyRealNetPort)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C maliciousGMW2CircuitFamilyRealNetPort)
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySim wIn wOut C) :=
  let hS := maliciousGMW2CircuitFamilyDummySim_isPPT C hwIn hC
  ⟨⟨hS, trivial⟩,
    fun Cset _ hZ => ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost 2 C
      (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) hS Cset hZ.2⟩,
    fun Cset Z _ => .of_eval_eq (eval_exec_maliciousGMW2CircuitFamily_dummy_eq wIn wOut C Cset Z)⟩

/-- Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]; retains
`AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal `fHComMulWord`,
`AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`
environments): asymptotic `Computational.Witness` pairing any eligible `A` with
`compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A` into
`maliciousGMWCircuitFamilyExecCutTarget` across all four static corruption sets. -/
theorem maliciousGMW2CircuitFamily_execCut_witness_of_syncBarrier
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2CircuitFamilyExecCutSource control).Eligible control A) :
    Computational.Witness (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyExecCutSource control)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A) :=
  (maliciousGMW2CircuitFamily_execCut_concreteWitness_of_syncBarrier C hwIn hC control
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]; retains
`AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal `fHComMulWord`,
`AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`
environments): asymptotic `Computational.EmulatesOn` of `fsfeCircuitFamily 2 wIn wOut C` by
`maliciousGMW2CircuitFamilyProtocol wIn wOut C` into `maliciousGMWCircuitFamilyExecCutTarget`
across all four static corruption sets. -/
theorem maliciousGMW2CircuitFamily_emulatesOn_execCut_of_syncBarrier
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyExecCutSource control)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocol wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol :=
  (maliciousGMW2CircuitFamily_execCut_concreteEmulates_of_syncBarrier C hwIn hC
    control).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (pull-based
word-port model, not ITM UC [Canetti2020]; `AdversaryRequestCostBounded` without
`SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost` `#10521`): one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the untruncated ideal-world output law of
`fsfeCircuitFamily 2 wIn wOut C` with
`compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A`. -/
theorem isPPT_ideal_exec_maliciousGMW2CircuitFamily_of_cost {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyRealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) control)
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySim wIn wOut C) A) Cset Z κ z) :=
  (maliciousGMW2CircuitFamily_execCut_witness_of_syncBarrier C hwIn hC control
    ⟨hA, hAcost⟩).isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex sfeFamilyInputPort)
      (fsfeCircuitFamily_isPPT 2 C (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
      ⟨hZ, hcost⟩

/-- Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (retains
`AGMWNetQ.finalizeWire` and `AGMWNetQ.abort` over local ideal `fHComMulWord`; pull-based word-port
model, not ITM UC [Canetti2020]; `AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible`
`#5293`, `HasPolyRequestCost` `#10521`): one uniform closed strict-PPT machine in `(1^κ, z)`
realizes the untruncated real-world output law of `maliciousGMW2CircuitFamilyProtocol wIn wOut C`
with `A`. -/
theorem isPPT_real_exec_maliciousGMW2CircuitFamily_of_cost {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyRealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) control)
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMW2CircuitFamilyProtocol wIn wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMW2CircuitFamilyProtocol_isPPT C hwIn hC) hA hAcost Cset hZ hcost

end Uniform

end Cslib.Crypto.Protocols.UC

end
