/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Generic Composition Builders for Uniform Circuit-Family Malicious GMW

Original library infrastructure (no cited external theorem; `#1212`, `#5285`, `#5293`, `#10521`)
factoring the shared wiring that composes `maliciousGMWCircuitFamilyHybrid` with a capacity-indexed
`fAuthGMWWord` subroutine at `gmwCircuitFamilyCap` to emulate `fsfeCircuitFamily`. Because the outer
hybrid step is exact (`eval_exec_maliciousGMWCircuitFamily_compSim_eq`), the composed advantage
equals that of the subroutine with the outer hybrid absorbed into the environment. Ideal targets
(`maliciousGMWCircuitFamilyTarget`, `maliciousGMWCircuitFamilyRuntimeTarget`,
`maliciousGMWCircuitFamilyCallTarget`, `maliciousGMWCircuitFamilyExecCutTarget`) are reused from
`MaliciousGMW.CircuitFamily.Realize`.

## Model boundary

Constant-party, single-session, static-corruption, pull-based, uniform strict-PPT word-port UC
model, with no computational hardness assumption and no claimed equivalence with interactive Turing
machine UC [Canetti2020]. Nothing here yields unrestricted `Computational.Realizes` or
`Computational.BoundedEmulation`; instantiations inherit all stand-ins (e.g. synchronous barriers or
local ideal hybrids) of the supplied subroutine. Advantage reduction and call-bound lemmas hold for
all `n : ℕ` (including `n = 0`) and arbitrary circuit families; ports, profiles, strict-PPT
certificates, caps, and emulation builders fix `n ≥ 1` (`[NeZero n]`, `#5285`). Source profiles
restrict general adversaries to `SteadyAdversaryAdmissible` (`#5293`; `dummyAdversary` is eligible),
while `execCap_sfeFamily_of_cost` and both closed output laws require only `Adversary.IsPPT` and
`AdversaryRequestCostBounded` (absorbing `A` via `exec_compSim` on the ideal side). Uncapped targets
carry no `Computational.ExecCap`, `Computational.RuntimeBudget` bounds only `(Z, draw)` with
reply-cap floor `0` (`#10521`, `#11047`), `HasPolyRequestCost` bounds total request cost over all
reply sequences, and `Computational.Close` quantifies over uniform strict-PPT samplers. Every
definition is computable when its inputs are; this module does not import
`MaliciousGMW.Certificates`, `MaliciousGMW.SimStep`, or `MaliciousGMW.Realize`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:
* `maliciousGMWCircuitFamilyComposeRealNetPort`, `maliciousGMWCircuitFamilyComposeProtocol`,
  `maliciousGMWCircuitFamilyComposeSim`, `maliciousGMWCircuitFamilyComposeCalls`: routed port,
  composed protocol, straight-line simulator, and absorbed outer-hybrid call bound.
* `maliciousGMWCircuitFamilySteadySource`, `maliciousGMWCircuitFamilySteadyRuntimeSource`,
  `maliciousGMWCircuitFamilySteadyExecCutSource`, `maliciousGMWCircuitFamilyDownClosedSource`,
  `maliciousGMWCircuitFamilyDownClosedCallSource`: `SteadyAdversaryAdmissible` source profiles.
* `MaliciousGMWCircuitFamilySteadySpec`: bundled simulator strict-PPT and call-independent
  pointwise advantage specification for an `fAuthGMWWord` subroutine.

## Main results

In `Cslib.Crypto.Protocols.UC`:
* `maliciousGMWCircuitFamilySteadySource_eligible_dummy`,
  `maliciousGMWCircuitFamilyComposeProtocol_isPPT`, `maliciousGMWCircuitFamilyComposeSim_isPPT`,
  `advantage_maliciousGMWCircuitFamilyCompose_dummy_eq`,
  `isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid`,
  `polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls`: dummy eligibility, strict-PPT
  closure, exact advantage reduction, and absorbed call bounds.
* `execCap_sfeFamily_of_cost`, `isPPT_real_exec_sfeFamily_of_cost`,
  `isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost`,
  `maliciousGMWCircuitFamily_execCut_of_witness`: steadiness-free execution cap and closed output
  laws, plus witness lifting into `maliciousGMWCircuitFamilyExecCutTarget`.
* `MaliciousGMWCircuitFamilySteadySpec.dummy_concreteWitness`, `concreteWitness`,
  `concreteEmulates`, `dummy_witness`, `witness`, `emulatesOn`, `execCut_dummy_witness`,
  `execCut_witness`, `emulatesOn_execCut`: call-independent witness and emulation builders.
* `maliciousGMWCircuitFamily_downClosed_concreteWitness`,
  `maliciousGMWCircuitFamily_downClosed_witness_of_concreteWitness`: call-indexed builders for
  downward-closed-exact realizations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1: UC emulation and
  hybrid composition framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Sections 7.5.2.3–7.5.4: multi-party Boolean-circuit evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Parameterized port, composition, advantage reduction, and source profiles -/

/-- Routed real-world network word port pairing `sfeFamilyPartyPort n`, outer `Unit`, and
`subReal`. -/
abbrev maliciousGMWCircuitFamilyComposeRealNetPort (n : ℕ) [NeZero n] {RQ RR : Type}
    (subReal : WordPort RQ RR) :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RR)) :=
  WordPort.sum (sfeFamilyPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) subReal)

section ComposeDefs

variable (n : ℕ) (wIn wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) {NQ NR : Type}
  (π : (ℕ → ℕ) → Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR)
  (S : (ℕ → ℕ) → ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
    (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR))

/-- Library construction (`#1212`): composes `maliciousGMWCircuitFamilyHybrid` with a
capacity-indexed `fAuthGMWWord` subroutine `π` at `gmwCircuitFamilyCap n wIn wOut C`. -/
@[expose] def maliciousGMWCircuitFamilyComposeProtocol :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ) (Unit ⊕ RoutedNetR AuthGMWOutput NR) :=
  compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C) (π (gmwCircuitFamilyCap n wIn wOut C))

/-- Library construction (`#1212`): straight-line simulator layering
`maliciousGMWCircuitFamilySim` over `hybridSim` of `S` at `gmwCircuitFamilyCap n wIn wOut C`. -/
@[expose] def maliciousGMWCircuitFamilyComposeSim :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput NR))
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) :=
  compSim (maliciousGMWCircuitFamilySim n wIn wOut C)
    (hybridSim (S (gmwCircuitFamilyCap n wIn wOut C)))

/-- Upper bound on calls reaching the `fAuthGMWWord` subroutine when `q` calls enter
`maliciousGMWCircuitFamilyHybrid n wIn wOut C`. -/
@[expose] def maliciousGMWCircuitFamilyComposeCalls (κ q : ℕ) : ℕ :=
  ucAbsorbBound q (gmwCircuitFamilyCap n wIn wOut C κ + n * (wOut κ + 1))

/-- Exact advantage reduction (all `n : ℕ`, including `n = 0`, arbitrary circuit family and `Z`):
the composed dummy-adversary advantage against `fsfeCircuitFamily` equals that of `π` against
`fAuthGMWWord` at `gmwCircuitFamilyCap` with `maliciousGMWCircuitFamilyHybrid` absorbed. -/
theorem advantage_maliciousGMWCircuitFamilyCompose_dummy_eq (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput NR)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
        (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
        (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) Cset Z κ z =
      advantage (π (gmwCircuitFamilyCap n wIn wOut C))
        (fAuthGMWWord n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol (dummyAdversary n _ _)
        (compSim (S (gmwCircuitFamilyCap n wIn wOut C)) (dummyAdversary n _ _))
        Cset (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z) κ z := by
  rw [advantage_compSim_dummy, ← advantage_compose, advantage, advantage,
    maliciousGMWCircuitFamilyComposeSim, ← eval_exec_maliciousGMWCircuitFamily_compSim_eq]
  rfl

/-- Absorbing `maliciousGMWCircuitFamilyHybrid` into a `q`-call environment yields at most
`maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q` calls (all `n : ℕ`, including `n = 0`). -/
theorem isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput NR))}
    {κ q : ℕ} {z : List Bool} (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    OracleComp.IsQueryBounded
      (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z κ z)
      (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q) :=
  Machine.isQueryBounded_link (isBounded_routeCorrupt Cset (isBounded_hybridWrap
    ⟨.pure _ _, isQueryBounded_maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ⟩)) hq

end ComposeDefs

section Profiles

variable (n : ℕ) [NeZero n] {RQ RR AdvQ AdvR : Type} (subReal : WordPort RQ RR)
  (ctl : WordPort AdvQ AdvR)

/-- Library definition (`#1212`, `#5293`): `SteadyAdversaryAdmissible` source profile over
`maliciousGMWCircuitFamilyComposeRealNetPort n subReal` with unrestricted strict-PPT testers. -/
@[expose] def maliciousGMWCircuitFamilySteadySource :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RQ) (Unit ⊕ RR) AdvQ AdvR where
  network := maliciousGMWCircuitFamilyComposeRealNetPort n subReal
  adversary := SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyComposeRealNetPort n subReal) ctl
  tester _ _ _ := True

/-- Library definition (`#1212`, `#5293`, `#10521`, `#11047`): `Computational.RuntimeBudget`-indexed
`maliciousGMWCircuitFamilySteadySource` with reply-cap floor `0`. -/
@[expose] def maliciousGMWCircuitFamilySteadyRuntimeSource :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RQ) (Unit ⊕ RR) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
    (maliciousGMWCircuitFamilySteadySource n subReal ctl) (fun _ => 0)

/-- Library definition (`#1212`, `#5293`, `#10521`): `maliciousGMWCircuitFamilySteadySource`
restricting environments to `HasPolyRequestCost`. -/
@[expose] def maliciousGMWCircuitFamilySteadyExecCutSource :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RQ) (Unit ⊕ RR) AdvQ AdvR :=
  { maliciousGMWCircuitFamilySteadySource n subReal ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- Library definition (`#1212`, `#5293`, `#10521`): `maliciousGMWCircuitFamilySteadySource` with a
polynomial call bound on `absorbAdversary Cset A Z` whenever `Cset` is not downward closed. -/
@[expose] def maliciousGMWCircuitFamilyDownClosedSource :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RQ) (Unit ⊕ RR) AdvQ AdvR :=
  { maliciousGMWCircuitFamilySteadySource n subReal ctl with
    tester := fun A Cset Z => (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ }

/-- Library definition (`#1212`, `#5293`, `#10521`): `maliciousGMWCircuitFamilyDownClosedSource`
indexed by the call count `q : ℕ` when `Cset` is not downward closed. -/
@[expose] def maliciousGMWCircuitFamilyDownClosedCallSource :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RQ) (Unit ⊕ RR) AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyDownClosedSource n subReal ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

end Profiles

/-- `dummyAdversary` is eligible in `maliciousGMWCircuitFamilySteadySource` (and definitionally in
its `ExecCut` and `DownClosed` variants). -/
theorem maliciousGMWCircuitFamilySteadySource_eligible_dummy (n : ℕ) [NeZero n] {RQ RR : Type}
    (subReal : WordPort RQ RR) :
    (maliciousGMWCircuitFamilySteadySource n subReal
      (maliciousGMWCircuitFamilyComposeRealNetPort n subReal)).Eligible
      (maliciousGMWCircuitFamilyComposeRealNetPort n subReal) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Uniform strict-PPT closure and call-bound polynomiality -/

section ComposePPT

variable (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {NQ NR : Type} {subNet : WordPort NQ NR}
include hwIn hC

/-- `maliciousGMWCircuitFamilyComposeProtocol` is uniform strict PPT whenever `wIn` and `C` are
uniform polynomial time and `π` is uniform strict PPT at `gmwCircuitFamilyCap n wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyComposeProtocol_isPPT
    {π : (ℕ → ℕ) → Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR}
    (hπ : (π (gmwCircuitFamilyCap n wIn wOut C)).IsPPT (authGMWPartyPort n) subNet) :
    (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (WordPort.sum (authGMWPartyPort n) subNet)) :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose n C hwIn hC hπ

/-- `maliciousGMWCircuitFamilyComposeSim` is uniform strict PPT whenever `wIn` and `C` are uniform
polynomial time and `S` is uniform strict PPT at `gmwCircuitFamilyCap n wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyComposeSim_isPPT
    {S : (ℕ → ℕ) → ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)}
    (hS : (S (gmwCircuitFamilyCap n wIn wOut C)).IsPPT (authGMWIdealNetPort n)
      (WordPort.sum (authGMWPartyPort n) subNet)) :
    (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S).IsPPT (sfeFamilyIdealNetPort n)
      (maliciousGMWCircuitFamilyComposeRealNetPort n (WordPort.sum (authGMWPartyPort n) subNet)) :=
  isPPT_compSim_maliciousGMWCircuitFamilySim n C hwIn hC _
    (hS.hybridSim (sfeFamilyPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

end ComposePPT

/-- `maliciousGMWCircuitFamilyComposeCalls` preserves polynomial boundedness (all `n : ℕ`, including
`n = 0`), since `n * wOut κ ≤ gmwCircuitFamilyCap n wIn wOut C κ`. -/
theorem polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls (n : ℕ) {wIn wOut q : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C))
    (hq : PolynomiallyBounded q) :
    PolynomiallyBounded (fun κ => maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ (q κ)) := by
  have hwOut : PolynomiallyBounded (fun κ => n * (wOut κ + 1)) :=
    (hcap.add (.const n)).mono_of_le fun κ => by
      dsimp only [gmwCircuitFamilyCap]
      rw [gmwCapVal_eq, Nat.mul_add, Nat.mul_one]
      omega
  unfold maliciousGMWCircuitFamilyComposeCalls ucAbsorbBound
  fun_prop

/-! ### Execution caps, `Profile.execCut` lifting, and closed execution PPT -/

section ExecCaps

variable (n : ℕ) [NeZero n] {NetQ NetR AdvQ AdvR : Type} {net : WordPort NetQ NetR}
  {ctl : WordPort AdvQ AdvR}
  {P : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR AdvQ AdvR}

/-- Steadiness-free strict-PPT output law of the untruncated ideal execution of `fsfeCircuitFamily`
with `compSim S A`, absorbing `A` into `Z` via `exec_compSim` (`#1212`, `#10521`). -/
theorem isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {realNet : WordPort (RoutedNetQ n (SFEInput (List Bool)) NetQ)
      (RoutedNetR (SFEOutput (List Bool)) NetR)}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (List Bool)) NetQ) (RoutedNetR (SFEOutput (List Bool)) NetR)}
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) realNet)
    (hA : A.IsPPT realNet ctl) (hcostA : AdversaryRequestCostBounded realNet ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (fsfeCircuitFamily n wIn wOut C).toProtocol (compSim S A) Cset Z κ z) :=
  have hcaps := execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC) hS Cset
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) realNet ctl hcostA Cset Z hcostZ)
  (isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeCircuitFamily_isPPT n C hwIn hC).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2).congr fun _ _ => congrArg ProbComp.eval (exec_compSim ..).symm

/-- Lift a `Computational.Witness` into `maliciousGMWCircuitFamilyExecCutTarget` under
`PolynomiallyBounded wOut` when `src'.tester` implies `src.tester` and `HasPolyRequestCost`. -/
theorem maliciousGMWCircuitFamily_execCut_of_witness {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwOut : PolynomiallyBounded wOut)
    {src src' : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NetQ NetR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (w : Computational.Witness (sfeFamilyPartyPort n) ctl src
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) P
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S)
    (htest : ∀ Cset Z, src'.tester A Cset Z →
      src.tester A Cset Z ∧ HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.Witness (sfeFamilyPartyPort n) ctl src'
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) P
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S where
  eligible := w.eligible
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost n C hwOut w.eligible.1 Cset
    (htest Cset Z hZ.2).2⟩
  close Cset Z hZ := w.close Cset Z ⟨hZ.1, (htest Cset Z hZ.2).1⟩

variable (hP : P.IsPPT (sfeFamilyPartyPort n) net)
  (hA : A.IsPPT (WordPort.sum (sfeFamilyPartyPort n) net) ctl)
  (hcostA : AdversaryRequestCostBounded (WordPort.sum (sfeFamilyPartyPort n) net) ctl A)
  (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
include hP hA hcostA

/-- Real-side `Computational.ExecCap` over `sfeFamilyPartyPort n` for strict-PPT `P`, strict-PPT
`AdversaryRequestCostBounded` `A` (no steadiness), and `HasPolyRequestCost` `Z` (`#10521`). -/
theorem execCap_sfeFamily_of_cost (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) net ctl P A Cset Z :=
  ⟨hA.liftAdversary.replyCapOn_of_cost Cset Z hZ,
    (hP.corruptRouter (WordPort.computable_partyIndex sfeFamilyInputPort)).replyCapOn_of_cost
      Cset _ (hasPolyRequestCost_absorbAdversary _ _ _ hcostA Cset Z hZ)⟩

/-- Steadiness-free strict-PPT output law of the untruncated real execution over
`sfeFamilyPartyPort n` under `AdversaryRequestCostBounded` and `HasPolyRequestCost` (`#10521`). -/
theorem isPPT_real_exec_sfeFamily_of_cost (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec P A Cset Z κ z) :=
  have hcaps := execCap_sfeFamily_of_cost n hP hA hcostA Cset hcostZ
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    hP hA hZ Cset hcaps.1 hcaps.2

end ExecCaps

/-! ### Call-independent witness and emulation builders -/

/-- Library specification (`#1212`): strict-PPT simulator and call-independent pointwise advantage
bound for a capacity-indexed `fAuthGMWWord` subroutine `(π, S)` with error `err`. Kept in `Type`
as a typed composition interface rather than a propositional security assumption. -/
@[nolint structureInType]
structure MaliciousGMWCircuitFamilySteadySpec (n : ℕ) [NeZero n] {NQ NR : Type}
    (subNet : WordPort NQ NR)
    (π : (ℕ → ℕ) → Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR)
    (S : (ℕ → ℕ) → ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR))
    (err : (ℕ → ℕ) → ℕ → ℝ≥0) : Type where
  /-- `S cap` is uniform strict PPT for every unary-to-unary polynomial-time capacity schedule. -/
  sim_isPPT : ∀ {cap : ℕ → ℕ}, ComputableInPolyTime cap encUnary encUnary →
    (S cap).IsPPT (authGMWIdealNetPort n) (WordPort.sum (authGMWPartyPort n) subNet)
  /-- Call-independent pointwise distinguishing bound of `π cap` against `fAuthGMWWord n cap`. -/
  advantage_le : ∀ (cap : ℕ → ℕ) (Cset : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR))
    (κ : ℕ) (z : List Bool),
    advantage (π cap) (fAuthGMWWord n cap).toProtocol (dummyAdversary n _ _)
      (compSim (S cap) (dummyAdversary n _ _)) Cset Z κ z ≤ err cap κ

namespace MaliciousGMWCircuitFamilySteadySpec

variable {n : ℕ} [NeZero n] {NQ NR : Type} {subNet : WordPort NQ NR}
  {π : (ℕ → ℕ) → Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR}
  {S : (ℕ → ℕ) → ExecAdversary n (AuthGMWInput n) AuthGMWOutput
    (AuthGMWBackQ n) (AuthGMWBackR n)
    (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)}
  {err : (ℕ → ℕ) → ℕ → ℝ≥0}
  (h : MaliciousGMWCircuitFamilySteadySpec n subNet π S err)
  {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ) (Unit ⊕ RoutedNetR AuthGMWOutput NR) AdvQ AdvR}
include h hwIn hC

/-- `Computational.RuntimeBudget`-indexed `dummyAdversary` witness (uncapped `#10521`, `#11047`;
inherits stand-ins of `π`; not ITM UC [Canetti2020]). -/
theorem dummy_concreteWitness :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilySteadyRuntimeSource n (WordPort.sum (authGMWPartyPort n) subNet)
        (maliciousGMWCircuitFamilyComposeRealNetPort n (WordPort.sum (authGMWPartyPort n) subNet)))
      (maliciousGMWCircuitFamilyRuntimeTarget n
        (maliciousGMWCircuitFamilyComposeRealNetPort n (WordPort.sum (authGMWPartyPort n) subNet)))
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
      (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S)
      (fun _ b => b) (fun κ _ => err (gmwCircuitFamilyCap n wIn wOut C) κ) where
  eligible := ⟨maliciousGMWCircuitFamilyComposeSim_isPPT n C hwIn hC
    (h.sim_isPPT (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC)), trivial⟩
  carry _ _ _ _ _ ht := ht
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C π S Cset Z κ z).trans_le
      (h.advantage_le _ Cset _ κ z)

/-- `Computational.RuntimeBudget`-indexed witness for eligible `A` (`#5293`, uncapped `#10521`,
`#11047`; inherits stand-ins of `π`; not ITM UC [Canetti2020]). -/
theorem concreteWitness
    (hA : (maliciousGMWCircuitFamilySteadySource n
      (WordPort.sum (authGMWPartyPort n) subNet) ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilySteadyRuntimeSource n
        (WordPort.sum (authGMWPartyPort n) subNet) ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) A)
      (fun _ b => b) (fun κ _ => err (gmwCircuitFamilyCap n wIn wOut C) κ) where
  eligible := ⟨hA.2.isPPT_compSim (h.dummy_concreteWitness C hwIn hC).eligible.1, trivial⟩
  carry _ _ _ _ _ ht := ht
  bound κ _ Cset _ draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_compSim ..).trans_le
      ((advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C π S Cset _ κ z).trans_le
        (h.advantage_le _ Cset _ κ z))

/-- `Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates` (`#5293`, uncapped
`#10521`, `#11047`; inherits stand-ins of `π`; not ITM UC [Canetti2020]). -/
theorem concreteEmulates :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilySteadyRuntimeSource n
        (WordPort.sum (authGMWPartyPort n) subNet) ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ b => b) (fun κ _ => err (gmwCircuitFamilyCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_, h.concreteWitness C hwIn hC ctl hA⟩

section Asymptotic

variable (hneg : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C) →
  Negligible (err (gmwCircuitFamilyCap n wIn wOut C)))
include hneg

/-- Asymptotic `Computational.Witness` for `dummyAdversary` into the uncapped target (`#10521`;
inherits any stand-ins of `π`; not ITM UC [Canetti2020]). -/
theorem dummy_witness :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyComposeRealNetPort n (WordPort.sum (authGMWPartyPort n) subNet))
      (maliciousGMWCircuitFamilySteadySource n (WordPort.sum (authGMWPartyPort n) subNet)
        (maliciousGMWCircuitFamilyComposeRealNetPort n (WordPort.sum (authGMWPartyPort n) subNet)))
      (maliciousGMWCircuitFamilyTarget n _ _)
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
      (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) :=
  (h.dummy_concreteWitness C hwIn hC).toWitness_runtime (.const 0) fun _ _ =>
    hneg (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-- Asymptotic witness for eligible `A` into the uncapped target (`#5293`, `#10521`; inherits
stand-ins of `π`; not ITM UC [Canetti2020]). -/
theorem witness
    (hA : (maliciousGMWCircuitFamilySteadySource n
      (WordPort.sum (authGMWPartyPort n) subNet) ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilySteadySource n (WordPort.sum (authGMWPartyPort n) subNet) ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) A) :=
  (h.concreteWitness C hwIn hC ctl hA).toWitness_runtime (.const 0) fun _ _ =>
    hneg (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-- Asymptotic `Computational.EmulatesOn` into the uncapped target over any control port `ctl`
(`#5293`, `#10521`; neither `Computational.Realizes` nor ITM UC [Canetti2020]). -/
theorem emulatesOn :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilySteadySource n (WordPort.sum (authGMWPartyPort n) subNet) ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, h.witness C hwIn hC ctl hneg hA⟩

/-- Asymptotic `dummyAdversary` witness into `maliciousGMWCircuitFamilyExecCutTarget`
(`HasPolyRequestCost` `#10521`; inherits stand-ins of `π`; not ITM UC [Canetti2020]). -/
theorem execCut_dummy_witness :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyComposeRealNetPort n (WordPort.sum (authGMWPartyPort n) subNet))
      (maliciousGMWCircuitFamilySteadyExecCutSource n (WordPort.sum (authGMWPartyPort n) subNet)
        (maliciousGMWCircuitFamilyComposeRealNetPort n (WordPort.sum (authGMWPartyPort n) subNet)))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyComposeRealNetPort n (WordPort.sum (authGMWPartyPort n) subNet)))
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
      (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) :=
  maliciousGMWCircuitFamily_execCut_of_witness n (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (h.dummy_witness C hwIn hC hneg) fun _ _ ht => ⟨trivial, ht⟩

/-- Asymptotic witness for eligible `A` into `maliciousGMWCircuitFamilyExecCutTarget` (`#5293`,
`HasPolyRequestCost` `#10521`; inherits stand-ins of `π`; not ITM UC [Canetti2020]). -/
theorem execCut_witness
    (hA : (maliciousGMWCircuitFamilySteadyExecCutSource n
      (WordPort.sum (authGMWPartyPort n) subNet) ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilySteadyExecCutSource n
        (WordPort.sum (authGMWPartyPort n) subNet) ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) A) :=
  maliciousGMWCircuitFamily_execCut_of_witness n (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (h.witness C hwIn hC ctl hneg hA) fun _ _ ht => ⟨trivial, ht⟩

/-- Asymptotic `Computational.EmulatesOn` into `maliciousGMWCircuitFamilyExecCutTarget` (`#5293`,
`#10521`; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]). -/
theorem emulatesOn_execCut :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilySteadyExecCutSource n
        (WordPort.sum (authGMWPartyPort n) subNet) ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, h.execCut_witness C hwIn hC ctl hneg hA⟩

end Asymptotic

end MaliciousGMWCircuitFamilySteadySpec

/-! ### Call-indexed witness builders for downward-closed-exact realizations -/

section DownClosed

variable (n : ℕ) [NeZero n] {RQ RR AdvQ AdvR : Type} {subReal : WordPort RQ RR}
  {ctl : WordPort AdvQ AdvR} {wIn wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
  {P : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) (Unit ⊕ RQ) (Unit ⊕ RR)}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RQ) (Unit ⊕ RR) AdvQ AdvR}
  {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
  {err : ℕ → ℕ → ℝ≥0}

/-- Call-indexed `Computational.ConcreteWitness` on `maliciousGMWCircuitFamilyDownClosedCallSource`
from a strict-PPT simulator and downward-closed / call-bounded bounds (`#10521`). -/
theorem maliciousGMWCircuitFamily_downClosed_concreteWitness
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) ctl)
    (hexact : ∀ {Cset : Finset (Fin n)}, (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
      ∀ Z κ q z, advantage P (fsfeCircuitFamily n wIn wOut C).toProtocol A S Cset Z κ z ≤ err κ q)
    (hcalls : ∀ Cset Z κ q z, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
      advantage P (fsfeCircuitFamily n wIn wOut C).toProtocol A S Cset Z κ z ≤ err κ q) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyDownClosedCallSource n subReal ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      P (fsfeCircuitFamily n wIn wOut C).toProtocol A S (fun _ q => q) err where
  eligible := ⟨hS, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim (fun hCset => hexact hCset Z κ q z) fun hq => hcalls Cset Z κ q z (hq z hz)

/-- Lift a call-indexed `Computational.ConcreteWitness` over
`maliciousGMWCircuitFamilyDownClosedCallSource` to `Computational.Witness` (`#10521`). -/
theorem maliciousGMWCircuitFamily_downClosed_witness_of_concreteWitness
    (hneg : ∀ {q : ℕ → ℕ}, PolynomiallyBounded q → Negligible (fun κ => err κ (q κ)))
    (w : Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyDownClosedCallSource n subReal ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      P (fsfeCircuitFamily n wIn wOut C).toProtocol A S (fun _ q => q) err) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyDownClosedSource n subReal ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      P (fsfeCircuitFamily n wIn wOut C).toProtocol A S := by
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hCset | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (hneg (.const 0)) fun κ => w.bound κ 0 Cset Z draw (.inl hCset)
  · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

end DownClosed

end Cslib.Crypto.Protocols.UC

end
