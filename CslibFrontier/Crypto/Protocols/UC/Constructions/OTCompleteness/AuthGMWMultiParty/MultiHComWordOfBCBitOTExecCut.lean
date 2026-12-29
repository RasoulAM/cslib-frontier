/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Execution-Capped UC Emulation for `fMultiHComWord` over Broadcast and Bit OT

`MultiHComWordOfBCBitOT` emulates `fMultiHComWord n cap` by `multiHComWordProtocolOfBCBitOT n cap`,
whose only ideal subroutines are `fMultiBCWord` and `fot Bool`. Its target `multiHComTarget` imposes
no `Computational.ExecCap` on the untruncated ideal execution (#10521). This module restates the
emulation into the `Computational.Profile.execCut` target `multiHComExecCutTarget` and shows that
both untruncated executions have uniform strict-PPT output laws (#1212). Protocol, simulator, and
error are unchanged: only the environments accepted by the source and the obligations on the ideal
side differ.

## Where the caps come from

* **Environment.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment that feeds replies back as requests can double their length in
  each round. The source profile therefore asks for `HasPolyRequestCost`, a condition on the
  environment alone.
* **Ideal `ExecCap`.** `execCap_fMultiHComWord_of_cost` needs a strict-PPT simulator that is
  `AdversaryRequestCostBounded`. Both follow from
  `steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT` and, for a general adversary, from
  `SteadyAdversaryAdmissible.compSim`.
* **Real `ExecCap`.** `hasPolyRequestCost_absorbAdversary` transports the request-cost bound of the
  environment through any strict-PPT `AdversaryRequestCostBounded` adversary, and
  `Machine.IsPPTFamily.replyCapOn_of_cost` applies to the strict-PPT certificate of the protocol.
  `SteadyAdversaryAdmissible` is not needed.

## Model boundary

The restrictions of `MultiHComWordOfBCBitOT` carry over, except for the uncapped target: the
retained synchronous abort `MultiHComHybridWordState.setAbortAll` (suffix `_of_syncAbort`), the
local ideal `fMultiBCWord` and `fot Bool` hybrids, constant `n ≥ 1`, `SteadyAdversaryAdmissible`
adversaries in the emulation theorems (#5293), and uniform strict-PPT auxiliary-input samplers.
Every theorem about `multiHComWordProtocolOfBCBitOT` assumes
`ComputableInPolyTime cap encUnary encUnary`, and none restricts the static corruption set `C`.

One restriction is new: `HasPolyRequestCost` holds on every sequence of replies and not only on
reachable ones, so it excludes some strict-PPT environments (#10521).

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, with no computational hardness assumption and no claimed
equivalence with interactive Turing machine UC [Canetti2020].

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `multiHComOfBCBitOTExecCutSource`: `multiHComOfBCBitOTSource` with a polynomial-time bound on the
  request cost of the environment.
* `multiHComOfBCBitOTExecCutRuntimeSource`: its `Computational.RuntimeBudget`-indexed form.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `execCap_multiHComWordProtocolOfBCBitOT_of_cost`: real-side execution cap.
* `multiHComWordOfBCBitOT_execCut_concreteWitness_of_syncAbort`,
  `multiHComWordOfBCBitOT_execCut_concreteEmulates_of_syncAbort`: concrete emulation into the
  execution-capped target, with error `multiHComWordOfBitOTErr n cap κ`.
* `multiHComWordOfBCBitOT_execCut_dummy_witness_of_syncAbort`,
  `multiHComWordOfBCBitOT_execCut_admissible_witness_of_syncAbort`,
  `multiHComWordOfBCBitOT_emulatesOn_execCut_admissible_of_syncAbort`: asymptotic witnesses and
  emulation into the execution-capped target.
* `isPPT_ideal_exec_multiHComWordOfBCBitOT_of_cost`,
  `isPPT_real_exec_multiHComWordOfBCBitOT_of_cost`: strict-PPT output laws of the untruncated ideal
  and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped profiles -/

/-- Library definition (no cited definition): `multiHComOfBCBitOTSource n control` restricted to
environments with `HasPolyRequestCost`, that is, whose total `WordInterface.requestCost` is at most
a polynomial-time computable function of `(1^κ, z)`, whatever replies they receive (#10521). The
added condition mentions neither the adversary, the simulator, the protocol, nor the corruption set.
-/
@[expose] noncomputable def multiHComOfBCBitOTExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R :=
  (multiHComOfBCBitOTSource n control).andTester fun _ _ Z =>
    HasPolyRequestCost (multiHComPartyPort n) control Z

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed form of
`multiHComOfBCBitOTExecCutSource` with reply-cap floor `0`. -/
@[expose] noncomputable def multiHComOfBCBitOTExecCutRuntimeSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComOfBCBitOTExecCutSource n control) (fun _ => 0)

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of `multiHComWordProtocolOfBCBitOT n cap`
carries the full `Computational.ExecCap` (#10521), for every corruption set.
`SteadyAdversaryAdmissible` is not required. -/
theorem execCap_multiHComWordProtocolOfBCBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfBCBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfBCBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComOfBCBitOTCompNetPort n) control
      (multiHComWordProtocolOfBCBitOT n cap) A C Z :=
  Computational.execCap_of_cost (multiHComPartyPort n) (multiHComOfBCBitOTCompNetPort n) control
    (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocolOfBCBitOT_isPPT n hcap) hA hcostA C Z hcost

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
the module docstring, including `SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]):
concrete witness that `compSim (multiHComWordSimOfBCBitOT n cap) A` simulates every eligible `A`
with the full `Computational.ExecCap` against `fMultiHComWord n cap` (#10521), the same runtime
budget, and error `multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfBCBitOT_execCut_concreteWitness_of_syncAbort (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R}
    (hA : (multiHComOfBCBitOTExecCutSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComOfBCBitOTExecCutRuntimeSource n control)
      (multiHComExecCutRuntimeTarget n cap control)
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComWordSimOfBCBitOT n cap) A) (fun _ b => b)
      (fun κ _ => multiHComWordOfBitOTErr n cap κ) where
  eligible := ⟨isPPT_compSim_multiHComWordSimOfBCBitOT n hcap hA.2, trivial⟩
  carry _ _ C Z _ h := ⟨execCap_fMultiHComWord_of_cost n cap
    (isPPT_compSim_multiHComWordSimOfBCBitOT n hcap hA.2)
    (hA.2.compSim (steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT n hcap)).requestCostBounded
    C Z h.1.2, h.2⟩
  bound κ b C Z draw h :=
    (multiHComWordOfBCBitOT_concreteWitness_of_syncAbort n hcap control hA).bound κ b C Z draw
      ⟨h.1.1, h.2⟩

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
the module docstring; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): concrete
emulation of `fMultiHComWord n cap` by `multiHComWordProtocolOfBCBitOT n cap` into the
execution-capped target (#10521), with the same runtime budget and error
`multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfBCBitOT_execCut_concreteEmulates_of_syncAbort (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComOfBCBitOTExecCutRuntimeSource n control)
      (multiHComExecCutRuntimeTarget n cap control)
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol
      (fun _ b => b) (fun κ _ => multiHComWordOfBitOTErr n cap κ) :=
  fun _ hA => ⟨_, multiHComWordOfBCBitOT_execCut_concreteWitness_of_syncAbort n hcap control hA⟩

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
the module docstring; not ITM UC [Canetti2020]): `multiHComWordSimOfBCBitOT n cap` simulates
`dummyAdversary` for every static corruption set and carries the full `Computational.ExecCap`
against `fMultiHComWord n cap` (#10521). -/
theorem multiHComWordOfBCBitOT_execCut_dummy_witness_of_syncAbort (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfBCBitOTRealNetPort n)
      (multiHComOfBCBitOTExecCutSource n (multiHComOfBCBitOTRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComOfBCBitOTRealNetPort n))
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n))
      (multiHComWordSimOfBCBitOT n cap) where
  eligible := ⟨multiHComWordSimOfBCBitOT_isPPT n hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1,
    execCap_fMultiHComWord_of_cost n cap (multiHComWordSimOfBCBitOT_isPPT n hcap)
      (steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT n hcap).requestCostBounded C Z hZ.2.2⟩
  close C Z hZ :=
    (multiHComWordOfBCBitOT_dummyWitness_of_syncAbort n hcap).close C Z ⟨hZ.1, hZ.2.1⟩

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
the module docstring, including `SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]):
`compSim (multiHComWordSimOfBCBitOT n cap) A` simulates every eligible adversary `A` for every
static corruption set and carries the full `Computational.ExecCap` against `fMultiHComWord n cap`
(#10521). -/
theorem multiHComWordOfBCBitOT_execCut_admissible_witness_of_syncAbort (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R}
    (hA : (multiHComOfBCBitOTExecCutSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComOfBCBitOTExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComWordSimOfBCBitOT n cap) A) :=
  (multiHComWordOfBCBitOT_execCut_concreteWitness_of_syncAbort n hcap control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
the module docstring; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): uniform
strict-PPT emulation of `fMultiHComWord n cap` by `multiHComWordProtocolOfBCBitOT n cap` into the
execution-capped target, for every constant `n ≥ 1`, every static corruption set, and every `cap`
computable in polynomial time from unary `κ` to unary `cap κ`. In contrast to
`multiHComWordOfBCBitOT_emulatesOn_admissible_of_syncAbort`, the simulator must keep the untruncated
ideal execution within `Computational.ExecCap` (#10521). -/
theorem multiHComWordOfBCBitOT_emulatesOn_execCut_admissible_of_syncAbort (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComOfBCBitOTExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA => ⟨_, multiHComWordOfBCBitOT_execCut_admissible_witness_of_syncAbort n hcap control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fMultiHComWord n cap` with
`compSim (multiHComWordSimOfBCBitOT n cap) A` (#10521), for every corruption set.
`SteadyAdversaryAdmissible` is not required: the adversary is absorbed into the environment. -/
theorem isPPT_ideal_exec_multiHComWordOfBCBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfBCBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfBCBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fMultiHComWord n cap).toProtocol
      (compSim (multiHComWordSimOfBCBitOT n cap) A) C Z κ z) :=
  isPPT_ideal_exec_fMultiHComWord_compSim_of_cost n (ComputableInPolyTime.unary_to_binary.comp hcap)
    (multiHComWordSimOfBCBitOT_isPPT n hcap)
    (steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT n hcap).requestCostBounded
    hA hcostA C hZ hcost

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `multiHComWordProtocolOfBCBitOT n cap` with `A`
(#10521), for every corruption set. `SteadyAdversaryAdmissible` is not required. -/
theorem isPPT_real_exec_multiHComWordOfBCBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfBCBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfBCBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBCBitOT n cap) A C Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocolOfBCBitOT_isPPT n hcap) hA hcostA C hZ hcost

end Cslib.Crypto.Protocols.UC

end
