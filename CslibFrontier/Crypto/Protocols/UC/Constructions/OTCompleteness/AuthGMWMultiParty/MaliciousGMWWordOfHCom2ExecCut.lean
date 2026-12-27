/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordOfHCom2
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Execution-Capped Emulation for `n`-Party Malicious GMW over `(fHCom2Word, fHComMulWord)`

`AuthGMWMultiParty.MaliciousGMWWordOfHCom2` emulates `fsfe (MPC.circuitFunctionality n wIn wOut C)`
by `maliciousGMWWordProtocolOfHCom2 n wIn wOut C` into the uncapped target
`maliciousGMWAuthTarget`, which imposes no `Computational.ExecCap` on the untruncated ideal
execution (#10521). This module restates the emulation into the existing
`Computational.Profile.execCut` target `maliciousGMWAuthExecCutTarget` and shows that both
untruncated executions have uniform strict-PPT output laws (#1212).

## Where the caps come from

* **Ideal `ProtocolCap`.** At fixed `(n, wIn, wOut, C)` every reply of `fsfe` has bounded length
  (`fsfe_circuitFunctionality_isReplyBounded`), so this half of `Computational.ExecCap` holds for
  every simulator and every environment.
* **`AdversaryCap`.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment that feeds replies back as requests can double their length in
  each round. The source profile `maliciousGMWWordOfHCom2ExecCutSource` therefore asks for a
  polynomial-time bound on the total `WordInterface.requestCost` of the environment, a condition on
  the environment alone. Under it `execCap_fsfe_circuitFunctionality_of_cost` holds for every
  strict-PPT simulator.
* **Real `ProtocolCap`.** The hybrid subroutines `fHCom2Word` and `fHComMulWord` have replies that
  grow with their state, so `execCap_maliciousGMWWordProtocolOfHCom2_of_cost` transports the
  request-cost bound (via `hasPolyRequestCost_absorbAdversary`) through any
  `AdversaryRequestCostBounded` adversary (in particular, any `SteadyAdversaryAdmissible` one).

Where `maliciousGMWAuthExecCutSource` asks for a global bound on the replies of the adversary,
`maliciousGMWWordOfHCom2ExecCutSource` keeps `SteadyAdversaryAdmissible`, which `dummyAdversary`
satisfies, and bounds the environment. The simulators and the statistical error
`maliciousGMWWordOfHCom2Err n wIn wOut C` are those of
`AuthGMWMultiParty.MaliciousGMWWordOfHCom2`: only the admitted environments and the obligations on
the ideal side differ.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, fixed-circuit, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed. The remaining restrictions are:
* **Synchronous barriers and implicit broadcast (#1212):** the protocol is the one of the
  `_of_syncBarrier` theorems, with the monolithic `finalizeWire` and `abort` steps and the shared
  public transcript of `authGMWHybridWord`, and with the implicit authenticated broadcast and
  unconditional synchronous abort of `multiHComHybridWord`. The module docstring of
  `AuthGMWMultiParty.MaliciousGMWWordOfHCom2` lists these stand-ins.
* **Hybrid model (#1212):** the pairwise `fHCom2Word` and `fHComMulWord` sessions are ideal
  functionalities, not realizations of them.
* **Fixed instance (#5285):** `(n, wIn, wOut, C)` with `n ≥ 1` is constant, not a function of `κ`,
  so strict PPT is uniform in `κ` and not in the size of the circuit.
* **Adversaries (#5293):** `SteadyAdversaryAdmissible`, as in `maliciousGMWWordOfHCom2Source`.
* **Environments (#10521):** the request-cost bound above, on every sequence of replies and not only
  on reachable ones. It excludes some strict-PPT environments that `maliciousGMWWordOfHCom2Source`
  admits.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2ExecCutSource`: `maliciousGMWWordOfHCom2Source`
  with a polynomial-time bound on the request cost of the environment.

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWWordProtocolOfHCom2_of_cost`: real-side execution
  cap (reusing `Cslib.Crypto.Protocols.UC.execCap_fsfe_circuitFunctionality_of_cost` from
  `MaliciousGMW.Realize` on the ideal side).
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier`:
  witnesses and emulation into the execution-capped target.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWWordOfHCom2_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWWordOfHCom2_execCut`: strict-PPT output
  laws of the untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party GMW protocol context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): `maliciousGMWWordOfHCom2Source n wIn wOut control`
restricted to environments whose total `WordInterface.requestCost` is at most a polynomial-time
computable function of `(1^κ, z)`, whatever replies they receive (#10521). The condition mentions
neither the simulator nor the protocol. -/
@[expose] noncomputable def maliciousGMWWordOfHCom2ExecCutSource (n wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R :=
  { maliciousGMWWordOfHCom2Source n wIn wOut control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Execution caps -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of
`maliciousGMWWordProtocolOfHCom2 n wIn wOut C` at fixed `(n, wIn, wOut, C)` carries the full
`Computational.ExecCap` (#10521, #5285). -/
theorem execCap_maliciousGMWWordProtocolOfHCom2_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfHCom2RealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfHCom2RealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort n wIn wOut) (maliciousGMWWordOfHCom2NetPort n) control
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C) A Cset Z :=
  ⟨(hA.liftAdversary (party := sfePartyPort n wIn wOut)).replyCapOn_of_cost Cset Z hcost,
    ((maliciousGMWWordProtocolOfHCom2_isPPT_of_fixedFinite n wIn wOut C).corruptRouter
      (WordPort.computable_partyIndex (sfeInputPort wIn wOut))).replyCapOn_of_cost Cset _
      (hasPolyRequestCost_absorbAdversary (sfePartyPort n wIn wOut)
        (maliciousGMWWordOfHCom2RealNetPort n wIn wOut) control hcostA Cset Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module docstring: ideal
pairwise `fHCom2Word` and `fHComMulWord`, implicit broadcast, fixed `(n, wIn, wOut, C)` `#5285`; not
ITM UC [Canetti2020]): `maliciousGMWWordDummySimOfHCom2 n wIn wOut C` simulates `dummyAdversary` for
every static corruption set and carries the full `Computational.ExecCap` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)` (#10521). -/
theorem maliciousGMWWordOfHCom2_execCut_dummy_witness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfHCom2RealNetPort n wIn wOut)
      (maliciousGMWWordOfHCom2ExecCutSource n wIn wOut
        (maliciousGMWWordOfHCom2RealNetPort n wIn wOut))
      (maliciousGMWAuthExecCutTarget n wIn wOut C (maliciousGMWWordOfHCom2RealNetPort n wIn wOut))
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) where
  eligible := ⟨maliciousGMWWordDummySimOfHCom2_isPPT_of_fixedFinite n wIn wOut C, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
    (maliciousGMWWordDummySimOfHCom2_isPPT_of_fixedFinite n wIn wOut C) Cset Z hZ.2⟩
  close Cset Z hZ :=
    (maliciousGMWWordOfHCom2DummyWitness_of_syncBarrier n wIn wOut C).close Cset Z ⟨hZ.1, trivial⟩

/-- Synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module docstring: ideal
pairwise `fHCom2Word` and `fHComMulWord`, implicit broadcast, fixed `(n, wIn, wOut, C)` `#5285`,
`SteadyAdversaryAdmissible` `#5293`; not ITM UC [Canetti2020]):
`compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A` simulates every
`maliciousGMWWordOfHCom2ExecCutSource`-eligible adversary `A` for every static corruption set and
carries the full `Computational.ExecCap` against `fsfe (MPC.circuitFunctionality n wIn wOut C)`
(#10521). -/
theorem maliciousGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier (n wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R}
    (hA : (maliciousGMWWordOfHCom2ExecCutSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfHCom2ExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfHCom2_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
    (isPPT_compSim_maliciousGMWWordSimOfHCom2_of_fixedFinite n wIn wOut C hA.2) Cset Z hZ.2⟩
  close Cset Z hZ := (maliciousGMWWordOfHCom2Witness_of_syncBarrier n wIn wOut C control hA).close
    Cset Z ⟨hZ.1, trivial⟩

/-- Synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module docstring: ideal
pairwise `fHCom2Word` and `fHComMulWord`, implicit broadcast, `SteadyAdversaryAdmissible` `#5293`;
neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocolOfHCom2 n wIn wOut C`
into the execution-capped target, for every fixed `n ≥ 1`, `wIn`, `wOut`, and Boolean circuit `C`
(#5285) and every static corruption set. In contrast to
`maliciousGMWWordOfHCom2_emulatesOn_admissible_of_syncBarrier`, the simulator must keep the
untruncated ideal execution within `Computational.ExecCap` (#10521). -/
theorem maliciousGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier (n wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfHCom2ExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier n wIn wOut C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- Under `maliciousGMWWordOfHCom2ExecCutSource`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A`, at fixed `(n, wIn, wOut, C)`
(#10521, #5285, #5293). -/
theorem isPPT_ideal_exec_maliciousGMWWordOfHCom2_execCut (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R}
    (hA : (maliciousGMWWordOfHCom2ExecCutSource n wIn wOut control).Eligible control A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMWWordOfHCom2ExecCutSource n wIn wOut control).Tests
      (sfePartyPort n wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A) Cset Z κ z) :=
  (maliciousGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier n wIn wOut C control
    hA).isPPT_ideal_exec rfl (fun h => h.2)
    (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite n wIn wOut C).toProtocol hZ

/-- Under `maliciousGMWWordOfHCom2ExecCutSource`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMWWordProtocolOfHCom2 n wIn wOut C` with `A`, at fixed `(n, wIn, wOut, C)`
(#10521, #5285, #5293). -/
theorem isPPT_real_exec_maliciousGMWWordOfHCom2_execCut (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R}
    (hA : (maliciousGMWWordOfHCom2ExecCutSource n wIn wOut control).Eligible control A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMWWordOfHCom2ExecCutSource n wIn wOut control).Tests
      (sfePartyPort n wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (maliciousGMWWordProtocolOfHCom2 n wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMWWordProtocolOfHCom2_of_cost n wIn wOut C hA.1
    hA.2.requestCostBounded Cset Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMWWordProtocolOfHCom2_isPPT_of_fixedFinite n wIn wOut C) hA.1 hZ.1 Cset
    hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
