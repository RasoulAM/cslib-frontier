/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap

/-!
# Execution-Capped UC Emulation for `n`-Party Authenticated GMW

`AuthGMWMultiParty.AuthGMWWordRealize` emulates `fAuthGMWWord n cap` by `authGMWWordProtocol n cap`
into the uncapped target `authGMWWordTarget`, which imposes no `Computational.ExecCap` on the
untruncated ideal execution (#10521). This module restates the emulation into the
`Computational.Profile.execCut` target `authGMWExecCutTarget` and shows that both untruncated
executions have uniform strict-PPT output laws (#1212).

## Where the caps come from

* **Ideal `ProtocolCap`.** Every reply of `fAuthGMWWord n cap` encodes in at most
  `authGMWDummyReplyBound n` bits, so `protocolCap_fAuthGMWWord` holds for every simulator and
  every environment, efficient or not. In particular no simulator can grow words by echoing them
  through this functionality, unlike `fsig.multiSession (Fin m)` in `JointStateSignature.Realize`,
  and `tests_authGMWExecCutTarget_iff` reduces the hardened target to strict PPT of the environment
  together with `Computational.AdversaryCap`.
* **`AdversaryCap`.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment that feeds replies back as requests can double their length in
  each round. The source profile `authGMWExecCutSource` therefore asks for a polynomial-time bound
  on the total `WordInterface.requestCost` of the environment, a condition on the environment
  alone. Under it `execCap_fAuthGMWWord_of_cost` holds for every strict-PPT simulator, in
  particular for `authGMWSimWord n cap` and for `compSim (authGMWSimWord n cap) A`. More generally,
  `execCap_fAuthGMWWord_compSim_of_cost` applies `Computational.adversaryCap_compSim_of_cost` to
  `compSim S A` for any strict-PPT simulator `S` and any strict-PPT `AdversaryRequestCostBounded`
  adversary `A`, without requiring `SteadyAdversaryAdmissible`.
* **Real `ProtocolCap`.** The hybrid subroutines `fMultiHComWord` and `fHComMulWord` have replies
  that grow with their state, so `execCap_authGMWWordProtocol_of_cost` transports the request-cost
  bound through any `AdversaryRequestCostBounded` adversary (in particular, any
  `SteadyAdversaryAdmissible` one).

The statistical error is that of `advantage_authGMWWord_dummy_le` and
`advantage_authGMWWord_compSim_le`, namely
`cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`: the simulators are unchanged, and only
the admitted environments and the obligations on the ideal side differ.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed. The remaining restrictions are:
* **Adversaries (#5293):** `SteadyAdversaryAdmissible`, as in `authGMWWordSource`.
* **Environments (#10521):** the request-cost bound above, on every sequence of replies and not only
  on reachable ones. It excludes some strict-PPT environments that `authGMWWordSource` admits.
* **Synchronous barriers:** the protocol is the one of the `_of_syncBarrier` theorems, with the
  monolithic `finalizeWire` and `abort` steps and the shared public transcript described in
  `AuthGMWMultiParty.AuthGMWWordRealize`.
* **Hybrid model:** the subroutines are the ideal `fMultiHComWord` and `fHComMulWord` sessions of
  `authGMWSubFamilyWord n cap`, not realizations of them.
* **Party count:** `n ≥ 1` is a constant, not a function of `κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWExecCutSource`: `authGMWWordSource` with a polynomial-time bound
  on the request cost of the environment.
* `Cslib.Crypto.Protocols.UC.authGMWExecCutTarget`: the `Computational.Profile.execCut` target for
  `fAuthGMWWord n cap`.
* `Cslib.Crypto.Protocols.UC.authGMWExecCutCallTarget`: `authGMWExecCutTarget` lifted to a trivially
  call-indexed `Computational.ConcreteProfile` (`ℕ`).

## Main results

* `Cslib.Crypto.Protocols.UC.protocolCap_fAuthGMWWord`,
  `Cslib.Crypto.Protocols.UC.tests_authGMWExecCutTarget_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_fAuthGMWWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fAuthGMWWord_compSim_of_cost`: ideal-side execution caps.
* `Cslib.Crypto.Protocols.UC.execCap_authGMWWordProtocol_of_cost`: real-side execution caps.
* `Cslib.Crypto.Protocols.UC.authGMWWord_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWord_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWord_emulatesOn_execCut_admissible_of_syncBarrier`:
  witnesses and emulation into the execution-capped target.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_fAuthGMWWord_compSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_authGMWWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_authGMWWord_execCut`: strict-PPT output laws of the
  untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party GMW protocol context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped profiles -/

/-- Library definition (no cited definition): `authGMWWordSource n control` restricted to
environments whose total `WordInterface.requestCost` is at most a polynomial-time computable
function of `(1^κ, z)`, whatever replies they receive (#10521). The condition mentions neither the
simulator nor the protocol. -/
@[expose] noncomputable def authGMWExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R :=
  { authGMWWordSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): the `Computational.Profile.execCut` target for
`(fAuthGMWWord n cap).toProtocol` at control port `control` (#10521). Unlike `authGMWWordTarget`, it
admits a test only when both links of the untruncated ideal execution carry reply caps. -/
@[expose] noncomputable def authGMWExecCutTarget (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) Q R :=
  Computational.Profile.execCut (authGMWPartyPort n) (authGMWBackPort n) control
    (fAuthGMWWord n cap).toProtocol

/-- Library definition (no cited definition): `authGMWExecCutTarget n cap control` with a trivial
call index `ℕ`, for call-indexed concrete emulation into the execution-capped target (`#10521`),
mirroring `hComMulExecCutCallTarget`. -/
@[expose] def authGMWExecCutCallTarget (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n) Q R ℕ where
  adversary := (authGMWExecCutTarget n cap control).Eligible control
  tester _ _ S C Z _ :=
    (authGMWExecCutTarget n cap control).Tests (authGMWPartyPort n) control S C Z

/-! ### Ideal-side execution caps -/

/-- The ideal functionality `fAuthGMWWord n cap` satisfies `Computational.ProtocolCap` against every
simulator and every environment, because each of its routed replies encodes in at most
`authGMWDummyReplyBound n` bits. -/
theorem protocolCap_fAuthGMWWord (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (S : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) :
    Computational.ProtocolCap (authGMWPartyPort n) (authGMWBackPort n)
      (fAuthGMWWord n cap).toProtocol S C Z :=
  Computational.ReplyCap.of_global _ C
    ⟨fun _ => authGMWDummyReplyBound n, PolyBounded.const _, fun _ q _ x _ => by
      rcases q with pq | nq
      · exact (Nat.le_succ _).trans (length_authGMWIdealNetPort_reply_le n (.inl x.1))
      · exact length_authGMWIdealNetPort_reply_le n x.1⟩

/-- Test admission under `authGMWExecCutTarget` is strict PPT of the environment together with
`Computational.AdversaryCap`; the `Computational.ProtocolCap` half of `Computational.ExecCap` is
automatic by `protocolCap_fAuthGMWWord`. -/
theorem tests_authGMWExecCutTarget_iff (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R)
    (S : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) :
    (authGMWExecCutTarget n cap control).Tests (authGMWPartyPort n) control S C Z ↔
      Z.IsPPT (authGMWPartyPort n) control ∧
        Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n) control S C Z :=
  (Computational.Profile.tests_execCut_iff _ _ _ _ S C Z).trans
    (and_congr_right fun _ => and_iff_left (protocolCap_fAuthGMWWord n cap S C Z))

/-- For an environment of polynomially bounded request cost, every strict-PPT simulator `S` carries
the full `Computational.ExecCap` against `fAuthGMWWord n cap` (#10521). -/
theorem execCap_fAuthGMWWord_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    {control : WordPort Q R}
    {S : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) Q R}
    (hS : S.IsPPT (authGMWIdealNetPort n) control) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) control
      (fAuthGMWWord n cap).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost,
    protocolCap_fAuthGMWWord n cap S C Z⟩

/-- Steadiness-free ideal-side execution cap (#10521, #5293): for every strict-PPT simulator `S`,
every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible` or a call bound), and every environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (without requiring `Environment.IsPPT` or a call
bound), `compSim S A` carries the full `Computational.ExecCap` against `fAuthGMWWord n cap`. -/
theorem execCap_fAuthGMWWord_compSim_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    {NetQ NetR Q R : Type} {net : WordPort NetQ NetR} {control : WordPort Q R}
    {S : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n) NetQ NetR}
    {A : Adversary n Q R NetQ NetR}
    (hS : S.IsPPT (authGMWIdealNetPort n) net)
    (hA : A.IsPPT net control)
    (hcostA : AdversaryRequestCostBounded net control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) control
      (fAuthGMWWord n cap).toProtocol (compSim S A) C Z :=
  ⟨Computational.adversaryCap_compSim_of_cost (authGMWPartyPort n) net (authGMWIdealNetPort n)
      control hS hA hcostA C Z hcost,
    protocolCap_fAuthGMWWord n cap (compSim S A) C Z⟩

/-! ### Real-side execution caps -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of `authGMWWordProtocol n cap` carries the full
`Computational.ExecCap`. `PolynomiallyBounded cap` is not required. -/
theorem execCap_authGMWWordProtocol_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R}
    (hA : A.IsPPT (authGMWRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWRealNetPort n) control A) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWCompNetPort n) control
      (authGMWWordProtocol n cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((authGMWWordProtocol_isPPT n hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n) (authGMWRealNetPort n) control
        hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module docstring; not
ITM UC [Canetti2020]): `authGMWSimWord n cap` simulates `dummyAdversary` for every static corruption
set and carries the full `Computational.ExecCap` against `fAuthGMWWord n cap` (#10521). -/
theorem authGMWWord_execCut_dummy_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWRealNetPort n)
      (authGMWExecCutSource n (authGMWRealNetPort n))
      (authGMWExecCutTarget n cap (authGMWRealNetPort n))
      (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWRealQ n) (AuthGMWRealR n)) (authGMWSimWord n cap) where
  eligible := ⟨authGMWSimWord_isPPT n hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap (authGMWSimWord_isPPT n hcap) C Z hZ.2⟩
  close C Z hZ := (authGMWWordDummyWitness_of_syncBarrier n hcap hpoly).close C Z ⟨hZ.1, trivial⟩

/-- Synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module docstring,
including `SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]):
`compSim (authGMWSimWord n cap) A` simulates every `authGMWExecCutSource`-eligible adversary `A` for
every static corruption set and carries the full `Computational.ExecCap` against
`fAuthGMWWord n cap` (#10521). -/
theorem authGMWWord_execCut_admissible_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R}
    (hA : (authGMWExecCutSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWSimWord n cap) A) where
  eligible := ⟨isPPT_compSim_authGMWSimWord n hcap hA.2, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap (isPPT_compSim_authGMWSimWord n hcap hA.2) C Z hZ.2⟩
  close C Z hZ := (authGMWWordWitness_of_syncBarrier n hcap hpoly control hA).close C Z
    ⟨hZ.1, trivial⟩

/-- Synchronous-barrier hybrid-model step of `#1212` (restrictions as in the module docstring;
neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`fAuthGMWWord n cap` by `authGMWWordProtocol n cap` into the execution-capped target, for every
constant `n ≥ 1`, every static corruption set, and every polynomially bounded, polynomial-time
computable `cap`. In contrast to `authGMWWord_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`,
the simulator must keep the untruncated ideal execution within `Computational.ExecCap` (#10521). -/
theorem authGMWWord_emulatesOn_execCut_admissible_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA => ⟨_, authGMWWord_execCut_admissible_witness_of_syncBarrier n hcap hpoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- Strict-PPT output law of the untruncated ideal execution of `(fAuthGMWWord n cap).toProtocol`
with `compSim S A`, absorbing `A` into `Z` along `exec_compSim` without requiring
`SteadyAdversaryAdmissible` (`#1212`, `#10521`). -/
theorem isPPT_ideal_exec_fAuthGMWWord_compSim_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {NetQ NetR Q R : Type}
    {realNet : WordPort (RoutedNetQ n (AuthGMWInput n) NetQ) (RoutedNetR AuthGMWOutput NetR)}
    {control : WordPort Q R}
    {S : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) NetQ) (RoutedNetR AuthGMWOutput NetR)}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput NetQ NetR Q R}
    (hS : S.IsPPT (authGMWIdealNetPort n) realNet) (hA : A.IsPPT realNet control)
    (hcostA : AdversaryRequestCostBounded realNet control A) (C : Finset (Fin n))
    {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n cap).toProtocol (compSim S A) C Z κ z) :=
  have hcaps := execCap_fAuthGMWWord_of_cost n cap hS C _
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n) realNet control hcostA C Z hcost)
  (isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (fAuthGMWWord_isPPT n hcap).toProtocol hS (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2).congr fun _ _ => congrArg ProbComp.eval (exec_compSim _ _ _ _ _ _ _).symm

/-- Under `authGMWExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fAuthGMWWord n cap` with
`compSim (authGMWSimWord n cap) A` (#10521, #5293). `PolynomiallyBounded cap` is not required. -/
theorem isPPT_ideal_exec_authGMWWord_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R}
    (hA : (authGMWExecCutSource n control).Eligible control A) (C : Finset (Fin n))
    {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : (authGMWExecCutSource n control).Tests (authGMWPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord n cap).toProtocol (compSim (authGMWSimWord n cap) A) C Z κ z) :=
  have hS := isPPT_compSim_authGMWSimWord n hcap hA.2
  have hcaps := execCap_fAuthGMWWord_of_cost n cap hS C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (fAuthGMWWord_isPPT n hcap).toProtocol hS hZ.1 C hcaps.1 hcaps.2

/-- Under `authGMWExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `authGMWWordProtocol n cap` with `A` (#10521,
#5293). `PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_authGMWWord_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R}
    (hA : (authGMWExecCutSource n control).Eligible control A) (C : Finset (Fin n))
    {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : (authGMWExecCutSource n control).Tests (authGMWPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (authGMWWordProtocol n cap) A C Z κ z) :=
  have hcaps := execCap_authGMWWordProtocol_of_cost n hcap hA.1 hA.2.requestCostBounded C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocol_isPPT n hcap) hA.1 hZ.1 C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
