/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Execution-Capped UC Emulation for `n`-Party Authenticated GMW over Bit OT Alone

`AuthGMWMultiParty.AuthGMWWordOfBitOT` emulates `fAuthGMWWord n cap` by
`authGMWWordProtocolOfBitOT n cap`, whose only ideal subroutine is 1-out-of-2 bit OT `fot Bool`,
into the uncapped target `authGMWWordTarget`, which imposes no `Computational.ExecCap` on the
untruncated ideal execution (#10521). This module restates the emulation into the existing
`Computational.Profile.execCut` target `authGMWExecCutTarget` and shows that both untruncated
executions have uniform strict-PPT output laws (#1212). Protocol, simulators, and statistical error
`authGMWOfBitOTErr` are unchanged: only the admitted environments and the obligations on the ideal
side differ.

## Where the caps come from

* **Ideal `ExecCap`.** Every reply of `fAuthGMWWord n cap` encodes in at most
  `authGMWDummyReplyBound n` bits, so `execCap_fAuthGMWWord_of_cost` applies to every strict-PPT
  simulator, in particular to `authGMWWordSimOfBitOT n cap` and to
  `compSim (authGMWWordSimOfBitOT n cap) A`. It needs a `HasPolyRequestCost` environment: a
  strict-PPT certificate bounds a reply only relative to the request and the stored state, so an
  environment that feeds replies back as requests can double their length in each round.
* **Real `ExecCap`.** The nested bit-OT sessions have replies that grow with their state, so
  `execCap_authGMWWordProtocolOfBitOT_of_cost` transports the request-cost bound through the
  adversary with `hasPolyRequestCost_absorbAdversary`. This needs `AdversaryRequestCostBounded`, but
  neither `SteadyAdversaryAdmissible` nor a bound on the number of calls.
* **Output laws.** `isPPT_ideal_exec_authGMWWordOfBitOT_of_cost` and
  `isPPT_real_exec_authGMWWordOfBitOT_of_cost` have the same hypotheses as the real `ExecCap`,
  together with strict PPT of the environment. On the ideal side the adversary is absorbed into the
  environment, so that `compSim (authGMWWordSimOfBitOT n cap) A` itself need not be strict PPT.

## Request cost and call count

`authGMWWordOfBitOTExecCutSource` adds `HasPolyRequestCost` to the tester of `authGMWOfBitOTSource`
and keeps its alternative "`C` is downward closed or `absorbAdversary C A Z` is `PolyBounded`".
The second condition does not follow from the first: `WordInterface.requestCost` charges a query on
the execution interface its encoded length plus one, but charges private coins nothing, whereas
`Environment.PolyBounded` counts private coins as calls. The error bound
`advantage_authGMWWordProtocolOfBitOT_compSim_le` is stated in the latter count, because string OT
over bit OT is simulated with an error per call unless `C` is downward closed. The call bound is
used only for closeness, not for the caps or the output laws. Whether closeness holds without it is
not decided here.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed. The remaining restrictions are:

* **Synchronous barriers and implicit broadcast (#1212):** the protocol is the one of the
  `_of_syncBarrier` theorems, with the monolithic `finalizeWire` and `abort` steps and the shared
  public transcript of `authGMWHybridWord`, and with the implicit authenticated broadcast and
  `C.Nonempty`-gated synchronous abort (no-op when `C = ∅`) of `multiHComHybridWord`. The module
  docstring of `AuthGMWMultiParty.AuthGMWWordOfBitOT` lists these stand-ins.
* **Hybrid model and inline channels (#1212):** the only ideal subroutine is local (non-global)
  `fot Bool`, used in both directions between each pair of parties. Authenticated point-to-point
  channels are modeled inline.
* **Adversaries (#5293):** the emulation theorems require `SteadyAdversaryAdmissible`, as in
  `authGMWOfBitOTSource`.
* **Environments (#10521):** the request-cost bound holds on every sequence of replies and not only
  on reachable ones, and so does the call bound for `C` not downward closed. They exclude some
  strict-PPT environments.
* **Party count and capacity:** `n ≥ 1` is a constant, not a function of `κ`, and
  `cap` is computable in polynomial time from unary `κ` to unary `cap κ`, as strict PPT of
  `authGMWWordProtocolOfBitOT n cap` requires.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOTExecCutSource`: `authGMWOfBitOTSource` with a
  polynomial-time bound on the request cost of the environment.

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_authGMWWordProtocolOfBitOT_of_cost`: real-side execution cap
  (reusing `Cslib.Crypto.Protocols.UC.execCap_fAuthGMWWord_of_cost` on the ideal side).
* `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier`:
  witnesses and emulation into the execution-capped target.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_authGMWWordOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_authGMWWordOfBitOT_of_cost`: strict-PPT output laws of
  the untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party GMW protocol context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): `authGMWOfBitOTSource n control` restricted to
environments with `HasPolyRequestCost`, that is, whose total `WordInterface.requestCost` is at most
a polynomial-time computable function of `(1^κ, z)`, whatever replies they receive (#10521). The
condition of `authGMWOfBitOTSource` that `C` is downward closed or `absorbAdversary C A Z` makes
polynomially many calls is kept, because the request cost does not charge private coins. No
condition mentions the simulator or the protocol. -/
@[expose] noncomputable def authGMWWordOfBitOTExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R :=
  { authGMWOfBitOTSource n control with
    tester := fun A C Z => (authGMWOfBitOTSource n control).tester A C Z ∧
      HasPolyRequestCost (authGMWPartyPort n) control Z }

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of `authGMWWordProtocolOfBitOT n cap` carries
the full `Computational.ExecCap` (#10521). Neither `SteadyAdversaryAdmissible` nor a bound on the
number of calls is required, for any corruption set. -/
theorem execCap_authGMWWordProtocolOfBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWOfBitOTCompNetPort n) control
      (authGMWWordProtocolOfBitOT n cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((authGMWWordProtocolOfBitOT_isPPT n hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n) (authGMWOfBitOTRealNetPort n)
        control hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-barrier step of `#1212` over ideal `fot Bool` (restrictions as in the module
docstring, including the polynomial call bound when `C` is not downward closed; not ITM UC
[Canetti2020]): `authGMWWordSimOfBitOT n cap` simulates `dummyAdversary` for every static corruption
set and carries the full `Computational.ExecCap` against `fAuthGMWWord n cap` (#10521). -/
theorem authGMWWordOfBitOT_execCut_dummy_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfBitOTRealNetPort n)
      (authGMWWordOfBitOTExecCutSource n (authGMWOfBitOTRealNetPort n))
      (authGMWExecCutTarget n cap (authGMWOfBitOTRealNetPort n))
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n))
      (authGMWWordSimOfBitOT n cap) where
  eligible := ⟨authGMWWordSimOfBitOT_isPPT n hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap (authGMWWordSimOfBitOT_isPPT n hcap)
    C Z hZ.2.2⟩
  close C Z hZ := (authGMWWordOfBitOTDummyWitness_of_syncBarrier n hcap).close C Z ⟨hZ.1, hZ.2.1⟩

/-- Synchronous-barrier step of `#1212` over ideal `fot Bool` (restrictions as in the module
docstring, including `SteadyAdversaryAdmissible` #5293 and the polynomial call bound when `C` is not
downward closed; not ITM UC [Canetti2020]): `compSim (authGMWWordSimOfBitOT n cap) A` simulates
every `authGMWWordOfBitOTExecCutSource`-eligible adversary `A` for every static corruption set and
carries the full `Computational.ExecCap` against `fAuthGMWWord n cap` (#10521). -/
theorem authGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R}
    (hA : (authGMWWordOfBitOTExecCutSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWWordOfBitOTExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfBitOT n cap) A) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfBitOT n hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap
    (isPPT_compSim_authGMWWordSimOfBitOT n hcap hA.2) C Z hZ.2.2⟩
  close C Z hZ := (authGMWWordOfBitOTWitness_of_syncBarrier n hcap control hA).close C Z
    ⟨hZ.1, hZ.2.1⟩

/-- Synchronous-barrier step of `#1212` over ideal `fot Bool` (restrictions as in the module
docstring; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): uniform strict-PPT
emulation of `fAuthGMWWord n cap` by `authGMWWordProtocolOfBitOT n cap` into the execution-capped
target, for every constant `n ≥ 1`, every static corruption set, and every `cap` computable in
polynomial time from unary `κ` to unary `cap κ`. In contrast to
`authGMWWordOfBitOT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`, the simulator must keep the
untruncated ideal execution within `Computational.ExecCap` (#10521). -/
theorem authGMWWordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWWordOfBitOTExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA => ⟨_, authGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier n hcap control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fAuthGMWWord n cap` with
`compSim (authGMWWordSimOfBitOT n cap) A` (#10521). Neither `SteadyAdversaryAdmissible` nor a bound
on the number of calls is required, for any corruption set. -/
theorem isPPT_ideal_exec_authGMWWordOfBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n cap).toProtocol
      (compSim (authGMWWordSimOfBitOT n cap) A) C Z κ z) := by
  have hS := authGMWWordSimOfBitOT_isPPT n hcap
  have hcaps := execCap_fAuthGMWWord_of_cost n cap hS C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n) (authGMWOfBitOTRealNetPort n)
      control hcostA C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (fAuthGMWWord_isPPT n (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `authGMWWordProtocolOfBitOT n cap` with `A`
(#10521). Neither `SteadyAdversaryAdmissible` nor a bound on the number of calls is required, for
any corruption set. -/
theorem isPPT_real_exec_authGMWWordOfBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBitOT n cap) A C Z κ z) :=
  have hcaps := execCap_authGMWWordProtocolOfBitOT_of_cost n hcap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfBitOT_isPPT n hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
