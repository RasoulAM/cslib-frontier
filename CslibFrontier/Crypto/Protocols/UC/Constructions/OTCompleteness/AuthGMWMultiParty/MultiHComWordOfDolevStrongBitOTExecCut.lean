/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Execution-Capped UC Emulation for `fMultiHComWord` over Dolev–Strong and Bit OT

`MultiHComWordOfDolevStrongBitOT` emulates `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrongBitOT n t cap`, whose only ideal subroutines are
`DolevStrong.fMultiSyncSigWord` and `fot Bool`. Its target `multiHComTarget` imposes no
`Computational.ExecCap` on the untruncated ideal execution (#10521). This module restates the
emulation into the `Computational.Profile.execCut` target `multiHComExecCutTarget` and shows that
both untruncated executions have uniform strict-PPT output laws (#1212). Protocol, simulators, and
error are unchanged: only the environments accepted by the source and the obligations on the ideal
side differ.

## Where the caps come from

* **Environment.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment that feeds replies back as requests can double their length in
  each round. The source profile therefore asks for `HasPolyRequestCost`, a condition on the
  environment alone.
* **Ideal `ExecCap`.** `execCap_fMultiHComWord_of_cost` needs a strict-PPT simulator that is
  `AdversaryRequestCostBounded`. Both follow from
  `steadyAdversaryAdmissible_multiHComWordSimOfDolevStrongBitOT` and, for a general adversary, from
  `SteadyAdversaryAdmissible.compSim`.
* **Real `ExecCap`.** `hasPolyRequestCost_absorbAdversary` transports the request-cost bound of the
  environment through any strict-PPT `AdversaryRequestCostBounded` adversary, and
  `Machine.IsPPTFamily.replyCapOn_of_cost` applies to the strict-PPT certificate of the protocol.
  `SteadyAdversaryAdmissible` is not needed.

The caps and output laws hold for every threshold `t` and every static corruption set `C`. The
condition `C.card ≤ t ∨ C = Finset.univ` is used only for closeness.

## Model boundary

The restrictions of `MultiHComWordOfDolevStrongBitOT` carry over, except for the uncapped target:
the retained synchronous abort `MultiHComHybridWordState.setAbortAll` and the condition
`C.card ≤ t ∨ C = Finset.univ` (suffix `_of_syncAbort_of_card_le`), the local ideal
`DolevStrong.fMultiSyncSigWord` and `fot Bool` hybrids, constant `n ≥ 1` and `t` with strict-PPT
bounds exponential in `n * (t + 2)` (`DolevStrong.dsGrowthConst`), `SteadyAdversaryAdmissible`
adversaries in the emulation theorems (#5293), and uniform strict-PPT auxiliary-input samplers.
Every theorem that mentions strict PPT assumes `ComputableInPolyTime cap encUnary encUnary`.

One restriction is new: `HasPolyRequestCost` holds on every sequence of replies and not only on
reachable ones, so it excludes some strict-PPT environments (#10521).

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, with no computational hardness assumption and no claimed
equivalence with interactive Turing machine UC [Canetti2020].

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `multiHComOfDolevStrongBitOTExecCutThresholdSource`: `multiHComOfDolevStrongBitOTThresholdSource`
  with a polynomial-time bound on the request cost of the environment.
* `multiHComOfDolevStrongBitOTExecCutThresholdRuntimeSource`: its
  `Computational.RuntimeBudget`-indexed form.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `execCap_multiHComWordProtocolOfDolevStrongBitOT_of_cost`: real-side execution cap.
* `multiHComWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncAbort_of_card_le`: concrete
  emulation into the execution-capped target, with error `multiHComWordOfBitOTErr n cap κ`.
* `multiHComWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncAbort_of_card_le`:
  asymptotic witnesses and emulation into the execution-capped target.
* `isPPT_ideal_exec_multiHComWordOfDolevStrongBitOT_of_cost`,
  `isPPT_real_exec_multiHComWordOfDolevStrongBitOT_of_cost`: strict-PPT output laws of the
  untruncated ideal and real executions.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped profiles -/

/-- Library definition (no cited definition):
`multiHComOfDolevStrongBitOTThresholdSource n t control` restricted to environments with
`HasPolyRequestCost`, that is, whose total `WordInterface.requestCost` is at most a polynomial-time
computable function of `(1^κ, z)`, whatever replies they receive (#10521). The added condition
mentions neither the adversary, the simulator, the protocol, nor the corruption set. -/
@[expose] noncomputable def multiHComOfDolevStrongBitOTExecCutThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R :=
  (multiHComOfDolevStrongBitOTThresholdSource n t control).andTester fun _ _ Z =>
    HasPolyRequestCost (multiHComPartyPort n) control Z

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed form of
`multiHComOfDolevStrongBitOTExecCutThresholdSource` with reply-cap floor `0`. -/
@[expose] noncomputable def multiHComOfDolevStrongBitOTExecCutThresholdRuntimeSource (n t : ℕ)
    [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComOfDolevStrongBitOTExecCutThresholdSource n t control) (fun _ => 0)

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of
`multiHComWordProtocolOfDolevStrongBitOT n t cap` carries the full `Computational.ExecCap` (#10521),
for every threshold `t` and every corruption set. `SteadyAdversaryAdmissible` is not required. -/
theorem execCap_multiHComWordProtocolOfDolevStrongBitOT_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComOfDolevStrongBitOTCompNetPort n) control
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) A C Z :=
  ⟨(hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((multiHComWordProtocolOfDolevStrongBitOT_isPPT n t hcap).corruptRouter
      (WordPort.computable_partyIndex (multiHComIn n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n)
        (multiHComOfDolevStrongBitOTRealNetPort n) control hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ` and
`SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]): concrete witness that
`compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A` simulates every eligible `A` with the full
`Computational.ExecCap` against `fMultiHComWord n cap` (#10521), the same runtime budget, and error
`multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongBitOTExecCutThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComOfDolevStrongBitOTExecCutThresholdRuntimeSource n t control)
      (multiHComExecCutRuntimeTarget n cap control)
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A) (fun _ b => b)
      (fun κ _ => multiHComWordOfBitOTErr n cap κ) where
  eligible := ⟨isPPT_compSim_multiHComWordSimOfDolevStrongBitOT n t hcap hA.2, trivial⟩
  carry _ _ C Z _ h := ⟨execCap_fMultiHComWord_of_cost n cap
    (isPPT_compSim_multiHComWordSimOfDolevStrongBitOT n t hcap hA.2)
    (hA.2.compSim
      (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrongBitOT n t hcap)).requestCostBounded
    C Z h.1.2, h.2⟩
  bound κ b C Z draw h :=
    (multiHComWordOfDolevStrongBitOT_concreteWitness_of_syncAbort_of_card_le n t hcap control
      hA).bound κ b C Z draw ⟨h.1.1, h.2⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in the module docstring; neither `Computational.BoundedEmulation` nor ITM UC
[Canetti2020]): concrete emulation of `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrongBitOT n t cap` into the execution-capped target (#10521), with
the same runtime budget and error `multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComOfDolevStrongBitOTExecCutThresholdRuntimeSource n t control)
      (multiHComExecCutRuntimeTarget n cap control)
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol
      (fun _ b => b) (fun κ _ => multiHComWordOfBitOTErr n cap κ) :=
  fun _ hA =>
    ⟨_, multiHComWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncAbort_of_card_le n t hcap
      control hA⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ`; not ITM UC
[Canetti2020]): `multiHComWordSimOfDolevStrongBitOT n t cap` simulates `dummyAdversary` and carries
the full `Computational.ExecCap` against `fMultiHComWord n cap` (#10521). -/
theorem multiHComWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfDolevStrongBitOTRealNetPort n)
      (multiHComOfDolevStrongBitOTExecCutThresholdSource n t
        (multiHComOfDolevStrongBitOTRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComOfDolevStrongBitOTRealNetPort n))
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n))
      (multiHComWordSimOfDolevStrongBitOT n t cap) where
  eligible := ⟨multiHComWordSimOfDolevStrongBitOT_isPPT n t hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1,
    execCap_fMultiHComWord_of_cost n cap (multiHComWordSimOfDolevStrongBitOT_isPPT n t hcap)
      (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrongBitOT n t hcap).requestCostBounded
      C Z hZ.2.2⟩
  close C Z hZ := (multiHComWordOfDolevStrongBitOT_dummyWitness_of_syncAbort_of_card_le n t
    hcap).close C Z ⟨hZ.1, hZ.2.1⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ` and
`SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]):
`compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A` simulates every eligible adversary `A` and
carries the full `Computational.ExecCap` against `fMultiHComWord n cap` (#10521). -/
theorem multiHComWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncAbort_of_card_le
    (n t : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongBitOTExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComOfDolevStrongBitOTExecCutThresholdSource n t control)
      (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A) :=
  (multiHComWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncAbort_of_card_le n t hcap control
    hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in the module docstring; neither `Computational.BoundedEmulation` nor ITM UC
[Canetti2020]): uniform strict-PPT emulation of `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrongBitOT n t cap` into the execution-capped target, for all
constants `n ≥ 1` and `t`, corruption sets with `C.card ≤ t ∨ C = Finset.univ`, and every `cap`
computable in polynomial time from unary `κ` to unary `cap κ`. In contrast to
`multiHComWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncAbort_of_card_le`, the simulator must
keep the untruncated ideal execution within `Computational.ExecCap` (#10521). -/
theorem multiHComWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncAbort_of_card_le
    (n t : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComOfDolevStrongBitOTExecCutThresholdSource n t control)
      (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncAbort_of_card_le n t hcap
      control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fMultiHComWord n cap` with
`compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A` (#10521), for every threshold `t` and every
corruption set. `SteadyAdversaryAdmissible` is not required: the adversary is absorbed into the
environment. -/
theorem isPPT_ideal_exec_multiHComWordOfDolevStrongBitOT_of_cost (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fMultiHComWord n cap).toProtocol
      (compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A) C Z κ z) := by
  have hsim := multiHComWordSimOfDolevStrongBitOT_isPPT n t hcap
  have hcaps := execCap_fMultiHComWord_of_cost n cap hsim
    (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrongBitOT n t hcap).requestCostBounded C
    (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n)
      (multiHComOfDolevStrongBitOTRealNetPort n) control hcostA C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hsim
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `multiHComWordProtocolOfDolevStrongBitOT n t cap`
with `A` (#10521), for every threshold `t` and every corruption set. `SteadyAdversaryAdmissible` is
not required. -/
theorem isPPT_real_exec_multiHComWordOfDolevStrongBitOT_of_cost (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    IsPPT encBool
      (fun κ z => exec (multiHComWordProtocolOfDolevStrongBitOT n t cap) A C Z κ z) :=
  have hcaps := execCap_multiHComWordProtocolOfDolevStrongBitOT_of_cost n t hcap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocolOfDolevStrongBitOT_isPPT n t hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
