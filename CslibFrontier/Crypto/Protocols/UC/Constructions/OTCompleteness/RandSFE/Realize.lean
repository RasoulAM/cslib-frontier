/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Randomized SFE from Deterministic SFE: Emulation

Uniform randomized circuit-family SFE with abort reduces to uniform deterministic circuit-family
SFE with abort, with error `0`: `randSFEProtocol` emulates `fsfeRandCircuitFamily` for every
corruption set, with the strict-PPT simulator `randSFESim`. The results are stated

* for concrete runtime budgets (`randSFE_concreteWitness`) and asymptotically
  (`randSFE_emulatesOn`), and
* into the target `Computational.Profile.execCut` (`randSFE_execCut_concreteWitness`,
  `randSFE_emulatesOn_execCut`), which admits only environments whose untruncated ideal execution
  is polynomially bounded (`Computational.ExecCap`, `#10521`).

## Model boundary

* The subroutine is the *ideal* functionality `fsfeCircuitFamily`. The `OfBitOT` module of this
  directory composes the protocol with one over ideal bit OT.
* These are intermediate results toward `#1212` (supporting `#5285` and `#10521`), for a fixed
  number `n ≥ 1` of parties, one session, static corruption, and the pull-based uniform strict-PPT
  word-port model of this library. No equivalence with interactive Turing machine UC [Canetti2020]
  is claimed.
* Adversaries are `SteadyAdversaryAdmissible` (`#5293`), which makes their composition with the
  simulator strict PPT (at `Finset.univ`, `randSFESim` runs `fsfeCircuitFamily` locally, whose
  state-stored `secParam` prevents a global state-independent reply bound when `wOut` grows); the
  dummy adversary is admissible. The equality of distributions `eval_exec_randSFE_compSim_eq` needs
  no such restriction, and the execution caps and output laws need only
  `AdversaryRequestCostBounded`.
* The `execCut` results require `HasPolyRequestCost` of the environment, a bound on its requests
  over all reply sequences (`#10521`). `execCap_fsfeRandCircuitFamily_of_cost` assumes only
  `PolynomiallyBounded wOut`, with no uniformity premise on the input width, tape width, or circuit
  family.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFESource`, `Cslib.Crypto.Protocols.UC.randSFEExecCutSource`,
  `Cslib.Crypto.Protocols.UC.randSFEExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.randSFEExecCutCallTarget`: UC profiles. The uncapped targets use
  `Computational.Profile.all (sfeFamilyIdealNetPort n)` (and its `Computational.ConcreteProfile`
  runtime lift) directly, avoiding a dependency on the malicious-GMW realization modules.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_randSFE_compSim_eq`: equality of the output distributions
  for every adversary.
* `Cslib.Crypto.Protocols.UC.randSFE_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.randSFE_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.randSFE_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.randSFE_emulatesOn_execCut`: emulation.
* `Cslib.Crypto.Protocols.UC.execCap_fsfeRandCircuitFamily_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_randSFEProtocol_of_cost`: execution caps on both sides.
* `Cslib.Crypto.Protocols.UC.isPPT_real_exec_randSFE_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_randSFE_of_cost`: strict-PPT output laws of both
  untruncated executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: emulation, as context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640): the coin-sharing reduction for private
  (semi-honest) computation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-- For every adversary, environment, and corruption set, the real execution of `randSFEProtocol`
and the ideal execution of `fsfeRandCircuitFamily` with `compSim (randSFESim …) A` have the same
output distribution. -/
theorem eval_exec_randSFE_compSim_eq (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocol n wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESim n wIn wRand wOut C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, eval_exec_randSFESim_eq, exec_compSim]

/-- Source profile of `randSFEProtocol`: `SteadyAdversaryAdmissible` adversaries (`#5293`) and
all strict-PPT environments. -/
@[expose] def randSFESource (n : ℕ) [NeZero n] {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR where
  network := randSFERealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFERealNetPort n) ctl
  tester _ _ _ := True

/-- `randSFESource` restricted to environments with polynomially bounded request cost
(`#10521`). -/
@[expose] def randSFEExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR :=
  { randSFESource n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- Target profile that admits only tests with a polynomially bounded untruncated ideal execution
of `fsfeRandCircuitFamily` (`Computational.ExecCap`, `#10521`). -/
@[expose] def randSFEExecCutTarget (n : ℕ) [NeZero n] (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
    (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol

/-- `randSFEExecCutTarget` with a trivial call index `ℕ`, for call-indexed concrete emulation into
the execution-capped target (`#10521`). -/
@[expose] def randSFEExecCutCallTarget (n : ℕ) [NeZero n] (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR ℕ where
  adversary := (randSFEExecCutTarget n wIn wRand wOut C ctl).Eligible ctl
  tester _ _ S Cset Z _ := (randSFEExecCutTarget n wIn wRand wOut C ctl).Tests
    (sfeFamilyPartyPort n) ctl S Cset Z

section Efficient

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

include hwIn hwRand hC

/-- Composing `randSFESim` with a steady adversary gives a uniform strict-PPT simulator. -/
theorem isPPT_compSim_randSFESim
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (randSFERealNetPort n) ctl A) :
    (compSim (randSFESim n wIn wRand wOut C) A).IsPPT (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (randSFESim_isPPT n C hwIn hwRand hC)

/-- Intermediate step toward `#1212` (over ideal deterministic SFE; uncapped target, `#10521`):
`randSFESim` simulates every eligible adversary with error `0` within the same runtime budget. -/
theorem randSFE_concreteWitness
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR}
    (hA : (randSFESource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (randSFESource n ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (Computational.Profile.all (sfeFamilyIdealNetPort n)) (fun _ => 0))
      (randSFEProtocol n wIn wRand wOut C) (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESim n wIn wRand wOut C) A) (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨isPPT_compSim_randSFESim C hwIn hwRand hC hA.2, trivial⟩
    (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
    (eval_exec_randSFE_compSim_eq n wIn wRand wOut C A)

/-- Intermediate step toward `#1212` (over ideal deterministic SFE; uncapped target, `#10521`; not
interactive Turing machine UC): `randSFEProtocol` emulates `fsfeRandCircuitFamily` for every
corruption set. -/
theorem randSFE_emulatesOn :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFESource n ctl)
      (Computational.Profile.all (sfeFamilyIdealNetPort n))
      (randSFEProtocol n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, (randSFE_concreteWitness C hwIn hwRand hC hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero⟩

omit hwIn hwRand hC in
/-- Execution cap of the ideal functionality, for every strict-PPT simulator and every environment
with polynomially bounded request cost. Only a polynomial bound on `wOut` is required; no
uniformity of `wIn`, `wRand`, or `C` is assumed. -/
theorem execCap_fsfeRandCircuitFamily_of_cost
    (hwOut : PolynomiallyBounded wOut)
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) ctl) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S Cset Z :=
  ⟨(hS.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hZ,
    fsfeRandCircuitFamily_replyCap n C hwOut Cset _⟩

/-- Execution cap of the real protocol, for every strict-PPT adversary and environment with
polynomially bounded request cost. The adversary need not be steady. -/
theorem execCap_randSFEProtocol_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR}
    (hA : A.IsPPT (randSFERealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFERealNetPort n) ctl A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyIdealNetPort n)) ctl
      (randSFEProtocol n wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocol_isPPT n C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- `randSFE_concreteWitness` into the target with an execution cap (`#10521`). The error is `0` and
the runtime budget is unchanged. -/
theorem randSFE_execCut_concreteWitness
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR}
    (hA : (randSFEExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (randSFEExecCutSource n ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (randSFEExecCutTarget n wIn wRand wOut C ctl) (fun _ => 0))
      (randSFEProtocol n wIn wRand wOut C) (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESim n wIn wRand wOut C) A) (fun _ b => b) (fun _ _ => 0) :=
  have hS := isPPT_compSim_randSFESim C hwIn hwRand hC hA.2
  Computational.ConcreteWitness.of_eval_eq ⟨hS, trivial⟩
    (fun _ _ Cset _ _ h => ⟨execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hS Cset h.1, h.2⟩)
    (eval_exec_randSFE_compSim_eq n wIn wRand wOut C A)

/-- Intermediate step toward `#1212` (over ideal deterministic SFE; environments with
`HasPolyRequestCost`; not interactive Turing machine UC): `randSFEProtocol` emulates
`fsfeRandCircuitFamily` into the target with an execution cap (`#10521`). -/
theorem randSFE_emulatesOn_execCut :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocol n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, (randSFE_execCut_concreteWitness C hwIn hwRand hC hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero⟩

/-- The output of the untruncated real execution is a uniform strict-PPT function of `(1^κ, z)`. -/
theorem isPPT_real_exec_randSFE_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR}
    (hA : A.IsPPT (randSFERealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFERealNetPort n) ctl A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFEProtocol n wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocol_isPPT n C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- The output of the untruncated ideal execution is a uniform strict-PPT function of
`(1^κ, z)`, since it has the distribution of the real one. -/
theorem isPPT_ideal_exec_randSFE_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) AdvQ AdvR}
    (hA : A.IsPPT (randSFERealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFERealNetPort n) ctl A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESim n wIn wRand wOut C) A) Cset Z κ z) :=
  (isPPT_real_exec_randSFE_of_cost C hwIn hwRand hC hA hcostA Cset hZ hcostZ).congr
    fun κ z => eval_exec_randSFE_compSim_eq n wIn wRand wOut C A Cset Z κ z

end Efficient

end Cslib.Crypto.Protocols.UC
