/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Compose
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Randomized Circuit-Family SFE over Explicit Broadcast and Bit OT

Composes the coin-sharing protocol `randSFEHybrid` with the malicious GMW protocol
`maliciousGMWCircuitFamilyProtocolOfBCBitOT` for the circuit family `xorRandCircuit`. The result
emulates `fsfeRandCircuitFamily`, uniform randomized Boolean circuit-family SFE with abort, for
every static corruption set. Its only ideal subroutines are local instances of explicit broadcast
`fMultiBCWord` and of bit OT `fot Bool`: there is no ideal
signature or commitment and no shared broadcast transcript.

The sibling modules treat the same functionality over other hybrids. `OfBitOT` publishes messages on
an implicit broadcast that is part of the protocol state; here broadcast is an ideal functionality
that the simulator emulates. `OfDolevStrong` replaces broadcast by a protocol over synchronous
signatures and therefore bounds the number of corrupted parties; here no threshold is needed.

## Error and calls

The coin-sharing step is exact, so the error `randSFEOfBCBitOTErr` is that of the deterministic
protocol. A party activation of `randSFEHybrid` makes at most one external call and private coins
are not charged (`ProbOracleComp.IsQueryBounded`), so the number `q` of external calls is unchanged.

* If the corruption set is downward closed, the error does not depend on the number of calls.
* If no party is corrupted, only the `pairCount n` committed-AND soundness terms remain.
* If every party is corrupted, or `n ≤ 1`, the simulation is exact.

The profiles with an execution cap drop the bound on calls: a polynomial bound on the request cost
of the environment (`HasPolyRequestCost`) bounds its calls on the support of every strict-PPT
sampler of auxiliary inputs.

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285` and `#10521`), neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`. The suffix
`_of_syncBarrier` marks the stand-ins inherited from `maliciousGMWCircuitFamilyProtocolOfBCBitOT`,
which are documented in its module:

* Synchronous barriers are not realized by a subroutine: `AuthGMWNetQ.finalizeWire`,
  `AuthGMWNetQ.abort`, and the slot-`1` `MultiHComNetQ.abort` are monolithic activations that branch
  on the corruption set.
* Broadcast is an ideal subroutine and is not realized from point-to-point channels.
  Point-to-point channels are authenticated inline.
* All ideal subroutines are local, not global. Bit OT is used in nested dynamic sessions in both
  directions for each unordered pair of parties.
* The number `n` of parties is a fixed constant, there is one session, corruption is static, and the
  model is the pull-based uniform strict-PPT word-port model of this library. No equivalence with
  interactive Turing machine UC [Canetti2020] is claimed. Ports, profiles, strict-PPT certificates,
  and emulation need `n ≥ 1`; the pointwise bounds hold for every `n` and every circuit family.
* Source profiles require `SteadyAdversaryAdmissible` (`#5293`). The pointwise bounds hold for all
  adversaries, and the execution cap and closed output laws need only strict PPT and
  `AdversaryRequestCostBounded`. `HasPolyRequestCost` bounds requests over all reply sequences
  (`#10521`), and `Computational.Close` quantifies over uniform strict-PPT samplers.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `RandSFEOfBCBitOTNetQ`, `RandSFEOfBCBitOTNetR`, `randSFEOfBCBitOTNetPort`,
  `randSFEOfBCBitOTRealNetPort`: network types and word ports.
* `randSFEProtocolOfBCBitOT`, `randSFESimOfBCBitOT`, `randSFEOfBCBitOTErr`: protocol, simulator, and
  error. The protocol and the simulator are computable.
* `randSFEOfBCBitOTSource`, `randSFEOfBCBitOTCallSource`, `randSFEOfBCBitOTExecCutSource`,
  `randSFEOfBCBitOTExecCutCallSource`: asymptotic and call-indexed UC source profiles, without and
  with a bound on the request cost of the environment.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `advantage_randSFEOfBCBitOT_compSim_le`, `advantage_randSFEOfBCBitOT_compSim_le_of_exact`,
  `advantage_randSFEOfBCBitOT_compSim_le_of_empty`, `eval_exec_randSFEOfBCBitOT_eq_of_univ`,
  `eval_exec_randSFEOfBCBitOT_eq_of_le_one`, `negligible_randSFEOfBCBitOTErr`: advantage bounds and
  exact cases.
* `randSFEOfBCBitOTSource_eligible_dummy`, `randSFEProtocolOfBCBitOT_isPPT`,
  `randSFESimOfBCBitOT_isPPT`: eligibility of the dummy adversary and strict-PPT certificates.
* `randSFEOfBCBitOT_concreteWitness_of_syncBarrier`,
  `randSFEOfBCBitOT_concreteEmulates_of_syncBarrier`,
  `randSFEOfBCBitOT_emulatesOn_of_syncBarrier`: emulation into the target without a cap.
* `randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier`,
  `randSFEOfBCBitOT_execCut_concreteEmulates_of_syncBarrier`,
  `randSFEOfBCBitOT_emulatesOn_execCut_of_syncBarrier`: emulation into the target with an execution
  cap.
* `execCap_randSFEProtocolOfBCBitOT_of_cost`, `isPPT_real_exec_randSFEOfBCBitOT_of_cost`,
  `isPPT_ideal_exec_randSFEOfBCBitOT_of_cost`: execution cap and strict-PPT output laws of the
  untruncated executions.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: emulation and
  composition, as context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares; Sections 7.5.3–7.5.4: malicious multi-party security background.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and UC profiles -/

/-- Raw network queries of `randSFEProtocolOfBCBitOT`. -/
abbrev RandSFEOfBCBitOTNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n)

/-- Raw network replies of `randSFEProtocolOfBCBitOT`. -/
abbrev RandSFEOfBCBitOTNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)

/-- Word port of the raw network of `randSFEProtocolOfBCBitOT`. -/
noncomputable abbrev randSFEOfBCBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n)

/-- Word port of the network of `randSFEProtocolOfBCBitOT` behind the corruption router. -/
noncomputable abbrev randSFEOfBCBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfBCBitOTNetPort n)

/-- Library construction (no cited definition): the coin-sharing protocol over malicious GMW for
`xorRandCircuit`, whose only ideal subroutines are local explicit broadcast `fMultiBCWord` and local
bit OT `fot Bool`. It inherits the synchronous barriers of
`maliciousGMWCircuitFamilyProtocolOfBCBitOT` (`#1212`). -/
@[expose] def randSFEProtocolOfBCBitOT (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Library construction (no cited definition): the straight-line simulator of
`randSFEProtocolOfBCBitOT`. If some party is honest it layers the coin-sharing simulator over that
of malicious GMW, and otherwise it runs the protocol locally. -/
@[expose] def randSFESimOfBCBitOT (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR n))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))))

/-- Statistical error of `randSFEProtocolOfBCBitOT` when `q` external calls enter the composition:
the error of the deterministic protocol for `xorRandCircuit` at the same number of calls. -/
@[expose] noncomputable def randSFEOfBCBitOTErr (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBCBitOTErr n
    (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)) κ
    (maliciousGMWCircuitFamilyComposeCalls n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) κ q)

/-- Asymptotic source profile of `randSFEProtocolOfBCBitOT`: `SteadyAdversaryAdmissible`
adversaries (`#5293`), and a polynomial bound on the number of external calls unless the corruption
set is downward closed (`#10521`). There is no corruption threshold. -/
@[expose] noncomputable def randSFEOfBCBitOTSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR where
  network := randSFEOfBCBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFEOfBCBitOTRealNetPort n) ctl
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ pZ : Polynomial ℕ, ∀ κ z,
      ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ)

/-- `randSFEOfBCBitOTSource` indexed by the number of external calls. -/
@[expose] def randSFEOfBCBitOTCallSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR ℕ where
  adversary := (randSFEOfBCBitOTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Source profile for the target with an execution cap (`#10521`): environments need a
polynomially bounded request cost and no bound on calls. -/
@[expose] noncomputable def randSFEOfBCBitOTExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR :=
  { randSFEOfBCBitOTSource n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- `randSFEOfBCBitOTCallSource` restricted to the tests of `randSFEOfBCBitOTExecCutSource`
(`#10521`). -/
@[expose] def randSFEOfBCBitOTExecCutCallSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR ℕ where
  adversary := (randSFEOfBCBitOTExecCutSource n ctl).Eligible ctl
  tester κ q A Cset Z draw :=
    (randSFEOfBCBitOTExecCutSource n ctl).Tests (sfeFamilyPartyPort n) ctl A Cset Z ∧
      (randSFEOfBCBitOTCallSource n ctl).tester κ q A Cset Z draw

/-- `dummyAdversary` is eligible in `randSFEOfBCBitOTSource`, and definitionally in
`randSFEOfBCBitOTExecCutSource`. -/
theorem randSFEOfBCBitOTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (randSFEOfBCBitOTSource n (randSFEOfBCBitOTRealNetPort n)).Eligible
      (randSFEOfBCBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Statistical bounds and exact cases -/

section Pointwise

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))

variable {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)

/-- Intermediate step toward `#1212` (for the synchronous-barrier protocol of the module docstring):
an adversary and environment that make `q` external calls in total distinguish
`randSFEProtocolOfBCBitOT` from `fsfeRandCircuitFamily` with advantage at most
`randSFEOfBCBitOTErr`. This holds for every corruption set, number of parties, and circuit family,
and for unbounded adversaries and environments. -/
theorem advantage_randSFEOfBCBitOT_compSim_le (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z ≤
      randSFEOfBCBitOTErr n wIn wRand wOut C κ q :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le n _ wOut _ Cset _ κ q z
      (isExtQueryBounded_absorbHybrid_randSFEHybrid n wRand Cset hq)

/-- If the corruption set is downward closed, the bound of `advantage_randSFEOfBCBitOT_compSim_le`
holds without the term that depends on the number of calls, and without a bound on calls. -/
theorem advantage_randSFEOfBCBitOT_compSim_le_of_exact {Cset : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_exact n _ wOut _ hdown _ κ z

/-- Without corrupted parties only the `pairCount n` committed-AND soundness terms remain, for every
adversary and environment. Exact simulation is not claimed for `n ≥ 2`. -/
theorem advantage_randSFEOfBCBitOT_compSim_le_of_empty
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) ∅ Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  advantage_randSFECompose_compSim_le C _ _ A ∅ Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_empty_or_univ n _ wOut _ (.inl rfl)
      _ κ z

/-- If every party is corrupted, the simulation is exact for every `n`, adversary, and environment,
because `randSFESimOfBCBitOT` runs the protocol locally. -/
theorem eval_exec_randSFEOfBCBitOT_eq_of_univ
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Finset.univ Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Finset.univ Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Finset.univ Z κ z fun h => absurd rfl h

variable {n} in
/-- With at most one party, the simulation is exact for every corruption set, adversary, and
environment. -/
theorem eval_exec_randSFEOfBCBitOT_eq_of_le_one (hn : n ≤ 1) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Cset Z κ z fun _ =>
    eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_dummy_eq_of_le_one hn _ wOut _ Cset _ κ z

end Pointwise

/-- `randSFEOfBCBitOTErr` is negligible for every polynomially bounded number of calls whenever the
compiled circuit-family capacity is polynomially bounded (all `n`, including `0`; no uniformity
assumed). -/
theorem negligible_randSFEOfBCBitOTErr {n : ℕ} {wIn wRand wOut q : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)))
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => randSFEOfBCBitOTErr n wIn wRand wOut C κ (q κ)) :=
  negligible_authGMWOfBCBitOTErr n hcap
    (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls n _ hcap hq)

section Efficient

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR}

include hwIn hwRand hC

/-! ### Strict-PPT certificates -/

/-- `randSFEProtocolOfBCBitOT` is uniform strict PPT. -/
theorem randSFEProtocolOfBCBitOT_isPPT :
    (randSFEProtocolOfBCBitOT n wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfBCBitOTNetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand (maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT n _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfBCBitOT` is uniform strict PPT. -/
theorem randSFESimOfBCBitOT_isPPT :
    (randSFESimOfBCBitOT n wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfBCBitOTRealNetPort n) :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))
    (maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-! ### Emulation into the target without an execution cap -/

/-- Intermediate synchronous-barrier step toward `#1212` (uncapped target, `#10521`):
`randSFESimOfBCBitOT` simulates every eligible adversary with error `randSFEOfBCBitOTErr` for `q`
external calls. -/
theorem randSFEOfBCBitOT_concreteWitness_of_syncBarrier
    (hA : (randSFEOfBCBitOTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFEOfBCBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A)
      (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) where
  eligible := ⟨hA.2.isPPT_compSim (randSFESimOfBCBitOT_isPPT C hwIn hwRand hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hdown => (advantage_randSFEOfBCBitOT_compSim_le_of_exact n wIn wRand wOut C A hdown Z κ
        z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_randSFEOfBCBitOT_compSim_le n wIn wRand wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier step toward `#1212` (uncapped target, `#10521`; not
interactive Turing machine UC): call-indexed emulation of `fsfeRandCircuitFamily` over explicit
broadcast and bit OT, with one error function for all eligible adversaries. -/
theorem randSFEOfBCBitOT_concreteEmulates_of_syncBarrier :
    Computational.ConcreteEmulates (randSFEOfBCBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) :=
  fun _ hA => ⟨_, randSFEOfBCBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA⟩

/-- Intermediate synchronous-barrier step toward `#1212` (uncapped target, `#10521`; not
interactive Turing machine UC): `randSFEProtocolOfBCBitOT` emulates uniform randomized
circuit-family SFE with abort over local explicit broadcast and local bit OT, for every static
corruption set. -/
theorem randSFEOfBCBitOT_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfBCBitOTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := by
  intro A hA
  have w := randSFEOfBCBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  have hneg {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :=
    negligible_randSFEOfBCBitOTErr C (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq
  refine ⟨_, w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hdown | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (hneg (.const 0)) fun κ => w.bound κ 0 Cset Z draw (.inl hdown)
  · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-! ### Emulation into the target with an execution cap, and closed output laws -/

/-- `randSFEOfBCBitOT_concreteWitness_of_syncBarrier` into the target with an execution cap
(`#10521`), for environments with polynomially bounded request cost. -/
theorem randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier
    (hA : (randSFEOfBCBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFEOfBCBitOTExecCutCallSource n ctl)
      (randSFEExecCutCallTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A)
      (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) :=
  have w := randSFEOfBCBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  { eligible := w.eligible
    carry := fun _ _ Cset _ _ ⟨⟨hZ, hcost⟩, _⟩ => ⟨hZ, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded w.eligible.1 Cset hcost⟩
    bound := fun κ q Cset Z draw h => w.bound κ q Cset Z draw h.2 }

/-- `randSFEOfBCBitOT_concreteEmulates_of_syncBarrier` into the target with an execution cap
(`#10521`), for environments with polynomially bounded request cost. -/
theorem randSFEOfBCBitOT_execCut_concreteEmulates_of_syncBarrier :
    Computational.ConcreteEmulates (randSFEOfBCBitOTExecCutCallSource n ctl)
      (randSFEExecCutCallTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) :=
  fun _ hA => ⟨_, randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hC hA⟩

/-- Intermediate synchronous-barrier step toward `#1212` (environments with `HasPolyRequestCost` and
no bound on calls; not interactive Turing machine UC): `randSFEProtocolOfBCBitOT` emulates
`fsfeRandCircuitFamily` into the target with an execution cap (`#10521`), for every static
corruption set. -/
theorem randSFEOfBCBitOT_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfBCBitOTExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := by
  intro A hA
  have w := randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  refine ⟨_, w.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded w.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) (randSFEOfBCBitOTRealNetPort n)
      ctl hA.2.requestCostBounded Cset Z hZ.2) hdraw
  exact negligible_of_le (negligible_randSFEOfBCBitOTErr C
      (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq) fun κ =>
    w.bound κ (q κ) Cset Z draw ⟨hZ, .inr (hcalls κ)⟩

variable (hA : A.IsPPT (randSFEOfBCBitOTRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (randSFEOfBCBitOTRealNetPort n) ctl A)
  (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}

include hA hcostA

/-- Execution cap of `randSFEProtocolOfBCBitOT`, for every strict-PPT adversary and environment with
polynomially bounded request cost. The adversary need not be steady. -/
theorem execCap_randSFEProtocolOfBCBitOT_of_cost
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfBCBitOTNetPort n) ctl
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfBCBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- The output of the untruncated real execution over explicit broadcast and bit OT is a uniform
strict-PPT function of `(1^κ, z)`. The adversary need not be steady. -/
theorem isPPT_real_exec_randSFEOfBCBitOT_of_cost
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfBCBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- The output of the untruncated ideal execution with `compSim (randSFESimOfBCBitOT …) A` is a
uniform strict-PPT function of `(1^κ, z)`. The adversary is absorbed into the environment and need
not be steady. -/
theorem isPPT_ideal_exec_randSFEOfBCBitOT_of_cost
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFESimOfBCBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end Efficient

end Cslib.Crypto.Protocols.UC
