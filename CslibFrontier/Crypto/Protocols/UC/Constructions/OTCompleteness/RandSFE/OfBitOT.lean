/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Circuit-Family SFE over Ideal Bit OT

Composes the coin-sharing protocol `randSFEHybrid` with the malicious GMW protocol
`maliciousGMWCircuitFamilyProtocolOfBitOT` for the circuit family `xorRandCircuit`. The result
emulates `fsfeRandCircuitFamily`, uniform randomized Boolean circuit-family SFE with abort, with
local ideal bit OT `fot Bool` as its only ideal subroutine.

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285` and `#10521`), neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`; `#1212`, `#5285`,
`#5293`, and `#10521` remain open. The suffix `_of_syncBarrier` marks the stand-ins inherited from
`maliciousGMWCircuitFamilyProtocolOfBitOT`, which are documented in its module:

* Synchronous barriers and broadcast are not realized by a subroutine. The protocol contains
  monolithic barrier and abort activations, branches on the corruption set, and publishes messages
  on an implicit non-equivocating authenticated broadcast; point-to-point channels are authenticated
  inline.
* The number `n` of parties is a fixed constant, there is one session, corruption is static, and the
  model is the pull-based uniform strict-PPT word-port model of this library. No equivalence with
  interactive Turing machine UC [Canetti2020] is claimed.
* The bit-OT functionality is local, not global, and is used in nested dynamic sessions in both
  directions for each unordered pair (no OT reversal).
* Source profiles require `SteadyAdversaryAdmissible` (`#5293`); the pointwise bounds hold for all
  adversaries and `n` (including `0`), and the execution cap and closed output laws need only strict
  PPT and `AdversaryRequestCostBounded`. `HasPolyRequestCost` bounds requests over all reply
  sequences (`#10521`), and `Computational.Close` quantifies over uniform strict-PPT samplers.
* Ports, protocol, simulator, error, and profiles are `noncomputable`, inherited from
  `maliciousGMWCircuitFamilyProtocolOfBitOT` and `ℝ≥0`, while strict-PPT certificates give explicit
  polynomial-time machines and codecs.

## Error and calls

The coin-sharing step is exact, so the error is that of the deterministic protocol. A party
activation of `randSFEHybrid` makes at most two calls, one for its coins and one to the subroutine,
so an environment and adversary making `q` calls in total become `ucAbsorbBound q 2` calls
(`randSFEOfBitOTErr`). If the corruption set is downward closed, the error does not depend on the
number of calls. If every party is corrupted, the simulator runs the real protocol and the error is
`0`; the stated bounds hold there too.

As for the deterministic protocol, the profile with an execution cap drops the call bound: a
polynomial bound on the request cost of the environment (`HasPolyRequestCost`) bounds its calls on
the support of every strict-PPT sampler of auxiliary inputs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RandSFEOfBitOTNetQ`, `Cslib.Crypto.Protocols.UC.RandSFEOfBitOTNetR`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOTNetPort`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOTRealNetPort`: network types and word ports.
* `Cslib.Crypto.Protocols.UC.randSFEProtocolOfBitOT`, `Cslib.Crypto.Protocols.UC.randSFESimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOTErr`: protocol, simulator, and error.
* `Cslib.Crypto.Protocols.UC.randSFEOfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOTCallSource`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOTExecCutSource`: asymptotic, call-indexed, and
  request-cost-bounded UC source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.randSFEProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.randSFESimOfBitOT_isPPT`: strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.advantage_randSFEOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_randSFEOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.negligible_randSFEOfBitOTErr`: advantage bounds.
* `Cslib.Crypto.Protocols.UC.randSFEOfBitOT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOT_emulatesOn_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOT_execCut_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOT_emulatesOn_execCut_of_syncBarrier`: emulation.
* `Cslib.Crypto.Protocols.UC.execCap_randSFEProtocolOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_randSFEOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_randSFEOfBitOT_of_cost`: execution cap and
  strict-PPT output laws of the untruncated executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: composition and
  emulation, as context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares; Sections 7.5.3–7.5.4: malicious security by the zero-knowledge compiler, which the
  underlying protocol replaces by committed authenticated shares.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Raw network queries of `randSFEProtocolOfBitOT`. -/
abbrev RandSFEOfBitOTNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ n)

/-- Raw network replies of `randSFEProtocolOfBitOT`. -/
abbrev RandSFEOfBitOTNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)

/-- Word port of the raw network of `randSFEProtocolOfBitOT`. -/
noncomputable abbrev randSFEOfBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfBitOTRealNetPort n)

/-- Word port of the network of `randSFEProtocolOfBitOT` behind the corruption router. -/
noncomputable abbrev randSFEOfBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfBitOTNetPort n)

/-- Library construction (no cited definition): the coin-sharing protocol over malicious GMW for
`xorRandCircuit`, whose only ideal subroutine is local bit OT. It inherits the synchronous-barrier
and implicit-broadcast stand-ins of `maliciousGMWCircuitFamilyProtocolOfBitOT` (`#1212`). -/
@[expose] noncomputable def randSFEProtocolOfBitOT (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfBitOT n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Library construction (no cited definition): the simulator of `randSFEProtocolOfBitOT`. If some
party is honest it layers the coin-sharing simulator over that of malicious GMW, and otherwise it
runs the protocol locally. -/
@[expose] noncomputable def randSFESimOfBitOT (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocolOfBitOT n wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))))

/-- Statistical error of `randSFEProtocolOfBitOT` when `q` calls enter the composition: the error
of the deterministic protocol at the call count of the absorbed coin-sharing protocol. -/
@[expose] noncomputable def randSFEOfBitOTErr (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ q : ℕ) : ℝ≥0 :=
  maliciousGMWCircuitFamilyOfBitOTErr n (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit n wIn wRand wOut C) κ (ucAbsorbBound q 2)

/-- Asymptotic source profile of `randSFEProtocolOfBitOT`: `SteadyAdversaryAdmissible`
adversaries (`#5293`), and a polynomial bound on the total number of calls unless the corruption set
is downward closed (`#10521`). -/
@[expose] noncomputable def randSFEOfBitOTSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR where
  network := randSFEOfBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFEOfBitOTRealNetPort n) ctl
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ

/-- `randSFEOfBitOTSource` indexed by the number of calls. -/
@[expose] noncomputable def randSFEOfBitOTCallSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR ℕ where
  adversary := (randSFEOfBitOTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Source profile for the target with an execution cap (`#10521`): environments need a
polynomially bounded request cost and no bound on calls. -/
@[expose] noncomputable def randSFEOfBitOTExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR :=
  { randSFEOfBitOTSource n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-! ### Statistical advantage bounds -/

/-- If some party is honest, the advantage of `Z` against the composed protocol is the advantage
against malicious GMW of `Z` running the coin-sharing protocol. -/
private theorem advantage_dummy_eq_absorbHybrid (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {Cset : Finset (Fin n)} (hCset : Cset ≠ Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n))) (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) (randSFESimOfBitOT n wIn wRand wOut C) Cset Z κ z =
      advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C))
        (fsfeCircuitFamily n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C)).toProtocol
        (dummyAdversary n _ _)
        (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C))
        Cset (absorbHybrid Cset (randSFEHybrid n wRand) Z) κ z := by
  rw [← advantage_compose, advantage, advantage, randSFESimOfBitOT,
    exec_fullCorruptionSim_of_ne _ _ _ hCset, exec_compSim,
    ← eval_exec_randSFEHonestSim_eq n wIn wRand wOut C hCset, ← exec_eq_exec_dummy]
  rfl

/-- If every party is corrupted, the simulation is exact. -/
private theorem advantage_dummy_univ (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n))) (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) (randSFESimOfBitOT n wIn wRand wOut C) Finset.univ Z κ z = 0 := by
  rw [advantage, randSFESimOfBitOT, eval_exec_fullCorruptionSim_univ]
  exact Game.advantage_self _

/-- An activation of the coin-sharing protocol makes at most two calls: its coins and the
subroutine. -/
private theorem isBounded_randSFEHybrid (n : ℕ) (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFEHybrid n wRand κ Cset).IsBounded 2 := by
  have h (q : (Fin n × SFEInput (List Bool)) ⊕ Unit) (s : PUnit) :
      OracleComp.IsQueryBounded (((randSFEHybrid n wRand κ Cset).handle q).run s) 2 := by
    rcases q with ⟨i, x | _⟩ | ⟨⟩
    · have hsub (r : List Bool) : OracleComp.IsQueryBounded (ProbOracleComp.query
          (spec := partySpec n (SFEInput (List Bool)) (SFEOutput (List Bool)))
          (i, .input (x ++ r))) 1 := .query _
      dsimp only [randSFEHybrid]
      rw [StateT.run_lift]
      exact ((Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded _)).bind
        hsub).bind fun _ => .pure _ 0
    · dsimp only [randSFEHybrid]
      rw [StateT.run_lift]
      exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ _
  exact ⟨.pure _ _, h⟩

/-- Intermediate step toward `#1212` (for the synchronous-barrier and implicit-broadcast protocol of
the module docstring): an adversary and environment that make `q` calls in total distinguish
`randSFEProtocolOfBitOT` from `fsfeRandCircuitFamily` with advantage at most `randSFEOfBitOTErr`.
This holds for every corruption set, number of parties, and circuit family. -/
theorem advantage_randSFEOfBitOT_compSim_le (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (randSFEProtocolOfBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ z ≤
      randSFEOfBitOTErr n wIn wRand wOut C κ q := by
  rw [advantage_compSim]
  by_cases hCset : Cset = Finset.univ
  · subst hCset
    exact (advantage_dummy_univ ..).trans_le zero_le
  · rw [advantage_dummy_eq_absorbHybrid n wIn wRand wOut C hCset]
    exact advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le n _ wOut _ Cset _ κ _ z
      (Machine.isQueryBounded_link (isBounded_routeCorrupt Cset
        (isBounded_hybridWrap (isBounded_randSFEHybrid n wRand κ Cset))) hq)

/-- If the corruption set is downward closed, the bound of `advantage_randSFEOfBitOT_compSim_le`
holds without the term that depends on the number of calls, and without a bound on calls (still
for the synchronous-barrier and implicit-broadcast protocol inherited from
`maliciousGMWCircuitFamilyProtocolOfBitOT`). -/
theorem advantage_randSFEOfBitOT_compSim_le_of_exact (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR) {Cset : Finset (Fin n)}
    (hexact : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ := by
  rw [advantage_compSim]
  by_cases hCset : Cset = Finset.univ
  · subst hCset
    exact (advantage_dummy_univ ..).trans_le zero_le
  · rw [advantage_dummy_eq_absorbHybrid n wIn wRand wOut C hCset]
    exact advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le_of_exact n _ wOut _ hexact _ κ z

section Efficient

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

private theorem computable_augWidth (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    ComputableInPolyTime (fun κ => wIn κ + wRand κ) encUnary encUnary := by
  realize_ppt

include hwIn hwRand hC

/-- `randSFEProtocolOfBitOT` is uniform strict PPT. -/
theorem randSFEProtocolOfBitOT_isPPT :
    (randSFEProtocolOfBitOT n wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfBitOTNetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand (maliciousGMWCircuitFamilyProtocolOfBitOT_isPPT n _
    (computable_augWidth hwIn hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfBitOT` is uniform strict PPT. -/
theorem randSFESimOfBitOT_isPPT :
    (randSFESimOfBitOT n wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfBitOTRealNetPort n) :=
  have hinner := (maliciousGMWCircuitFamilySimOfBitOT_isPPT n _ (computable_augWidth hwIn hwRand)
    (computableInPolyTime_xorRandCircuit n hwIn hwRand hC)).hybridSim (sfeFamilyPartyPort n)
    (WordPort.ofDecoder Decoder.unit Decoder.unit)
  have hsim : (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)))).IsPPT (sfeFamilyIdealNetPort n)
        (randSFEOfBitOTRealNetPort n) :=
    Machine.IsPPTFamily.comp_of_replyBounded_subsingleton hinner
      (randSFEHonestSim_isPPT n hwIn hwRand) (randSFEHonestSim_isReplyBounded n wIn wRand)
      fun _ _ => inferInstanceAs (Subsingleton PUnit)
  hsim.fullCorruptionSim (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfBitOT_isPPT C hwIn hwRand hC)

omit [NeZero n] hwIn hwRand hC in
/-- `randSFEOfBitOTErr` is negligible for every polynomially bounded number of calls whenever the
compiled circuit-family capacity is polynomially bounded (all `n`, including `0`; no uniformity
assumed). -/
theorem negligible_randSFEOfBitOTErr
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)))
    {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    Negligible (fun κ => randSFEOfBitOTErr n wIn wRand wOut C κ (q κ)) := by
  refine negligible_maliciousGMWCircuitFamilyOfBitOTErr n _ hcap ?_
  unfold ucAbsorbBound
  fun_prop

omit [NeZero n] in
private theorem polynomiallyBounded_randSFECap :
    PolynomiallyBounded (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)) :=
  polynomiallyBounded_gmwCircuitFamilyCap n (computable_augWidth hwIn hwRand)
    (computableInPolyTime_xorRandCircuit n hwIn hwRand hC)

/-- Intermediate synchronous-barrier and implicit-broadcast step toward `#1212` (uncapped target,
`#10521`): `randSFESimOfBitOT` simulates every eligible adversary with error `randSFEOfBitOTErr` for
`q` calls. -/
theorem randSFEOfBitOT_concreteWitness_of_syncBarrier
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR}
    (hA : (randSFEOfBitOTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFEOfBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (randSFEProtocolOfBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfBitOT n wIn wRand wOut C) A)
      (fun _ q => q) (randSFEOfBitOTErr n wIn wRand wOut C) where
  eligible := ⟨hA.2.isPPT_compSim (randSFESimOfBitOT_isPPT C hwIn hwRand hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hexact => (advantage_randSFEOfBitOT_compSim_le_of_exact n wIn wRand wOut C A hexact Z
        κ z).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
      fun hq => advantage_randSFEOfBitOT_compSim_le n wIn wRand wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier and implicit-broadcast step toward `#1212` (uncapped target,
`#10521`; not interactive Turing machine UC): `randSFEProtocolOfBitOT` emulates uniform randomized
circuit-family SFE with abort over local ideal bit OT alone. -/
theorem randSFEOfBitOT_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfBitOTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (randSFEProtocolOfBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := by
  intro A hA
  have w := randSFEOfBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  have hneg {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :=
    negligible_randSFEOfBitOTErr C (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq
  refine ⟨_, w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hexact | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (hneg (.const 0)) fun κ => w.bound κ 0 Cset Z draw (.inl hexact)
  · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-- Execution cap of `randSFEProtocolOfBitOT`, for every strict-PPT adversary and environment with
polynomially bounded request cost. -/
theorem execCap_randSFEProtocolOfBitOT_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfBitOTNetPort n) ctl
      (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- Closeness without a bound on calls: request cost bounds the calls on the support of the
auxiliary inputs, and fixing the private coins gives an environment with that call bound. -/
private theorem close_randSFEOfBitOT_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded (randSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.Close (exec (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z)
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z) := by
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) (randSFEOfBitOTRealNetPort n)
      ctl hcostA Cset Z hcostZ) hdraw
  refine negligible_of_le (negligible_randSFEOfBitOTErr C
    (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  rw [show Game.advantage _ _ = advantage _ _ A _ Cset Z κ z from rfl, advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ :=
    exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ (hcalls κ z hz)
  have h := advantage_randSFEOfBitOT_compSim_le n wIn wRand wOut C (dummyAdversary n _ _) Cset
    (fun _ _ => prog) κ (q κ) z (by rwa [absorbAdversary_dummy])
  rw [advantage_compSim, absorbAdversary_dummy] at h
  exact hle.trans h

/-- Intermediate synchronous-barrier and implicit-broadcast step toward `#1212` (environments with
`HasPolyRequestCost` and no bound on calls; not interactive Turing machine UC): designated
execution-cut witness pairing every eligible adversary `A` with
`compSim (randSFESimOfBitOT …) A` (`#10521`). -/
theorem randSFEOfBitOT_execCut_witness_of_syncBarrier
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR}
    (hA : (randSFEOfBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl (randSFEOfBitOTExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) :=
  have hS := hA.2.isPPT_compSim (randSFESimOfBitOT_isPPT C hwIn hwRand hC)
  ⟨⟨hS, trivial⟩,
    fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hS Cset hZ.2⟩,
    fun Cset _ hZ => close_randSFEOfBitOT_of_cost C hwIn hwRand hC hA.2.requestCostBounded Cset
      hZ.2⟩

/-- Intermediate synchronous-barrier and implicit-broadcast step toward `#1212` (environments with
`HasPolyRequestCost` and no bound on calls; not interactive Turing machine UC):
`randSFEProtocolOfBitOT` emulates `fsfeRandCircuitFamily` into the target with an execution cap
(`#10521`). -/
theorem randSFEOfBitOT_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfBitOTExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := fun _ hA =>
  ⟨_, randSFEOfBitOT_execCut_witness_of_syncBarrier C hwIn hwRand hC hA⟩

/-- The output of the untruncated real execution over bit OT is a uniform strict-PPT function of
`(1^κ, z)`. -/
theorem isPPT_real_exec_randSFEOfBitOT_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- The output of the untruncated ideal execution with `compSim (randSFESimOfBitOT …) A` is a
uniform strict-PPT function of `(1^κ, z)`. The adversary is absorbed into the environment and need
not be steady. -/
theorem isPPT_ideal_exec_randSFEOfBitOT_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ z) := by
  have hS := randSFESimOfBitOT_isPPT C hwIn hwRand hC
  have hcaps := execCap_fsfeRandCircuitFamily_of_cost C
    (computable_wOut_of_code n hC).polynomiallyBounded hS Cset
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) (randSFEOfBitOTRealNetPort n)
      ctl hcostA Cset Z hcostZ)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeRandCircuitFamily_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hwIn) hwRand
      hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2

end Efficient

end Cslib.Crypto.Protocols.UC
