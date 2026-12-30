/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfMultiParty
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Party Randomized Polynomial-Time SFE over Malicious GMW Hybrids

Original library step toward `#1212` and `#5285` (supporting `#5293`, `#10521`, and `#11047`; not a
registered textbook endpoint). Lifts all three multi-party randomized circuit-family SFE protocols
of `RandSFE.OfMultiParty` to the circuit-free ideal functionality
`fsfeRandPolyTime n wIn wRand wOut F` for every fixed `n ≥ 1`. The function `F` is compiled once by
`exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime`, and execution caps and witnesses are
transported by `execCap_fsfeRandPolyTime_of_eval` and
`witness_fsfeRandCircuitFamily_fsfeRandPolyTime` from `RandSFE.PolyTime`:

* `randSFEProtocolOfBC`, over local explicit broadcast `fMultiBCWord`, multi-party commitment
  `fMultiHComWord`, and pairwise `fHComMulWord`;
* `randSFEProtocolOfHCom2`, over local pairwise `fHCom2Word` and `fHComMulWord`;
* `randSFEProtocolOfHCom2OT`, over local pairwise `fHCom2Word` and local bit OT `fot Bool`.

When `wRand κ = 0` for all `κ`, each endpoint composes with
`witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero` to reach deterministic
`fsfePolyTime n wIn wOut F` in `Computational.Profile.execCut` (checked at the end of this file).

## Model boundary

Every result is an intermediate step toward `#1212`, with no computational hardness assumptions;
neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor equivalence with
interactive Turing machine UC [Canetti2020] is claimed. The circuit family `C` is chosen from `F`
and the widths alone, before the control port, adversary, corruption set, environment, and
auxiliary-input sampler.

* **Synchronous barriers and broadcast (`#1212`).** Theorems carrying `_of_syncBarrier` inherit from
  `RandSFE.OfMultiParty` the synchronous cross-party `AuthGMWNetQ.finalizeWire` activation and
  `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, plus synchronous `MultiHComNetQ.abort` in the two
  pairwise-commitment protocols. `randSFEProtocolOfBC` sends broadcasts through slot-`0`
  `fMultiBCWord`; `randSFEProtocolOfHCom2` and `randSFEProtocolOfHCom2OT` keep implicit
  authenticated broadcast transcripts (`AuthGMWWordState.HybridState.pub` and
  `MultiHComHybridWordState.pub`), and the latter also inline authenticated channels. All ideal
  subroutines are local (non-global).
* **Uniform-tape one-shot functions, constant party count (`#1212`, `#5285`).** `F` is a
  deterministic polynomial-time function of `(1^κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` for a single uniform tape `r`
  of polynomial length `wRand κ`; reactive functionalities and non-dyadic distributions are not
  treated. The party count `n` is a constant, not a function of `κ`, with one session, static
  corruption, and pull-based binary word ports.
* **Adversaries, environments, and targets (`#5293`, `#10521`, `#11047`).** Emulation and concrete
  witnesses require strict-PPT `SteadyAdversaryAdmissible` adversaries (at `Finset.univ`, each
  simulator runs the real protocol locally). Pointwise advantage bounds hold for arbitrary (possibly
  unbounded) adversaries and environments, and the closed untruncated strict-PPT output laws need
  only strict PPT and `AdversaryRequestCostBounded`. `Computational.Profile.execCut` profiles
  require `HasPolyRequestCost` of the environment, a bound over all reply sequences. The uncapped
  profile of `randSFEProtocolOfHCom2OT` instead requires a polynomial call bound after absorbing the
  adversary unless the corruption set is downward closed.
  `Computational.ConcreteProfile.ofRuntime` bounds only the environment and sampler, with reply-cap
  floor `0`, and `Computational.Close` quantifies over uniform strict-PPT samplers.
* **Computability.** `fsfeRandPolyTime`, `randSFEProtocolOfBC`, `randSFESimOfBC`,
  `randSFEProtocolOfHCom2`, and `randSFESimOfHCom2` are computable; `randSFEProtocolOfHCom2OT`,
  `randSFESimOfHCom2OT`, network ports, error schedules, and profiles are `noncomputable`.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  randomized polynomial-time SFE over explicit broadcast.
* `Cslib.Crypto.Protocols.UC.exists_randSFEOfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  randomized polynomial-time SFE over pairwise commitments and committed multiplication.
* `Cslib.Crypto.Protocols.UC.exists_randSFEOfHCom2OT_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  randomized polynomial-time SFE over pairwise commitments and bit OT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: context for the
  UC execution, composition, and emulation model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares reducing randomized to deterministic functionalities.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

-- Moves a concrete witness to `fsfeRandPolyTime` while tightening both profiles.
private theorem concreteWitness_retarget {n : ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {NQ NR AdvQ AdvR : Type} {Res : Type*}
    {p p' : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NQ NR AdvQ AdvR Res}
    {t t' : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR Res}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR} {ε : ℕ → Res → ℝ≥0}
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (w : Computational.ConcreteWitness p t π (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A S (fun _ r => r) ε)
    (hS : t'.adversary S)
    (hp : ∀ κ r Cset Z draw, p'.tester κ r A Cset Z draw → p.tester κ r A Cset Z draw)
    (ht : ∀ κ r Cset Z draw, p'.tester κ r A Cset Z draw → t'.tester κ r S Cset Z draw) :
    Computational.ConcreteWitness p' t' π (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      A S (fun _ r => r) ε :=
  ⟨hS, ht, fun κ r Cset Z draw h => by
    simpa only [Computational.sampled, eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ)]
      using w.bound κ r Cset Z draw (hp κ r Cset Z draw h)⟩

/-- **Intermediate multi-party step toward `#1212` and `#5285` over explicit broadcast**
`fMultiBCWord`, `fMultiHComWord`, and pairwise `fHComMulWord`, under the module's model boundary
(`_of_syncBarrier` stand-ins inherited from `RandSFE.OfMultiParty`; static corruption, constant
`n ≥ 1`, one session, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost`
environments `#10521`, reply-cap floor `0` `#11047`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every polynomial-time `F` with unary-computable input, tape, and output widths there is a
uniform De Morgan circuit family `C` computing the padded bits of `F` such that
`randSFEProtocolOfBC n wIn wRand wOut C`:

1. is uniform strict PPT with negligible error `authGMWWordErr` at the compiled wire capacity;
2. satisfies the `Cset`-dependent advantage bound against `fsfeRandPolyTime n wIn wRand wOut F` for
   arbitrary (possibly unbounded) adversaries and environments, which is `0` at `∅` and
   `Finset.univ`;
3. is simulated directly against `dummyAdversary` by `randSFESimOfBC n wIn wRand wOut C` into
   `Computational.Profile.execCut` of `fsfeRandPolyTime n wIn wRand wOut F`;
4. emulates `fsfeRandPolyTime n wIn wRand wOut F` over every control port and static corruption set
   in both the uncapped and `Computational.Profile.execCut` profiles, with the designated simulator
   and `Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` bounds into both; and
5. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary (no steadiness required) and strict-PPT
   `HasPolyRequestCost` environment. -/
theorem exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfBC n wIn wRand wOut C
      let D := randSFESimOfBC n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfBCRealNetPort n
      let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      let err := authGMWWordErr n cap
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfBCNetPort n) ∧
      Negligible err ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) AdvQ AdvR)
        (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        advantage π ideal A (compSim D A) Cset Z κ z ≤ (cap κ : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net (randSFEOfBCExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfBCExecCutSource n ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfBCSource n ctl) (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (randSFEOfBCRuntimeSource n ctl)
            (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
            π ideal A (compSim D A) (fun _ b => b) (fun κ _ => err κ) ∧
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b) (fun κ _ => err κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hdw := randSFEOfBC_execCut_dummy_witness_of_syncBarrier C hwIn hwRand hcode
  refine ⟨C, hcode, hC, randSFEProtocolOfBC_isPPT C hwIn hwRand hcode,
    negligible_authGMWWordErr n hcap,
    fun A Cset Z κ z => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFEOfBC_compSim_le n wIn wRand wOut C A Cset Z κ z,
    hdw.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hdw.eligible), fun ctl => ?_⟩
  have hwit (A) (hA : (randSFEOfBCExecCutSource n ctl).Eligible ctl A) :=
    let w := randSFEOfBC_execCut_witness_of_syncBarrier C hwIn hwRand hcode hA
    w.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC w.eligible)
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFEOfBC_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    fun A hA => ⟨_, hwit A hA⟩, fun A hA => ?_,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFEOfBC_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFEOfBC_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr
          (hexec _ Cset Z)⟩⟩
  have cw := randSFEOfBC_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA
  exact ⟨hwit A hA,
    concreteWitness_retarget hC cw cw.eligible (fun _ _ _ _ _ h => h) cw.carry,
    concreteWitness_retarget hC cw (hwit A hA).eligible (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
      fun _ _ Cset _ _ h => ⟨execCap_fsfeRandPolyTime_of_eval hC
        (execCap_fsfeRandCircuitFamily_of_cost C hwOut.polynomiallyBounded cw.eligible.1 Cset h.1),
        h.2⟩⟩

/-- **Intermediate multi-party step toward `#1212` and `#5285` over pairwise `fHCom2Word` and
`fHComMulWord`** with implicit authenticated broadcast, under the module's model boundary
(`_of_syncBarrier` stand-ins inherited from `RandSFE.OfMultiParty`; static corruption, constant
`n ≥ 1`, one session, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost`
environments `#10521`, reply-cap floor `0` `#11047`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

Same guarantees as `exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier` for
`randSFEProtocolOfHCom2` and `randSFESimOfHCom2`, with negligible error
`maliciousGMWCircuitFamilyOfHCom2Err`. The pointwise bound gains the `Cset`-independent opening term
`n * authGMWMultiCap n cap κ / 2 ^ (κ + 1)` for eliminating `fMultiHComWord`. -/
theorem exists_randSFEOfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfHCom2 n wIn wRand wOut C
      let D := randSFESimOfHCom2 n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfHCom2RealNetPort n
      let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      let err := maliciousGMWCircuitFamilyOfHCom2Err n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfHCom2NetPort n) ∧
      Negligible err ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR)
        (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        advantage π ideal A (compSim D A) Cset Z κ z ≤
          ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) + (cap κ : ℝ≥0) *
            ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net (randSFEOfHCom2ExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfHCom2ExecCutSource n ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfHCom2Source n ctl) (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (randSFEOfHCom2RuntimeSource n ctl)
            (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
            π ideal A (compSim D A) (fun _ b => b) (fun κ _ => err κ) ∧
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b) (fun κ _ => err κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hdw := randSFEOfHCom2_execCut_dummy_witness_of_syncBarrier C hwIn hwRand hcode
  refine ⟨C, hcode, hC, randSFEProtocolOfHCom2_isPPT C hwIn hwRand hcode,
    negligible_maliciousGMWCircuitFamilyOfHCom2Err n _ hcap,
    fun A Cset Z κ z => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFEOfHCom2_compSim_le n wIn wRand wOut C A Cset Z κ z,
    hdw.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hdw.eligible), fun ctl => ?_⟩
  have hwit (A) (hA : (randSFEOfHCom2ExecCutSource n ctl).Eligible ctl A) :=
    let w := randSFEOfHCom2_execCut_witness_of_syncBarrier C hwIn hwRand hcode hA
    w.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC w.eligible)
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFEOfHCom2_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    fun A hA => ⟨_, hwit A hA⟩, fun A hA => ?_,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFEOfHCom2_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFEOfHCom2_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr
          (hexec _ Cset Z)⟩⟩
  have cw := randSFEOfHCom2_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA
  exact ⟨hwit A hA,
    concreteWitness_retarget hC cw cw.eligible (fun _ _ _ _ _ h => h) cw.carry,
    concreteWitness_retarget hC cw (hwit A hA).eligible (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
      fun _ _ Cset _ _ h => ⟨execCap_fsfeRandPolyTime_of_eval hC
        (execCap_fsfeRandCircuitFamily_of_cost C hwOut.polynomiallyBounded cw.eligible.1 Cset h.1),
        h.2⟩⟩

/-- **Intermediate multi-party step toward `#1212` and `#5285` over pairwise `fHCom2Word` and local
bit OT `fot Bool`** with implicit authenticated broadcast and inline authenticated channels, under
the module's model boundary (`_of_syncBarrier` stand-ins inherited from `RandSFE.OfMultiParty`;
static corruption, constant `n ≥ 1`, one session, `SteadyAdversaryAdmissible` adversaries `#5293`,
`HasPolyRequestCost` environments `#10521`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every polynomial-time `F` with unary-computable input, tape, and output widths there is a
uniform De Morgan circuit family `C` computing the padded bits of `F` such that
`randSFEProtocolOfHCom2OT n wIn wRand wOut C`:

1. is uniform strict PPT with negligible error `randSFEOfHCom2OTErr` at every polynomially bounded
   call schedule;
2. satisfies the call-indexed advantage bound, and the call-free bound `authGMWOfHCom2OTBaseErr` at
   every downward-closed corruption set, against `fsfeRandPolyTime n wIn wRand wOut F` for arbitrary
   (possibly unbounded) adversaries and environments;
3. is simulated directly against `dummyAdversary` by `randSFESimOfHCom2OT n wIn wRand wOut C` into
   `Computational.Profile.execCut` of `fsfeRandPolyTime n wIn wRand wOut F`;
4. emulates `fsfeRandPolyTime n wIn wRand wOut F` over every control port and static corruption set
   in both the uncapped and `Computational.Profile.execCut` profiles (the latter with no explicit
   call bound), with the designated simulator and call-indexed `Computational.ConcreteWitness`
   bounds into both `maliciousGMWCircuitFamilyCallTarget` and the execution-cut target; and
5. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary (no steadiness required) and strict-PPT
   `HasPolyRequestCost` environment. -/
theorem exists_randSFEOfHCom2OT_emulatesOn_fsfeRandPolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfHCom2OT n wIn wRand wOut C
      let D := randSFESimOfHCom2OT n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfHCom2OTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfHCom2OTNetPort n) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFEOfHCom2OTErr n wIn wRand wOut C κ (q κ)) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR)
        (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (∀ q, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
          advantage π ideal A (compSim D A) Cset Z κ z ≤
            randSFEOfHCom2OTErr n wIn wRand wOut C κ q) ∧
        ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
          advantage π ideal A (compSim D A) Cset Z κ z ≤
            authGMWOfHCom2OTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit n wIn wRand wOut C)) κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net (randSFEOfHCom2OTExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfHCom2OTExecCutSource n ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfHCom2OTSource n ctl) (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (randSFEOfHCom2OTCallSource n ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl)
            π ideal A (compSim D A) (fun _ q => q) (randSFEOfHCom2OTErr n wIn wRand wOut C) ∧
          Computational.ConcreteWitness
            { adversary := src.Eligible ctl
              tester := fun κ q A Cset Z draw => src.Tests (sfeFamilyPartyPort n) ctl A Cset Z ∧
                (randSFEOfHCom2OTCallSource n ctl).tester κ q A Cset Z draw }
            { adversary := tgt.Eligible ctl
              tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort n) ctl S Cset Z }
            π ideal A (compSim D A) (fun _ q => q) (randSFEOfHCom2OTErr n wIn wRand wOut C)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hdw := randSFEOfHCom2OT_execCut_dummy_witness_of_syncBarrier C hwIn hwRand hcode
  refine ⟨C, hcode, hC, randSFEProtocolOfHCom2OT_isPPT C hwIn hwRand hcode,
    fun _ hq => negligible_randSFEOfHCom2OTErr C hcap hq,
    fun A Cset Z κ z => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact ⟨fun q => advantage_randSFEOfHCom2OT_compSim_le n wIn wRand wOut C A Cset Z κ q z,
        fun h => advantage_randSFEOfHCom2OT_compSim_le_of_exact n wIn wRand wOut C A h Z κ z⟩,
    hdw.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hdw.eligible), fun ctl => ?_⟩
  have hwit (A) (hA : (randSFEOfHCom2OTExecCutSource n ctl).Eligible ctl A) :=
    let w := randSFEOfHCom2OT_execCut_witness_of_syncBarrier C hwIn hwRand hcode hA
    w.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC w.eligible)
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFEOfHCom2OT_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    fun A hA => ⟨_, hwit A hA⟩, fun A hA => ?_,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFEOfHCom2OT_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFEOfHCom2OT_of_cost
          C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩
  have cw := randSFEOfHCom2OT_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA
  exact ⟨hwit A hA,
    concreteWitness_retarget hC cw cw.eligible (fun _ _ _ _ _ h => h) cw.carry,
    concreteWitness_retarget hC cw (hwit A hA).eligible (fun _ _ _ _ _ h => h.2)
      fun _ _ Cset Z _ h => (hwit A hA).carry Cset Z h.1⟩

end Cslib.Crypto.Protocols.UC

end

/-! ### Checked non-vacuity, boundary, and echo-doubling witnesses -/

namespace Cslib.Crypto.Protocols.UC

section Witnesses

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

private abbrev w (κ : ℕ) : ℕ := κ + 1

private theorem hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt [w]

/-- Party `0`'s input XORed with the shared `(κ + 1)`-bit tape, delivered to all three parties. -/
private def maskedShare3 (p : ℕ × List Bool) : List Bool :=
  let y := List.zipWith Bool.xor (p.2.take (p.1 + 1)) (p.2.drop (3 * (p.1 + 1)))
  y ++ y ++ y

private theorem computable_maskedShare3 :
    ComputableInPolyTime maskedShare3 (encProd encUnary encBits) encBits := by
  unfold maskedShare3
  realize_ppt

-- 1. Growing-width randomized `maskedShare3` at `n = 3`: the output depends on both the input and
-- the tape, and the explicit-broadcast and bit-OT protocols reach the execution-cut target.
private example :
    let F (x r : Bool) := polyTimeSFEEval 3 1 (fun u => maskedShare3 (0, u ++ [r]))
      ![[x], [false], [false]] 2
    let ideal := (fsfeRandPolyTime 3 w w w maskedShare3).toProtocol
    let tgt {Q R} (ctl : WordPort Q R) := Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3)
      ctl ideal
    F false false ≠ F true false ∧ F false false ≠ F false true ∧
      (∃ C, let port := randSFEOfBCRealNetPort 3
        Witness (sfeFamilyPartyPort 3) port (randSFEOfBCExecCutSource 3 port) (tgt port)
          (randSFEProtocolOfBC 3 w w w C) ideal (dummyAdversary 3 _ _)
          (randSFESimOfBC 3 w w w C)) ∧
      ∃ C, let port := randSFEOfHCom2OTRealNetPort 3
        (∀ q, PolynomiallyBounded q →
          Negligible fun κ => randSFEOfHCom2OTErr 3 w w w C κ (q κ)) ∧
        Witness (sfeFamilyPartyPort 3) port (randSFEOfHCom2OTExecCutSource 3 port) (tgt port)
          (randSFEProtocolOfHCom2OT 3 w w w C) ideal (dummyAdversary 3 _ _)
          (randSFESimOfHCom2OT 3 w w w C) := by
  intro F ideal tgt
  obtain ⟨C₁, -, -, -, -, -, hdw₁, -⟩ :=
    exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3 hw hw hw computable_maskedShare3
  obtain ⟨C₂, -, -, -, herr, -, hdw₂, -⟩ :=
    exists_randSFEOfHCom2OT_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3 hw hw hw
      computable_maskedShare3
  exact ⟨by decide, by decide, ⟨C₁, hdw₁⟩, C₂, herr, hdw₂⟩

-- 2. Exactness boundary over explicit broadcast: advantage `0` for arbitrary adversaries and
-- environments at `n = 1` for every `Cset`, and at `n = 3` for `∅` and `Finset.univ`.
private example :
    (∃ C, ∀ {Q R : Type} (A : ExecAdversary 1 _ _ _ _ Q R) Cset Z κ z,
      advantage (randSFEProtocolOfBC 1 w w w C) (fsfeRandPolyTime 1 w w w maskedShare3).toProtocol
        A (compSim (randSFESimOfBC 1 w w w C) A) Cset Z κ z = 0) ∧
      ∃ C, ∀ {Q R : Type} (A : ExecAdversary 3 _ _ _ _ Q R), ∀ Cset ∈ ({∅, Finset.univ} : Set _),
        ∀ Z κ z, advantage (randSFEProtocolOfBC 3 w w w C)
          (fsfeRandPolyTime 3 w w w maskedShare3).toProtocol
          A (compSim (randSFESimOfBC 3 w w w C) A) Cset Z κ z = 0 := by
  obtain ⟨C₁, -, -, -, -, h₁, -⟩ :=
    exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier 1 hw hw hw computable_maskedShare3
  obtain ⟨C₃, -, -, -, -, h₃, -⟩ :=
    exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3 hw hw hw computable_maskedShare3
  refine ⟨⟨C₁, fun A Cset Z κ z => le_antisymm ((h₁ A Cset Z κ z).trans_eq ?_) zero_le⟩,
    C₃, fun A Cset hCset Z κ z => le_antisymm ((h₃ A Cset Z κ z).trans_eq ?_) zero_le⟩
  · have hc := Cset.card_le_univ
    rw [Fintype.card_fin] at hc
    interval_cases Cset.card <;> simp
  · rcases hCset with rfl | rfl <;> simp

-- 3. Zero-tape boundary: over pairwise commitments, `wRand = 0` reaches the execution-cut target of
-- deterministic `fsfePolyTime` (each party receives party `0`'s input) at every control port.
private example : ∃ C, ∀ {Q R : Type} (ctl : WordPort Q R),
    EmulatesOn (sfeFamilyPartyPort 3) ctl (randSFEOfHCom2ExecCutSource 3 ctl)
      (Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) ctl
        (fsfePolyTime 3 w w (fun p => p.2.take (p.1 + 1) ++ p.2.take (p.1 + 1) ++
          p.2.take (p.1 + 1))).toProtocol)
      (randSFEProtocolOfHCom2 3 w (fun _ => 0) w C)
      (fsfePolyTime 3 w w (fun p => p.2.take (p.1 + 1) ++ p.2.take (p.1 + 1) ++
        p.2.take (p.1 + 1))).toProtocol := by
  obtain ⟨C, -, -, -, -, -, -, h⟩ :=
    exists_randSFEOfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3 hw (.const 0) hw
      (F := fun p => p.2.take (p.1 + 1) ++ p.2.take (p.1 + 1) ++ p.2.take (p.1 + 1))
      (by realize_ppt)
  exact ⟨C, fun ctl => (h ctl).2.1.trans fun _ hS =>
    ⟨_, witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero (fun _ => rfl) hS.1⟩⟩

-- 4. Echo-doubling separation (`#10521`): the uncapped source and target admit the steady
-- strict-PPT `dynDoublingAdv` with `dynFeedbackEnv` at every `Cset`, whereas the execution-cut
-- source and target reject the pair, so no `Witness` from the uncapped source reaches the cut.
private example (Cset : Finset (Fin 3)) :
    let ideal := (fsfeRandPolyTime 3 w w w maskedShare3).toProtocol
    let tgt := Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) dynEchoBitsPort ideal
    let src := randSFEOfBCSource 3 dynEchoBitsPort
    let A := dynDoublingAdv 3 (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfBCNetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCNetR 3))
    let Z := dynFeedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    ∃ C, let S := compSim (randSFESimOfBC 3 w w w C) A
      (randSFEOfBCExecCutSource 3 dynEchoBitsPort).Eligible dynEchoBitsPort A ∧
      src.Tests (sfeFamilyPartyPort 3) dynEchoBitsPort A Cset Z ∧
      (maliciousGMWCircuitFamilyTarget 3 (List Bool) (List Bool)).Tests
        (sfeFamilyPartyPort 3) dynEchoBitsPort S Cset Z ∧
      ¬ (randSFEOfBCExecCutSource 3 dynEchoBitsPort).Tests
        (sfeFamilyPartyPort 3) dynEchoBitsPort A Cset Z ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 3) dynEchoBitsPort S Cset Z ∧
      ¬ Witness (sfeFamilyPartyPort 3) dynEchoBitsPort src tgt
        (randSFEProtocolOfBC 3 w w w C) ideal A S := by
  intro ideal tgt src A Z
  obtain ⟨C, -, -, -, -, -, -, h⟩ :=
    exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier 3 hw hw hw computable_maskedShare3
  have hA := And.intro (dynDoublingAdv_isPPT 3 (randSFEOfBCRealNetPort 3))
    (dynDoublingAdv_steady 3 (randSFEOfBCRealNetPort 3))
  have hZ := dynFeedbackEnv_isPPT (sfeFamilyPartyPort 3)
  have hno : ¬ tgt.Tests (sfeFamilyPartyPort 3) dynEchoBitsPort
      (compSim (randSFESimOfBC 3 w w w C) A) Cset Z := fun ht =>
    not_adversaryCap_dynFeedbackEnv (sfeFamilyPartyPort 3) _
      (T := compSim (randSFESimOfBC 3 w w w C) A) Cset
      (fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩) ht.2.1
  exact ⟨C, hA, ⟨hZ, trivial⟩, ⟨hZ, trivial⟩,
    fun ht => hno (((h _).2.2.1 A hA).1.carry Cset Z ht), hno,
    fun hwit => hno (hwit.carry Cset Z ⟨hZ, trivial⟩)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC
