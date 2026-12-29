/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TwoParty
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls

/-!
# Two-Party Randomized Polynomial-Time SFE over Malicious GMW Hybrids

Original library step toward `#1212` and `#5285` (supporting `#5293`, `#10521`, and `#11047`).
Lifts all three two-party randomized circuit-family SFE endpoints in `RandSFE.TwoParty` directly to
the circuit-free ideal functionality `fsfeRandPolyTime 2 wIn wRand wOut F` by compiling `F` once
with `exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime` and transporting execution output laws,
execution-cut caps, and `dummyAdversary` witnesses via
`eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime`, `execCap_fsfeRandPolyTime_of_eval`,
`witness_fsfeRandCircuitFamily_fsfeRandPolyTime`, and `witness_dummy_fsfeRandPolyTime` from
`RandSFE.PolyTime`:

* `randSFE2ProtocolOfBitOT`, whose only ideal subroutine is local bit OT `fot Bool`;
* `randSFE2ProtocolOfHCom2`, over ideal homomorphic commitments `fHCom2Word` and string OT
  `fMulOTWord`;
* `randSFE2ProtocolOfHComAnd`, over ideal committed AND `fHComAndWord` and string OT `fMulOTWord`,
  with exact execution equality whenever both parties share corruption status (`∅` or `{0, 1}`).

When `wRand κ = 0` for all `κ`, all three endpoints compose directly with
`witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero` from `RandSFE.PolyTime` to reach
deterministic `fsfePolyTime 2 wIn wOut F` in `Computational.Profile.execCut`.

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285`, `#5293`, `#10521`, and
`#11047`), with no computational hardness assumptions; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor equivalence with interactive Turing machine UC [Canetti2020] is
claimed. The circuit family `C` is chosen from `F` and the widths alone, before the control port,
adversary, corruption set, environment, and auxiliary-input sampler.

* **Synchronous barriers and hybrids (`#1212`).** Theorems carrying `_of_syncBarrier` inherit from
  `RandSFE.TwoParty` the monolithic `AGMWNetQ.finalizeWire` activation, `Finset.Nonempty`-gated
  `AGMWNetQ.abort`, inline authenticated point-to-point channels, and adversary-supplied challenge
  bit lists, over local `fot Bool` (bit-OT endpoint), `(fHCom2Word, fMulOTWord)`
  (homomorphic-commitment endpoint), or `(fHComAndWord, fMulOTWord)` (committed-AND endpoint).
* **Uniform-tape one-shot functions, fixed party count (`#1212`, `#5285`).** `F` is a deterministic
  polynomial-time function of `(1^κ, x₀ ‖ x₁ ‖ r)` for a single uniform tape `r` of polynomial
  length `wRand κ`; reactive functionalities and non-dyadic distributions are not treated.
  Corruption is static for fixed `n = 2` in a single session over pull-based binary word ports.
* **Adversaries, environments, and targets (`#5293`, `#10521`, `#11047`).** Emulation and concrete
  witnesses require strict-PPT `SteadyAdversaryAdmissible` adversaries (at `Finset.univ`, each
  simulator runs the real protocol locally). Pointwise advantage and exact-equality statements hold
  for arbitrary (possibly unbounded) adversaries and environments; closed untruncated strict-PPT
  output laws drop steadiness and require only strict PPT and `AdversaryRequestCostBounded`.
  `Computational.Profile.execCut` profiles require `HasPolyRequestCost` of the environment;
  `Computational.ConcreteProfile.ofRuntime` bounds only the environment and sampler with reply-cap
  floor `0`, and `Computational.Close` quantifies over uniform strict-PPT samplers.
* **Computability.** `fsfeRandPolyTime`, `randSFE2ProtocolOfHCom2`, `randSFE2SimOfHCom2`,
  `randSFE2ProtocolOfHComAnd`, and `randSFE2SimOfHComAnd` are computable; the bit-OT protocol and
  simulator, network ports, error schedules, and profiles inherit `noncomputable` from
  `RandSFE.TwoParty` and `ℝ≥0`.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  two-party randomized polynomial-time SFE over local ideal bit OT `fot Bool`.
* `Cslib.Crypto.Protocols.UC.exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  two-party randomized polynomial-time SFE over ideal `fHCom2Word` and `fMulOTWord`.
* `Cslib.Crypto.Protocols.UC.exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  two-party randomized polynomial-time SFE over ideal `fHComAndWord` and `fMulOTWord`, with exact
  error `0` when both parties share corruption status.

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

/-! ### Shared transport helpers -/

section TransportHelpers

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
  {F : ℕ × List Bool → List Bool} {NQ NR AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

omit [NeZero n] in
private theorem concreteWitness_fsfeRandPolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Res₁ Res₂ : Type*}
    {p : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NQ NR AdvQ AdvR Res₁}
    {t : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR Res₂}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : Computational.ConcreteWitness p t π
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A S Φ ε) :
    Computational.ConcreteWitness p t π
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol A S Φ ε :=
  ⟨w.eligible, w.carry, fun κ r Cset Z draw h => by
    simpa only [Computational.sampled, eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ)]
      using w.bound κ r Cset Z draw h⟩

private theorem ofRuntime_execCut_concreteWitness_fsfeRandPolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {src : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    {ε : ℕ → Computational.RuntimeBudget → ℝ≥0}
    (w : Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (randSFEExecCutTarget n wIn wRand wOut C ctl) (fun _ => 0))
      π (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A S (fun _ b => b) ε) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
          (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) (fun _ => 0))
      π (fsfeRandPolyTime n wIn wRand wOut F).toProtocol A S (fun _ b => b) ε where
  eligible := w.eligible
  carry κ b Cset Z draw h :=
    let hc := w.carry κ b Cset Z draw h
    ⟨execCap_fsfeRandPolyTime_of_eval hC hc.1, hc.2⟩
  bound κ b Cset Z draw h := by
    simpa only [Computational.sampled, eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ)]
      using w.bound κ b Cset Z draw h

end TransportHelpers

/-! ### Two-party randomized polynomial-time SFE over malicious GMW hybrids -/

section TwoPartyProtocols

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

private theorem close_randSFE2OfBitOT_of_cost {AdvQ AdvR : Type}
    {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {ctl : WordPort AdvQ AdvR}
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C)))
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded randSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    Computational.Close (exec (randSFE2ProtocolOfBitOT wIn wRand wOut C) A Cset Z)
      (exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
        (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z) := fun draw hdraw => by
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort
      ctl hcostA Cset Z hZ) hdraw
  exact negligible_of_le (negligible_randSFE2OfBitOTErr C hcap hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
      advantage_randSFE2OfBitOT_compSim_le wIn wRand wOut C A Cset Z κ (q κ) z (hcalls κ z hz)

/-- **Intermediate two-party step toward `#1212` and `#5285` over local ideal bit OT** under the
module's model boundary (`_of_syncBarrier` stand-ins inherited from `RandSFE.TwoParty`; static
corruption, `n = 2`, one session, `SteadyAdversaryAdmissible` adversaries `#5293`,
`HasPolyRequestCost` environments `#10521`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every polynomial-time `F` with unary-computable input, tape, and output widths there is a
uniform De Morgan circuit family `C` computing the padded bits of `F` such that
`randSFE2ProtocolOfBitOT wIn wRand wOut C`, whose only ideal subroutine is local `fot Bool`:

1. is uniform strict PPT with negligible error `randSFE2OfBitOTErr` at every polynomially bounded
   call schedule;
2. satisfies both the call-indexed and downward-closed call-independent pointwise advantage bounds
   against `fsfeRandPolyTime 2 wIn wRand wOut F` for arbitrary (possibly unbounded) adversaries and
   environments;
3. is simulated directly against `dummyAdversary` by `randSFE2SimOfBitOT wIn wRand wOut C` into
   `Computational.Profile.execCut` of `fsfeRandPolyTime 2 wIn wRand wOut F`;
4. emulates `fsfeRandPolyTime 2 wIn wRand wOut F` over every control port and static corruption set
   in both the uncapped and `Computational.Profile.execCut` profiles, with call-indexed
   `Computational.ConcreteWitness` bounds into both `maliciousGMWCircuitFamilyCallTarget` and the
   execution-cut call target; and
5. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary (no steadiness required) and strict-PPT
   `HasPolyRequestCost` environment. -/
theorem exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ),
      let π := randSFE2ProtocolOfBitOT wIn wRand wOut C
      let D := randSFE2SimOfBitOT wIn wRand wOut C
      let ideal := (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      let net := randSFE2OfBitOTRealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFE2OfBitOTErr wIn wRand wOut C κ (q κ)) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR)
        (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ q : ℕ) (z : List Bool),
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
        advantage π ideal A (compSim D A) Cset Z κ z ≤ randSFE2OfBitOTErr wIn wRand wOut C κ q) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR)
        {Cset : Finset (Fin 2)}, ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ : ℕ) (z : List Bool),
          advantage π ideal A (compSim D A) Cset Z κ z ≤
            authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit 2 wIn wRand wOut C)) κ) ∧
      Computational.Witness (sfeFamilyPartyPort 2) net
        (randSFE2OfBitOTExecCutSource net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfBitOTExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        let tgtCall : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
            (SFEBackdoor 2) (SFEBackdoorReply 2) AdvQ AdvR ℕ :=
          { adversary := tgt.Eligible ctl
            tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z }
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
          (randSFE2OfBitOTSource ctl) (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort 2) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (randSFE2OfBitOTCallSource ctl)
            (maliciousGMWCircuitFamilyCallTarget 2 ctl)
            π ideal A (compSim D A) (fun _ q => q) (randSFE2OfBitOTErr wIn wRand wOut C) ∧
          Computational.ConcreteWitness (randSFE2OfBitOTExecCutCallSource ctl) tgtCall
            π ideal A (compSim D A) (fun _ q => q) (randSFE2OfBitOTErr wIn wRand wOut C)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 2 hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFE2SimOfBitOT_isPPT C hwIn hwRand hcode
  have hdA : (randSFE2OfBitOTExecCutSource randSFE2OfBitOTRealNetPort).Eligible
      randSFE2OfBitOTRealNetPort (dummyAdversary 2 _ _) :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  refine ⟨C, hcode, hC, randSFE2ProtocolOfBitOT_isPPT C hwIn hwRand hcode,
    fun _ hq => negligible_randSFE2OfBitOTErr C hcap hq,
    fun A Cset Z κ q z hq => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFE2OfBitOT_compSim_le wIn wRand wOut C A Cset Z κ q z hq,
    fun A _ hCset Z κ z => by
      rw [advantage, ← hexec _ _ Z κ z]
      exact advantage_randSFE2OfBitOT_compSim_le_of_exact wIn wRand wOut C A hCset Z κ z,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      (fun Cset Z hZ => close_randSFE2OfBitOT_of_cost C hcap
        hdA.2.requestCostBounded Cset Z hZ.2),
    fun ctl => ?_⟩
  let src := randSFE2OfBitOTExecCutSource ctl
  let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl
    (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
  let tgtCall : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) _ _ ℕ :=
    { adversary := tgt.Eligible ctl
      tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z }
  have hcwP {A} (hA : src.Eligible ctl A) :
      Computational.ConcreteWitness (randSFE2OfBitOTExecCutCallSource ctl) tgtCall
        (randSFE2ProtocolOfBitOT wIn wRand wOut C)
        (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
        A (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A)
        (fun _ q => q) (randSFE2OfBitOTErr wIn wRand wOut C) :=
    let cw := randSFE2OfBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA
    ⟨cw.eligible, fun κ q Cset Z draw h =>
      (cw.carry κ q Cset Z draw h).imp_right (execCap_fsfeRandPolyTime_of_eval hC),
      fun κ q Cset Z draw h => by
        simpa only [Computational.sampled, hexec] using cw.bound κ q Cset Z draw h⟩
  have hwitP {A} (hA : src.Eligible ctl A) :
      Computational.Witness (sfeFamilyPartyPort 2) ctl src tgt
        (randSFE2ProtocolOfBitOT wIn wRand wOut C)
        (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
        A (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) := by
    refine Computational.Witness.trans ?_
      (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC (hcwP hA).eligible)
    exact ⟨(hcwP hA).eligible,
      fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C hwOut.polynomiallyBounded
        (hcwP hA).eligible.1 Cset hZ.2⟩,
      fun Cset Z hZ => close_randSFE2OfBitOT_of_cost C hcap hA.2.requestCostBounded Cset Z hZ.2⟩
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFE2OfBitOT_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    fun _ hA => ⟨_, hwitP hA⟩,
    fun _ hA => ⟨hwitP hA,
      concreteWitness_fsfeRandPolyTime hC
        (randSFE2OfBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA), hcwP hA⟩,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFE2OfBitOT_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFE2OfBitOT_of_cost
          C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩

/-- **Intermediate two-party step toward `#1212` and `#5285` over ideal `fHCom2Word` and
`fMulOTWord`** under the module's model boundary (`_of_syncBarrier` stand-ins inherited from
`RandSFE.TwoParty`; static corruption, `n = 2`, one session, `SteadyAdversaryAdmissible`
adversaries `#5293`, `HasPolyRequestCost` environments `#10521`, `ConcreteProfile.ofRuntime`
reply-cap floor `0` `#11047`; neither `Computational.Realizes` nor `Computational.BoundedEmulation`
nor ITM UC [Canetti2020]).

For every polynomial-time `F` with unary-computable input, tape, and output widths there is a
uniform De Morgan circuit family `C` computing the padded bits of `F` such that
`randSFE2ProtocolOfHCom2 wIn wRand wOut C`:

1. is uniform strict PPT with negligible call-independent error `randSFE2OfHCom2Err`;
2. satisfies the call-independent pointwise advantage bound against
   `fsfeRandPolyTime 2 wIn wRand wOut F` for arbitrary (possibly unbounded) adversaries and
   environments;
3. is simulated directly against `dummyAdversary` by `randSFE2SimOfHCom2 wIn wRand wOut C` into
   `Computational.Profile.execCut` of `fsfeRandPolyTime 2 wIn wRand wOut F`;
4. emulates `fsfeRandPolyTime 2 wIn wRand wOut F` over every control port and static corruption set
   in both the uncapped and `Computational.Profile.execCut` profiles, with `RuntimeBudget`-indexed
   `Computational.ConcreteWitness` bounds into both `maliciousGMWCircuitFamilyRuntimeTarget` and
   `Computational.ConcreteProfile.ofRuntime` of `Computational.Profile.execCut`; and
5. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary (no steadiness required) and strict-PPT
   `HasPolyRequestCost` environment. -/
theorem exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ),
      let π := randSFE2ProtocolOfHCom2 wIn wRand wOut C
      let D := randSFE2SimOfHCom2 wIn wRand wOut C
      let ideal := (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      let net := randSFE2OfHCom2RealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort ∧
      Negligible (randSFE2OfHCom2Err wIn wRand wOut C) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR)
        (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        advantage π ideal A (compSim D A) Cset Z κ z ≤ randSFE2OfHCom2Err wIn wRand wOut C κ) ∧
      Computational.Witness (sfeFamilyPartyPort 2) net
        (randSFE2OfHCom2ExecCutSource net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfHCom2ExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
          (randSFE2OfHCom2Source ctl) (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl src tgt π ideal ∧
        (∀ A, (randSFE2OfHCom2Source ctl).Eligible ctl A →
          Computational.ConcreteWitness (randSFE2OfHCom2RuntimeSource ctl)
            (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
            π ideal A (compSim D A) (fun _ b => b)
            (fun κ _ => randSFE2OfHCom2Err wIn wRand wOut C κ)) ∧
        (∀ A, src.Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b)
            (fun κ _ => randSFE2OfHCom2Err wIn wRand wOut C κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 2 hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFE2SimOfHCom2_isPPT C hwIn hwRand hcode
  refine ⟨C, hcode, hC, randSFE2ProtocolOfHCom2_isPPT C hwIn hwRand hcode,
    negligible_randSFE2OfHCom2Err C hcap,
    fun A Cset Z κ z => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFE2OfHCom2_compSim_le wIn wRand wOut C A Cset Z κ z,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      (fun Cset Z _ draw _ => negligible_of_le (negligible_randSFE2OfHCom2Err C hcap) fun κ =>
        Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
          advantage_randSFE2OfHCom2_compSim_le wIn wRand wOut C (dummyAdversary 2 _ _) Cset Z κ z),
    fun ctl => ?_⟩
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFE2OfHCom2_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    (randSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier C hwIn hwRand hcode).trans
      (fun _ hS => ⟨_, witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hS⟩),
    fun A hA => concreteWitness_fsfeRandPolyTime hC
      (randSFE2OfHCom2_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA),
    fun A hA => ofRuntime_execCut_concreteWitness_fsfeRandPolyTime hC
      (randSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA),
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFE2OfHCom2_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFE2OfHCom2_of_cost
          C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩

/-- **Intermediate two-party step toward `#1212` and `#5285` over ideal `fHComAndWord` and
`fMulOTWord`** under the module's model boundary (`_of_syncBarrier` stand-ins inherited from
`RandSFE.TwoParty`; static corruption, `n = 2`, one session, `SteadyAdversaryAdmissible`
adversaries `#5293`, `HasPolyRequestCost` environments `#10521`, `ConcreteProfile.ofRuntime`
reply-cap floor `0` `#11047`; neither `Computational.Realizes` nor `Computational.BoundedEmulation`
nor ITM UC [Canetti2020]).

Same guarantees as `exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier` for
`randSFE2ProtocolOfHComAnd`, plus exact zero-error equality of output distributions whenever both
parties share corruption status (`∅` or `{0, 1}`) for arbitrary (possibly unbounded) adversaries and
environments. -/
theorem exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ),
      let π := randSFE2ProtocolOfHComAnd wIn wRand wOut C
      let D := randSFE2SimOfHComAnd wIn wRand wOut C
      let ideal := (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      let net := randSFE2OfHComAndRealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort ∧
      Negligible (randSFE2OfHComAndErr wIn wRand wOut C) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR)
        {Cset : Finset (Fin 2)}, ((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ : ℕ) (z : List Bool),
          (exec π A Cset Z κ z).eval = (exec ideal (compSim D A) Cset Z κ z).eval) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR)
        (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        advantage π ideal A (compSim D A) Cset Z κ z ≤ randSFE2OfHComAndErr wIn wRand wOut C κ) ∧
      Computational.Witness (sfeFamilyPartyPort 2) net
        (randSFE2OfHComAndExecCutSource net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfHComAndExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
          (randSFE2OfHComAndSource ctl) (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl src tgt π ideal ∧
        (∀ A, (randSFE2OfHComAndSource ctl).Eligible ctl A →
          Computational.ConcreteWitness (randSFE2OfHComAndRuntimeSource ctl)
            (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
            π ideal A (compSim D A) (fun _ b => b)
            (fun κ _ => randSFE2OfHComAndErr wIn wRand wOut C κ)) ∧
        (∀ A, src.Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b)
            (fun κ _ => randSFE2OfHComAndErr wIn wRand wOut C κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 2 hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFE2SimOfHComAnd_isPPT C hwIn hwRand hcode
  refine ⟨C, hcode, hC, randSFE2ProtocolOfHComAnd_isPPT C hwIn hwRand hcode,
    negligible_randSFE2OfHComAndErr C hcap,
    fun A _ hCset Z κ z =>
      (eval_exec_randSFE2OfHComAnd_compSim_eq wIn wRand wOut C A hCset Z κ z).trans
        (hexec _ _ Z κ z),
    fun A Cset Z κ z => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFE2OfHComAnd_compSim_le wIn wRand wOut C A Cset Z κ z,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      (fun Cset Z _ draw _ => negligible_of_le (negligible_randSFE2OfHComAndErr C hcap) fun κ =>
        Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
          advantage_randSFE2OfHComAnd_compSim_le wIn wRand wOut C (dummyAdversary 2 _ _)
            Cset Z κ z),
    fun ctl => ?_⟩
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFE2OfHComAnd_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    (randSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier C hwIn hwRand hcode).trans
      (fun _ hS => ⟨_, witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hS⟩),
    fun A hA => concreteWitness_fsfeRandPolyTime hC
      (randSFE2OfHComAnd_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA),
    fun A hA => ofRuntime_execCut_concreteWitness_fsfeRandPolyTime hC
      (randSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA),
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFE2OfHComAnd_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFE2OfHComAnd_of_cost
          C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩

end TwoPartyProtocols

end Cslib.Crypto.Protocols.UC
