/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfHComAnd
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT

/-!
# Two-Party Polynomial-Time Secure Evaluation over Intermediate Hybrids and Bit OT

Original intermediate steps toward `#1212`, `#5285`, and `#10521`, not OT completeness and not
unrestricted `Computational.Realizes` or `Computational.BoundedEmulation`. This module lifts the
two-party uniform circuit-family malicious GMW protocols over `(fHCom2Word, fMulOTWord)` and
`(fHComAndWord, fMulOTWord)` directly to arbitrary deterministic polynomial-time two-party functions
`fsfePolyTime 2 wIn wOut F`, and supplies the missing execution-capped concrete witness and
steadiness-free closed ideal output law for the two-party bit-OT protocol
`maliciousGMW2CircuitFamilyProtocolOfBitOT` without duplicating
`exists_maliciousGMW2OfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier` in `PolyTimeSFE`.

For the two existential theorems, `F : ℕ × List Bool → List Bool` (with unary-computable input and
output widths `wIn`, `wOut`, both allowed to grow with `κ`) is compiled once via
`exists_circuitFamily_eval_exec_eq_fsfePolyTime` before selecting the control port, adversary,
corruption set, environment, or auxiliary-input sampler. Execution-cut targets are transported
through `witness_fsfeCircuitFamily_fsfePolyTime` without changing the simulator, and concrete
witnesses are transported via `Computational.ConcreteWitness.trans` and
`Computational.ConcreteWitness.of_eval_eq` using `eval_exec_fsfeCircuitFamily_eq_fsfePolyTime`.

The companion `fHComMulWord` circuit-family protocol `maliciousGMW2CircuitFamilyProtocol` (in
`AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyRealize`) is outside this module.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `exists_maliciousGMW2OfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier`: compiles any deterministic
  polynomial-time `F` with unary-computable `wIn`, `wOut` to a uniform circuit family `C` such that
  `maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C` (over local ideal `fHCom2Word` and
  `fMulOTWord`) is uniform strict PPT, has negligible call-independent error
  `maliciousGMW2CircuitFamilyOfHCom2Err`, admits a direct `dummyAdversary` `Computational.Witness`
  into `Computational.Profile.execCut` of `fsfePolyTime 2 wIn wOut F`, emulates
  `fsfePolyTime 2 wIn wOut F` over every control port in both
  `maliciousGMW2CircuitFamilyOfHCom2Source` and `maliciousGMW2CircuitFamilyOfHCom2ExecCutSource`,
  provides for every eligible adversary `A` both a designated `compSim` `Computational.Witness` into
  `Computational.Profile.execCut` and a `Computational.RuntimeBudget`-indexed
  `Computational.ConcreteWitness` into the uncapped `maliciousGMWCircuitFamilyRuntimeTarget`, and
  has strict-PPT untruncated real and ideal output laws for every strict-PPT
  `AdversaryRequestCostBounded` adversary and strict-PPT `HasPolyRequestCost` environment.
* `exists_maliciousGMW2OfHComAnd_emulatesOn_fsfePolyTime_of_syncBarrier`: the corresponding lift for
  `maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` (over local ideal `fHComAndWord` and
  `fMulOTWord`) with error `maliciousGMW2CircuitFamilyOfHComAndErr`, additionally preserving exact
  zero-error output-law equality for arbitrary (possibly unbounded) adversaries and environments
  whenever both parties share corruption status (`Cset = ∅` or `Cset = {0, 1}`).
* `maliciousGMW2OfBitOT_execCut_concreteWitness_fsfePolyTime_of_syncBarrier`: for any uniform
  circuit family `C` computing the padded output bits of `F` (such as one produced by
  `exists_circuitFamily_eval_exec_eq_fsfePolyTime`), lifts
  `maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteWitness_of_syncBarrier` to a call-indexed
  `Computational.ConcreteWitness` from `maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource` directly
  into the `Computational.Profile.execCut` call-indexed target of `fsfePolyTime 2 wIn wOut F`.
  (In `PolyTimeSFE`, `exists_maliciousGMW2OfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier` already
  supplies the existential protocol PPT, error negligibility, `dummyAdversary` execution-cut
  witness, execution-cut `Computational.EmulatesOn`, and uncapped
  `maliciousGMWCircuitFamilyCallTarget` concrete witness.)
* `isPPT_ideal_exec_maliciousGMW2OfBitOT_fsfePolyTime_of_cost`: steadiness-free uniform strict-PPT
  output law for the untruncated ideal execution of `fsfePolyTime 2 wIn wOut F` with
  `compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A`, requiring only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A` (matching the already steadiness-free
  real-side `isPPT_real_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut`, via
  `isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost`).

## Model boundary

Every conclusion holds in this library's two-party, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model, with zero computational hardness assumptions. Neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor a party-local
point-to-point-channel realization, nor equivalence with interactive Turing machine UC
[Canetti2020] is claimed. The `_of_syncBarrier` suffix marks the retained synchronous barriers;
`#1212`, `#5285`, `#5293`, `#10521`, and `#11047` remain open.

* **Deterministic functions and two parties (`#1212`, `#5285`).** `F` is deterministic and the party
  count is fixed to `2`; randomized functionalities are not treated here.
* **Synchronous barriers (`#1212`).** All three protocols inherit `authGMW2HybridWord`'s monolithic
  `AGMWNetQ.finalizeWire` activation (reading both honest parties' uncommunicated wire-command
  lists and branching on corruption membership) and `Finset.Nonempty`-gated `AGMWNetQ.abort`.
* **Local ideal hybrids (`#1212`).** Every subroutine is a local, simulator-emulated ideal hybrid:
  `(fHCom2Word, fMulOTWord)` for `maliciousGMW2CircuitFamilyProtocolOfHCom2` (retaining
  `ComAndNetQ.sendChallenge` and adversary-supplied challenge bit lists in both the committed-AND
  and committed-multiplication layers), `(fHComAndWord, fMulOTWord)` for
  `maliciousGMW2CircuitFamilyProtocolOfHComAnd` (retaining adversary-supplied challenge bit lists in
  `MulNetQ.respondChal1` and `MulNetQ.respondChal2`, and per-party selective abort in
  `MulNetQ.abortParty`), and `fot Bool` in both directions with inline authenticated channels for
  `maliciousGMW2CircuitFamilyProtocolOfBitOT`.
* **Adversaries, environments, and concrete targets (`#5293`, `#10521`, `#11047`).** All emulation
  and witness source profiles restrict general adversaries to `SteadyAdversaryAdmissible` (which
  includes `dummyAdversary`). Execution-capped profiles restrict environments by
  `HasPolyRequestCost` (bounding total request cost over all reply sequences, not only reachable
  ones). The `Computational.RuntimeBudget`-indexed concrete witnesses for the two intermediate
  hybrids target the uncapped `maliciousGMWCircuitFamilyRuntimeTarget` (reply-cap floor `0`,
  identity budget map, bounding only the environment and sampler), because
  `Computational.ConcreteProfile.ofRuntime` omits `Environment.IsPPT` whereas
  `witness_fsfeCircuitFamily_fsfePolyTime` carries `Computational.Profile.Tests`; ideal-side
  `Computational.ExecCap` on `fsfePolyTime` is carried by the `Computational.Profile.execCut`
  witnesses (and, for bit OT, by the call-indexed concrete witness, whose source already requires
  `Computational.Profile.Tests` plus a call bound at `Cset = {1}`). Closed untruncated real and
  ideal strict-PPT output laws drop `SteadyAdversaryAdmissible`, requiring only `Adversary.IsPPT`,
  `AdversaryRequestCostBounded`, `Environment.IsPPT`, and `HasPolyRequestCost`.
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice.
* **Computability.** All three protocols and dummy simulators are computable Lean definitions
  (though `MaliciousGMW2CircuitFamilyOfBitOT` sits in a `noncomputable section`), while their
  network ports, `ℝ≥0` error schedules, and asymptotic source profiles (plus the `fHCom2Word` and
  `fHComAndWord` runtime source profiles) are `noncomputable`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface extended by `fHCom2Word`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5: background on secure evaluation of polynomial-time functions by circuits.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7: ideal SFE with abort and 1-out-of-2 oblivious transfer specifications.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

-- Shared per-control-port transport for the two `RuntimeBudget`-indexed two-party hybrids, keeping
-- the same designated `compSim D A` simulator across witnesses and closed output laws.
private theorem liftTwoPartyRuntime {N M Q R : Type}
    {C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)}
    {ctl : WordPort Q R}
    {net : WordPort (RoutedNetQ 2 (SFEInput (List Bool)) N)
      (RoutedNetR (SFEOutput (List Bool)) M)}
    {π : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M}
    {p₀ p : Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R}
    {rp : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      N M Q R Computational.RuntimeBudget}
    {err : ℕ → ℝ≥0}
    (D : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) N)
      (RoutedNetR (SFEOutput (List Bool)) M)
      (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2))
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (he : Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl p₀
      (maliciousGMWCircuitFamilyTarget 2 Q R) π (fsfeCircuitFamily 2 wIn wOut C).toProtocol)
    (hw : ∀ A, p.Eligible ctl A → Computational.Witness (sfeFamilyPartyPort 2) ctl p
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C ctl) π
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A (compSim D A))
    (hcw : ∀ A, p.Eligible ctl A → Computational.ConcreteWitness rp
      (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl) π
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A (compSim D A)
      (fun _ b => b) (fun κ _ => err κ))
    (hr : ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
      ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
        HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
        IsPPT encBool (fun κ z => exec π A Cset Z κ z))
    (hi : ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
      ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
        HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
        IsPPT encBool (fun κ z =>
          exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol (compSim D A) Cset Z κ z)) :
    let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl p₀
      (maliciousGMWCircuitFamilyTarget 2 Q R) π ideal ∧
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl p tgt π ideal ∧
    (∀ A, p.Eligible ctl A →
      Computational.Witness (sfeFamilyPartyPort 2) ctl p tgt π ideal A (compSim D A) ∧
      Computational.ConcreteWitness rp (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
        π ideal A (compSim D A) (fun _ b => b) (fun κ _ => err κ)) ∧
    ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
      ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
        HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
        IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
        IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  have hexec (S Cset Z κ) :=
    eval_exec_fsfeCircuitFamily_eq_fsfePolyTime (AdvQ := Q) (AdvR := R) κ (hC κ) S Cset Z
  have hlift (A) (hA : p.Eligible ctl A) :=
    (hw A hA).trans (witness_fsfeCircuitFamily_fsfePolyTime hC (hw A hA).eligible.1)
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp he,
    fun A hA => ⟨_, hlift A hA⟩, fun A hA => ⟨hlift A hA, ?_⟩,
    fun A hA hAc Cset Z hZ hZc =>
      ⟨hr A hA hAc Cset Z hZ hZc, (hi A hA hAc Cset Z hZ hZc).congr (hexec _ Cset Z)⟩⟩
  have cw := hcw A hA
  simpa only [add_zero] using cw.trans (Computational.ConcreteWitness.of_eval_eq
    (Φ := fun _ b => b) cw.eligible (fun _ _ _ _ _ h => h) (hexec _))

/-- **Two-party `(fHCom2Word, fMulOTWord)` step toward `#1212`, `#5285`, and `#10521`** under the
module's model boundary (synchronous `AGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AGMWNetQ.abort` barriers retained; local ideal `fHCom2Word` and `fMulOTWord` subroutines; static
corruption, one session, pull-based word ports; `SteadyAdversaryAdmissible` adversaries `#5293` for
emulation and witnesses, `HasPolyRequestCost` `#10521` for `Computational.Profile.execCut`, and
`Computational.RuntimeBudget` bounding only `(Z, draw)` into the uncapped
`maliciousGMWCircuitFamilyRuntimeTarget` `#11047`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; `#1212`, `#5285`, `#5293`, `#10521`, and
`#11047` remain open).

For every deterministic polynomial-time `F` with unary-computable widths `wIn`, `wOut`, there is a
uniform polynomial-time Boolean circuit family `C` such that
`maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C`:

1. is uniform strict PPT, with negligible call-independent error
   `maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C`;
2. is simulated against `dummyAdversary` into `Computational.Profile.execCut` of
   `fsfePolyTime 2 wIn wOut F` by `maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C`;
3. emulates `fsfePolyTime 2 wIn wOut F` over every control port and every static corruption set in
   both the uncapped and `Computational.Profile.execCut` profiles;
4. gives, for every eligible adversary `A`, both a designated `compSim` `Computational.Witness` into
   `Computational.Profile.execCut` and a `Computational.RuntimeBudget`-indexed
   `Computational.ConcreteWitness` into the uncapped `maliciousGMWCircuitFamilyRuntimeTarget`; and
5. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary, every corruption set, and every strict-PPT
   `HasPolyRequestCost` environment (without requiring `SteadyAdversaryAdmissible`). -/
theorem exists_maliciousGMW2OfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ),
      let π := maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C
      let D := maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C
      let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
      let net := maliciousGMW2CircuitFamilyOfHCom2RealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2CompNetPort ∧
      Negligible (maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C) ∧
      Computational.Witness (sfeFamilyPartyPort 2) net
        (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        let src := maliciousGMW2CircuitFamilyOfHCom2ExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
          (maliciousGMW2CircuitFamilyOfHCom2Source ctl)
          (maliciousGMWCircuitFamilyTarget 2 Q R) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort 2) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfHCom2RuntimeSource ctl)
            (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl) π ideal A (compSim D A)
            (fun _ b => b) (fun κ _ => maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2 hwIn hwOut hF
  have hd := maliciousGMW2CircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier C hwIn hcode
  exact ⟨C, hcode, maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT C hwIn hcode,
    negligible_maliciousGMW2CircuitFamilyOfHCom2Err C
      (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hcode),
    hd.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hd.eligible.1), fun ctl =>
      liftTwoPartyRuntime (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) hC
        (maliciousGMW2CircuitFamilyOfHCom2_emulatesOn_of_syncBarrier C hwIn hcode ctl)
        (fun _ => maliciousGMW2CircuitFamilyOfHCom2_execCut_witness_of_syncBarrier C hwIn hcode ctl)
        (fun _ => maliciousGMW2CircuitFamilyOfHCom2_concreteWitness_of_syncBarrier C hwIn hcode ctl)
        (fun _ hA hAc Cset _ =>
          isPPT_real_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost C hwIn hcode hA hAc Cset)
        (fun _ hA hAc Cset _ =>
          isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost C hwIn hcode hA hAc Cset)⟩

/-- **Two-party `(fHComAndWord, fMulOTWord)` step toward `#1212`, `#5285`, and `#10521`** under the
module's model boundary (synchronous `AGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AGMWNetQ.abort` barriers retained; local ideal `fHComAndWord` and `fMulOTWord` subroutines; static
corruption, one session, pull-based word ports; `SteadyAdversaryAdmissible` adversaries `#5293` for
emulation and witnesses, `HasPolyRequestCost` `#10521` for `Computational.Profile.execCut`, and
`Computational.RuntimeBudget` bounding only `(Z, draw)` into the uncapped
`maliciousGMWCircuitFamilyRuntimeTarget` `#11047`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; `#1212`, `#5285`, `#5293`, `#10521`, and
`#11047` remain open).

For every deterministic polynomial-time `F` with unary-computable widths `wIn`, `wOut`, there is a
uniform polynomial-time Boolean circuit family `C` such that
`maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` satisfies the same five properties as
`exists_maliciousGMW2OfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier` (with error
`maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C`), and additionally has exact zero-error
output-law equality with `fsfePolyTime 2 wIn wOut F` under `compSim` for every (possibly unbounded)
adversary and environment whenever both parties share corruption status (`Cset = ∅` or
`Cset = {0, 1}`). -/
theorem exists_maliciousGMW2OfHComAnd_emulatesOn_fsfePolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ),
      let π := maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C
      let D := maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C
      let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
      let net := maliciousGMW2CircuitFamilyOfHComAndRealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort ∧
      Negligible (maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C) ∧
      (∀ {Q R : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R)
        {Cset : Finset (Fin 2)}, ((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
          (κ : ℕ) (z : List Bool),
          (exec π A Cset Z κ z).eval = (exec ideal (compSim D A) Cset Z κ z).eval) ∧
      Computational.Witness (sfeFamilyPartyPort 2) net
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        let src := maliciousGMW2CircuitFamilyOfHComAndExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
          (maliciousGMW2CircuitFamilyOfHComAndSource ctl)
          (maliciousGMWCircuitFamilyTarget 2 Q R) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort 2) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfHComAndRuntimeSource ctl)
            (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl) π ideal A (compSim D A)
            (fun _ b => b) (fun κ _ => maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2 hwIn hwOut hF
  have hd := maliciousGMW2CircuitFamilyOfHComAnd_execCut_dummy_witness_of_syncBarrier C hwIn hcode
  exact ⟨C, hcode, maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT C hwIn hcode,
    negligible_maliciousGMW2CircuitFamilyOfHComAndErr C
      (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hcode),
    fun A _ hiff Z κ z =>
      (eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_compSim_eq wIn wOut C A hiff Z κ z).trans
        (hexec _ _ Z κ z),
    hd.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hd.eligible.1), fun ctl =>
      liftTwoPartyRuntime (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) hC
        (maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_of_syncBarrier C hwIn hcode ctl)
        (fun _ =>
          maliciousGMW2CircuitFamilyOfHComAnd_execCut_witness_of_syncBarrier C hwIn hcode ctl)
        (fun _ =>
          maliciousGMW2CircuitFamilyOfHComAnd_concreteWitness_of_syncBarrier C hwIn hcode ctl)
        (fun _ hA hAc Cset _ =>
          isPPT_real_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut C hwIn hcode hA hAc Cset)
        (fun _ hA hAc Cset _ =>
          isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut C hwIn hcode hA hAc Cset)⟩

/-- **Two-party bit-OT execution-capped concrete witness toward `#1212`, `#5285`, and `#10521`**
under the module's model boundary (synchronous `AGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AGMWNetQ.abort` barriers retained; local ideal `fot Bool` in both directions with inline
authenticated channels; static corruption, one session, pull-based word ports;
`SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments `#10521`, and
external-call bound `q` at `Cset = {1}`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; `#1212`, `#5285`, `#5293`, and `#10521`
remain open).

For any uniform circuit family `C` computing the padded output bits of `F` (for example from
`exists_circuitFamily_eval_exec_eq_fsfePolyTime`; no separate computability premise on `wOut` or `F`
is needed), pairs every eligible adversary `A` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A` in a call-indexed
`Computational.ConcreteWitness` directly into the `Computational.Profile.execCut` target of
`fsfePolyTime 2 wIn wOut F` with error `maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C`. This
complements `exists_maliciousGMW2OfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier`, whose concrete
witness uses the uncapped `maliciousGMWCircuitFamilyCallTarget`. -/
theorem maliciousGMW2OfBitOT_execCut_concreteWitness_fsfePolyTime_of_syncBarrier
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hcode : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource ctl).Eligible ctl A) :
    let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
    Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource ctl)
      { adversary := tgt.Eligible ctl
        tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z }
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) ideal A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A)
      (fun _ q => q) (maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C) := by
  have w := maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteWitness_of_syncBarrier
    C hwIn hcode ctl hA
  have wt := witness_fsfeCircuitFamily_fsfePolyTime hC w.eligible.1
  simpa only [add_zero] using w.trans (Computational.ConcreteWitness.of_eval_eq
    (Φ := fun _ q => q) wt.eligible (fun _ _ Cset Z _ h => wt.carry Cset Z h)
    (fun Cset Z κ => eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) _ Cset Z))

/-- Under the module's model boundary (local ideal `fot Bool` `#1212`, `HasPolyRequestCost`
environments `#10521`, static-corruption, single-session, pull-based word-port model; not ITM UC
[Canetti2020]): for any uniform circuit family `C` computing the padded output bits of `F` and every
strict-PPT `AdversaryRequestCostBounded` adversary `A` (dropping `SteadyAdversaryAdmissible`
`#5293`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the
untruncated ideal execution of `fsfePolyTime 2 wIn wOut F` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A`. This is a statement about the
closed execution, not a strict-PPT certificate for the composed simulator alone; the matching
steadiness-free real-side law is `isPPT_real_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut`. -/
theorem isPPT_ideal_exec_maliciousGMW2OfBitOT_fsfePolyTime_of_cost
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hcode : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Q R : Type} {ctl : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfBitOTRealNetPort ctl)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hZcost : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfePolyTime 2 wIn wOut F).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) Cset Z κ z) :=
  (isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost 2 C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hcode
    (maliciousGMW2CircuitFamilyDummySimOfBitOT_isPPT C hwIn hcode)
    hA hAcost Cset hZ hZcost).congr fun κ =>
      eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) _ Cset Z

end Cslib.Crypto.Protocols.UC

end
