/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeTwoParty
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Sharpness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Thresholds
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Tactic.PolyTime

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of Two-Party Randomized Polytime SFE

Lifts `randSFE2ProtocolOfBitOT`, `randSFE2ProtocolOfHCom2`, and `randSFE2ProtocolOfHComAnd`
(targeting `fsfeRandPolyTime 2 wIn wRand wOut F`) into `ucTypedPushSystem` (`ucTypedPushGame`),
using `.Budgets` alongside `.Sharpness` and `.Thresholds`. Original intermediate pull-bridge
infrastructure (neither `Computational.Realizes` nor `Computational.BoundedEmulation`).
Inherits `RandSFE.TwoParty` and `RandSFE.PolyTimeTwoParty`: pull-bridge embedding (`ucProtoComp`,
`ucAdvComp`, `ucEnvComp`), not native `PushComponent`/`EnvComponent`, adaptive corruptions, or ITM
UC [Canetti2020]; fixed `n = 2`, one session, static `Cset`, monolithic synchronous barriers and
abort activations, implicit authenticated broadcast, inline authenticated point-to-point channels,
and adversary-supplied challenge bit lists over local `fot Bool`, `(fHCom2Word, fMulOTWord)`, or
`(fHComAndWord, fMulOTWord)` (no hardness assumptions). Real/ideal fuels are
`ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (tA * randSFE2SimExtBound Cset)` (total
sampling-call `Machine.IsBounded` bounds omitted). Each endpoint compiles `F` once to `C` and
lifts pointwise zero-timeout bounds (private coins uncharged, equal-status refinements, exact
equality at `Finset.univ`), `Game.IndistinguishableWithin`, direct `dummyAdversary`
`Profile.execCut` witnesses, concrete/asymptotic `Profile.execCut` transfers (reply-cap floor `0`
for `OfHCom2`/`OfHComAnd`), and steadiness-free `IsPPT encBool` output laws.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFE2OfBitOT_fsfeRandPolyTime_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFE2OfHCom2_fsfeRandPolyTime_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFE2OfHComAnd_fsfeRandPolyTime_of_syncBarrier`:
  `UC.TypedPush` lifts of all three two-party randomized polynomial-time SFE endpoints.
* `Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_fsfeRandPolyTime_eq_fsfePolyTime`:
  exact `ucTypedPushSystem` recovery of deterministic `fsfePolyTime` when `wRand κ = 0` (all `n`,
  including `n = 0`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
* [O. Goldreich, *Foundations of Cryptography, Vol. 2*][Goldreich2004], Section 7.3.1, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM
open Computational (ConcreteProfile Profile Witness RuntimeBudget)
open scoped NNReal

/-! ### Shared transfer helpers -/

private abbrev SFE2Proto (NQ NR : Type) :=
  Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR
private abbrev SFE2IdealProto := SFE2Proto (SFEBackdoor 2) (SFEBackdoorReply 2)
private abbrev SFE2Sim (NQ NR : Type) :=
  Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) NQ) (RoutedNetR (SFEOutput (List Bool)) NR)
    (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
    (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))
private abbrev SFE2ExecAdv (NQ NR AdvQ AdvR : Type) :=
  ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR
private abbrev SFE2Env (AdvQ AdvR : Type) :=
  Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR

private theorem isExtQueryBounded_compSim_of_bound {NQ NR AdvQ AdvR : Type}
    {S : SFE2Sim NQ NR} {A : SFE2ExecAdv NQ NR AdvQ AdvR} {κ tA : ℕ} {Cset : Finset (Fin 2)}
    (hS : (S κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset))
    (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim S A) κ Cset).IsExtQueryBounded (tA * randSFE2SimExtBound Cset) := hA.comp hS

private theorem advantage_of_extBounded_dummy {NQ NR AdvQ AdvR : Type}
    {π : SFE2Proto NQ NR} {φ : SFE2IdealProto} {S : SFE2Sim NQ NR}
    {A : SFE2ExecAdv NQ NR AdvQ AdvR} {Cset : Finset (Fin 2)} {Z : SFE2Env AdvQ AdvR}
    {κ q : ℕ} {z : List Bool} {ε : ℝ≥0}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q)
    (hbound : ∀ (A' : SFE2ExecAdv NQ NR (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
        (RoutedNetR (SFEOutput (List Bool)) NR))
      (Z' : SFE2Env (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
        (RoutedNetR (SFEOutput (List Bool)) NR)),
      ProbOracleComp.IsQueryBounded (absorbAdversary Cset A' Z' κ z) q →
      advantage π φ A' (compSim S A') Cset Z' κ z ≤ ε) :
    advantage π φ A (compSim S A) Cset Z κ z ≤ ε := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  have h := hbound (dummyAdversary 2 _ _) (fun _ _ => prog) <| by
    rw [absorbAdversary_dummy]
    exact hprog.of_le fun u => by cases u <;> simp
  rw [advantage_compSim, absorbAdversary_dummy] at h
  exact hle.trans h

private theorem eval_exec_univ_eq {NQ NR AdvQ AdvR : Type} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)}
    {F : ℕ × List Bool → List Bool}
    (hexec : ∀ {AQ AR : Type} (A : SFE2ExecAdv (SFEBackdoor 2) (SFEBackdoorReply 2) AQ AR)
      (Cset : Finset (Fin 2)) (Z : SFE2Env AQ AR) (κ : ℕ) (z : List Bool),
      (UC.exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A Cset Z κ z).eval =
        (UC.exec (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol A Cset Z κ z).eval)
    (π : SFE2Proto NQ NR) (S : SFE2Sim NQ NR)
    (A : SFE2ExecAdv (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR) AdvQ AdvR)
    (Z : SFE2Env AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (UC.exec (compose (randSFEHybrid 2 wRand) π) A Finset.univ Z κ z).eval =
      (UC.exec (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
        (compSim (fullCorruptionSim (compose (randSFEHybrid 2 wRand) π)
          (compSim (randSFEHonestSim 2 wIn wRand) (hybridSim S))) A) Finset.univ Z κ z).eval :=
  (eval_exec_randSFECompose_eq C π S A Finset.univ Z κ z fun hne => absurd rfl hne).trans
    (hexec _ Finset.univ Z κ z)

private theorem typedPush_close_of_pull_close {NQ NR AdvQ AdvR : Type}
    {π : SFE2Proto NQ NR} {φ : SFE2IdealProto} {S : SFE2Sim NQ NR}
    {A : SFE2ExecAdv NQ NR AdvQ AdvR} {Cset : Finset (Fin 2)} {Z : SFE2Env AdvQ AdvR}
    (hS : ∀ κ, (S κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset))
    (hclose : Computational.Close (UC.exec π A Cset Z) (UC.exec φ (compSim S A) Cset Z))
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) :
    Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem φ (compSim S A) Cset Z κ) z (fuel₂ κ z)) :=
  typedPush_of_close_two_fuel hclose hZq hAq
    (fun κ => isExtQueryBounded_compSim_of_bound (hS κ) (hAq κ)) hf₁ hf₂

private theorem typedPush_call_indist_of_bound {NQ NR AdvQ AdvR : Type} {Resource : Type*}
    {π : SFE2Proto NQ NR} {φ : SFE2IdealProto} {S : SFE2Sim NQ NR} {A : SFE2ExecAdv NQ NR AdvQ AdvR}
    {Within : ℕ → Resource → UCTest 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR →
      Prop} {ε : ℕ → Resource → ℝ≥0} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hS : ∀ κ Cset, (S κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset))
    (hadv : ∀ κ r test, Within κ r test →
      advantage π φ A (compSim S A) test.corrupted test.env κ test.aux ≤ ε κ r)
    (hsuff : ∀ κ r test, Within κ r test → ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
      (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
      ucPullBridgeFuel bZ (tA * randSFE2SimExtBound test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
      (ucTypedPushGame φ (compSim S A) fuel₂) Within ε :=
  ucTypedPushGame_indistinguishableWithin hadv (fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩) (fun κ r test hw =>
      let ⟨bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, isExtQueryBounded_compSim_of_bound (hS κ _) hA, hf₂⟩)

private theorem typedPush_ctl_of_execCut {NQ NR AdvQ AdvR : Type}
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool} {err : ℕ → ℝ≥0}
    {C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)}
    {π : SFE2Proto NQ NR} {S : SFE2Sim NQ NR} {ctl : WordPort AdvQ AdvR}
    {net' : WordPort (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR)} (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hS : ∀ κ Cset, (S κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset)) (hneg : Negligible err)
    (hpt : ∀ {AQ AR : Type} (A : SFE2ExecAdv NQ NR AQ AR) (Cset : Finset (Fin 2))
      (Z : SFE2Env AQ AR) (κ : ℕ) (z : List Bool), advantage π
        (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol A (compSim S A) Cset Z κ z ≤ err κ)
    {src : Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    (htest : ∀ A Cset Z, src.tester A Cset Z → HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z)
    (hrt : ∀ A, src.Eligible ctl A → Computational.ConcreteWitness
      (ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0))
      (ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl (Profile.execCut (sfeFamilyPartyPort 2)
        (sfeBackPort 2) ctl (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol) (fun _ => 0))
      π (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol A (compSim S A) (fun _ b => b)
      (fun κ _ => err κ))
    (hppt : ∀ A, A.IsPPT net' ctl → AdversaryRequestCostBounded net' ctl A → ∀ Cset Z,
      Z.IsPPT (sfeFamilyPartyPort 2) ctl → HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
      IsPPT encBool (UC.exec π A Cset Z) ∧ IsPPT encBool (UC.exec
        (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol (compSim S A) Cset Z)) :
    let tgt := Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl
      (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
    let srcRT := ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0)
    let tgtRT := ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl tgt (fun _ => 0)
    (∀ A, src.Eligible ctl A → ∀ {κ : ℕ} {b : RuntimeBudget} {Cset : Finset (Fin 2)} {Z}
      {draw : Computational.Sampler}, srcRT.tester κ b A Cset Z draw →
      ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
        (∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z)) →
        (A κ Cset).IsExtQueryBounded tA →
        (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
        (∀ z ∈ (draw κ).eval.support,
          ucPullBridgeFuel (bZ z) (tA * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
        tgtRT.adversary (compSim S A) ∧ tgtRT.tester κ b (compSim S A) Cset Z draw ∧
          Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ) (ucTypedPushSampled
            (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol (compSim S A) Cset Z fuel₂ draw κ) ≤
            err κ) ∧ (∀ A, src.Eligible ctl A → tgt.Eligible ctl (compSim S A) ∧ ∀ Cset Z,
      src.Tests (sfeFamilyPartyPort 2) ctl A Cset Z →
      tgt.Tests (sfeFamilyPartyPort 2) ctl (compSim S A) Cset Z ∧
      ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
        (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
        Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z
          (fuel₁ κ z)) (fun κ z => TypedPush.exec (ucTypedPushSystem
            (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol (compSim S A) Cset Z κ) z
            (fuel₂ κ z))) ∧
    ∀ A, A.IsPPT net' ctl → AdversaryRequestCostBounded net' ctl A → ∀ Cset Z,
      Z.IsPPT (sfeFamilyPartyPort 2) ctl → HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
      ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
        (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
        IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
          IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
            (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol (compSim S A) Cset Z κ) z
            (fuel₂ κ z)) := by
  refine ⟨fun A hA κ b Cset Z draw hT bZ tA fuel₁ fuel₂ hZq hAq hf₁ hf₂ => ?_,
    fun A hA => ?_, fun A hA hcostA Cset Z hZ hcostZ bZ fuel₁ fuel₂ tA hZq hAq hf₁ hf₂ => ?_⟩
  · have hcw := hrt A hA
    refine ⟨hcw.eligible, hcw.carry κ b Cset Z draw hT, ?_⟩
    rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw hAq (fun z hz => ⟨bZ z, hZq z hz,
      hf₁ z hz⟩), ucTypedPushSampled_eq_sampled _ _ Cset Z fuel₂ draw
      (isExtQueryBounded_compSim_of_bound (hS κ Cset) hAq) (fun z hz => ⟨bZ z, hZq z hz, hf₂ z hz⟩)]
    exact hcw.bound κ b Cset Z draw hT
  · have hcw := hrt A hA
    refine ⟨hcw.eligible, fun Cset Z hZ => ⟨⟨hZ.1, execCap_fsfeRandPolyTime_of_eval hC
      (execCap_fsfeRandCircuitFamily_of_cost C hwOut.polynomiallyBounded hcw.eligible.1 Cset
        (htest A Cset Z hZ.2))⟩, fun hZq hAq hf₁ hf₂ => typedPush_close_of_pull_close
      (fun κ => hS κ Cset) (fun _ _ => negligible_of_le hneg fun κ =>
        Game.advantage_bind_le_of_support _ _ _ fun z _ => hpt A Cset Z κ z) hZq hAq hf₁ hf₂⟩⟩
  · obtain ⟨hpr, hpi⟩ := hppt A hA hcostA Cset Z hZ hcostZ
    exact ⟨isPPT_typedPush_of_eq hpr hZq hAq hf₁, isPPT_typedPush_of_eq hpi hZq
        (fun κ => isExtQueryBounded_compSim_of_bound (hS κ Cset) (hAq κ)) hf₂⟩

/-! ### Endpoint 1: two-party randomized polytime SFE over local ideal bit OT -/

/-- **Intermediate `UC.TypedPush` lift over local ideal bit OT**
(`_of_syncBarrier` stand-ins of `RandSFE.TwoParty` and `RandSFE.PolyTimeTwoParty`;
see module doc). -/
theorem exists_ucTypedPush_randSFE2OfBitOT_fsfeRandPolyTime_of_syncBarrier
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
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
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort ∧ (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFE2OfBitOTErr wIn wRand wOut C κ (q κ)) ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR) (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) (κ : ℕ)
        (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}, (Z κ z).IsQueryBounded bZ →
        (A κ Cset).IsExtQueryBounded tA → ucPullBridgeFuel bZ tA ≤ fuel₁ →
        ucPullBridgeFuel bZ (tA * randSFE2SimExtBound Cset) ≤ fuel₂ →
        let real := ucTypedPushSystem π A Cset Z κ
        let idl := ucTypedPushSystem ideal (compSim D A) Cset Z κ
        (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run idl z fuel₂).eval none = 0 ∧
          Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
            randSFE2OfBitOTErr wIn wRand wOut C κ (max tA 1 * bZ) ∧
          (((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) →
            Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
              authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
                (xorRandCircuit 2 wIn wRand wOut C)) κ) ∧
          (((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
            Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
              (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
                (xorRandCircuit 2 wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
          (Cset = Finset.univ →
            (TypedPush.exec real z fuel₁).eval = (TypedPush.exec idl z fuel₂).eval)) ∧
      (∀ {AdvQ AdvR : Type} {Resource : Type*}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR)
        {Within : ℕ → Resource → UCTest 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR →
          Prop} {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
        (∀ κ r test, Within κ r test → ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
          (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
          ucPullBridgeFuel bZ (tA * randSFE2SimExtBound test.corrupted) ≤ fuel₂ κ test.aux ∧
          (((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) ∨
            (absorbAdversary test.corrupted A test.env κ test.aux).IsQueryBounded (q κ r))) →
        Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
          (ucTypedPushGame ideal (compSim D A) fuel₂)
          Within (fun κ r => randSFE2OfBitOTErr wIn wRand wOut C κ (q κ r))) ∧
      Witness (sfeFamilyPartyPort 2) net (randSFE2OfBitOTExecCutSource net)
        (Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧ ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfBitOTExecCutSource ctl
        let tgt := Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        let tgtCall : ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
            (SFEBackdoor 2) (SFEBackdoorReply 2) AdvQ AdvR ℕ :=
          { adversary := tgt.Eligible ctl
            tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z }
        (∀ A, (randSFE2OfBitOTSource ctl).Eligible ctl A → ∀ {κ q : ℕ} {Cset : Finset (Fin 2)}
          {Z} {draw : Computational.Sampler}, (randSFE2OfBitOTExecCutCallSource ctl).tester κ q A
          Cset Z draw → ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z)) →
          (A κ Cset).IsExtQueryBounded tA →
          (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
          (∀ z ∈ (draw κ).eval.support,
            ucPullBridgeFuel (bZ z) (tA * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
          tgtCall.adversary (compSim D A) ∧ tgtCall.tester κ q (compSim D A) Cset Z draw ∧
            Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ)
              (ucTypedPushSampled ideal (compSim D A) Cset Z fuel₂ draw κ) ≤
              randSFE2OfBitOTErr wIn wRand wOut C κ q) ∧
        (∀ A, src.Eligible ctl A → (tgt.Eligible ctl (compSim D A)) ∧ ∀ Cset Z,
          src.Tests (sfeFamilyPartyPort 2) ctl A Cset Z →
          tgt.Tests (sfeFamilyPartyPort 2) ctl (compSim D A) Cset Z ∧
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
            Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z
              (fuel₁ κ z)) (fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z))) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A → ∀ Cset Z,
          Z.IsPPT (sfeFamilyPartyPort 2) ctl → HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
            IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z
              (fuel₁ κ z)) ∧ IsPPT encBool (fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) := by
  obtain ⟨C, hcode, hC, hπ, hneg, hpt, hexact, hdummy, hctl⟩ :=
    exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier hwIn hwRand hwOut hF
  have hexec := fun {AQ AR : Type} A Cset Z κ z =>
    eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime (C := C) (F := F) (AdvQ := AQ)
      (AdvR := AR) κ (hC κ) A Cset Z z
  have hS := isExtQueryBounded_randSFE2SimOfBitOT wIn wRand wOut C
  refine ⟨C, hcode, hC, hπ, hneg, ?_, ?_, hdummy, fun ctl => ?_⟩
  · intro AdvQ AdvR A Cset Z κ z bZ tA fuel₁ fuel₂ hZ hA hf₁ hf₂
    have hSA := isExtQueryBounded_compSim_of_bound (hS κ Cset) hA
    have hr := eval_exec_ucTypedPushSystem (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      A Cset Z κ z hZ hA hf₁
    have hi := eval_exec_ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z κ z hZ hSA hf₂
    refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hf₁,
      eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hSA hf₂, ?_, ?_, ?_, ?_⟩
    · rw [hr, hi]
      exact advantage_of_extBounded_dummy
        (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
        fun A' Z' hq' => hpt A' Cset Z' κ _ z hq'
    · intro hex
      rw [hr, hi]
      exact hexact A hex Z κ z
    · intro hiff
      rw [hr, hi]
      simpa only [advantage, hexec] using
        advantage_randSFE2OfBitOT_compSim_le_of_iff wIn wRand wOut C A hiff Z κ z
    · intro hu
      subst hu
      rw [hr, hi]
      exact eval_exec_univ_eq hexec (maliciousGMW2CircuitFamilyProtocolOfBitOT
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C))
        (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C)) A Z κ z
  · intro AdvQ AdvR Resource A Within q fuel₁ fuel₂ hsuff
    refine typedPush_call_indist_of_bound hS (fun κ r test hw => ?_) fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, hf₁, hf₂, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁, hf₂⟩
    obtain ⟨_, _, _, _, _, _, hq⟩ := hsuff κ r test hw
    exact hq.elim
      (fun hex => (hexact A hex test.env κ test.aux).trans (le_add_of_nonneg_right zero_le))
      fun hqb => advantage_of_extBounded_dummy hqb fun A' Z' hq' =>
        hpt A' test.corrupted Z' κ (q κ r) test.aux hq'
  · obtain ⟨_, _, hwit, hppt⟩ := hctl ctl
    refine ⟨fun A hA κ q Cset Z draw hT bZ tA fuel₁ fuel₂ hZq hAq hf₁ hf₂ => ?_,
      fun A hA => ?_, fun A hA hcostA Cset Z hZ hcostZ bZ fuel₁ fuel₂ tA hZq hAq hf₁ hf₂ => ?_⟩
    · obtain ⟨_, _, hcw⟩ := hwit A hA
      refine ⟨hcw.eligible, hcw.carry κ q Cset Z draw hT, ?_⟩
      rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw hAq
          (fun z hz => ⟨bZ z, hZq z hz, hf₁ z hz⟩),
        ucTypedPushSampled_eq_sampled _ _ Cset Z fuel₂ draw
          (isExtQueryBounded_compSim_of_bound (hS κ Cset) hAq)
          (fun z hz => ⟨bZ z, hZq z hz, hf₂ z hz⟩)]
      exact hcw.bound κ q Cset Z draw hT
    · obtain ⟨w, _, _⟩ := hwit A hA
      exact ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ =>
        typedPush_close_of_pull_close (fun κ => hS κ Cset) (w.close Cset Z hZ) hZq hAq hf₁ hf₂⟩⟩
    · obtain ⟨hpr, hpi⟩ := hppt A hA hcostA Cset Z hZ hcostZ
      exact ⟨isPPT_typedPush_of_eq hpr hZq hAq hf₁, isPPT_typedPush_of_eq hpi hZq
          (fun κ => isExtQueryBounded_compSim_of_bound (hS κ Cset) (hAq κ)) hf₂⟩

/-! ### Endpoint 2: two-party randomized polytime SFE over `fHCom2Word` and `fMulOTWord` -/

/-- **Intermediate `UC.TypedPush` lift over ideal `fHCom2Word` and `fMulOTWord`**
(`_of_syncBarrier` stand-ins; see module doc). -/
theorem exists_ucTypedPush_randSFE2OfHCom2_fsfeRandPolyTime_of_syncBarrier
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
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
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort ∧
      Negligible (randSFE2OfHCom2Err wIn wRand wOut C) ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR) (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) (κ : ℕ)
        (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}, (Z κ z).IsQueryBounded bZ →
        (A κ Cset).IsExtQueryBounded tA → ucPullBridgeFuel bZ tA ≤ fuel₁ →
        ucPullBridgeFuel bZ (tA * randSFE2SimExtBound Cset) ≤ fuel₂ →
        let real := ucTypedPushSystem π A Cset Z κ
        let idl := ucTypedPushSystem ideal (compSim D A) Cset Z κ
        (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run idl z fuel₂).eval none = 0 ∧
          Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
            randSFE2OfHCom2Err wIn wRand wOut C κ ∧ (((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
            Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
              (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
                (xorRandCircuit 2 wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
          (Cset = Finset.univ →
            (TypedPush.exec real z fuel₁).eval = (TypedPush.exec idl z fuel₂).eval)) ∧
      (∀ {AdvQ AdvR : Type} {Resource : Type*}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR)
        {Within : ℕ → Resource → UCTest 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR →
          Prop} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}, (∀ κ r test, Within κ r test →
          ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
            (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
            ucPullBridgeFuel bZ (tA * randSFE2SimExtBound test.corrupted) ≤ fuel₂ κ test.aux) →
        Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
          (ucTypedPushGame ideal (compSim D A) fuel₂)
          Within (fun κ _ => randSFE2OfHCom2Err wIn wRand wOut C κ)) ∧
      Witness (sfeFamilyPartyPort 2) net (randSFE2OfHCom2ExecCutSource net)
        (Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧ ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfHCom2ExecCutSource ctl
        let tgt := Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        let srcRT := ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0)
        let tgtRT := ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl tgt (fun _ => 0)
        (∀ A, src.Eligible ctl A → ∀ {κ : ℕ} {b : RuntimeBudget} {Cset : Finset (Fin 2)} {Z}
          {draw : Computational.Sampler}, srcRT.tester κ b A Cset Z draw →
          ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z)) →
            (A κ Cset).IsExtQueryBounded tA →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
            (∀ z ∈ (draw κ).eval.support,
              ucPullBridgeFuel (bZ z) (tA * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
            tgtRT.adversary (compSim D A) ∧ tgtRT.tester κ b (compSim D A) Cset Z draw ∧
              Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ)
                (ucTypedPushSampled ideal (compSim D A) Cset Z fuel₂ draw κ) ≤
                randSFE2OfHCom2Err wIn wRand wOut C κ) ∧
        (∀ A, src.Eligible ctl A → tgt.Eligible ctl (compSim D A) ∧ ∀ Cset Z,
          src.Tests (sfeFamilyPartyPort 2) ctl A Cset Z →
          tgt.Tests (sfeFamilyPartyPort 2) ctl (compSim D A) Cset Z ∧
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
            Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z
              (fuel₁ κ z)) (fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z))) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A → ∀ Cset Z,
          Z.IsPPT (sfeFamilyPartyPort 2) ctl → HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
            IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z
              (fuel₁ κ z)) ∧ IsPPT encBool (fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) := by
  obtain ⟨C, hcode, hC, hπ, hneg, hpt, hdummy, hctl⟩ :=
    exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier hwIn hwRand hwOut hF
  have hexec := fun {AQ AR : Type} A Cset Z κ z =>
    eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime (C := C) (F := F) (AdvQ := AQ)
      (AdvR := AR) κ (hC κ) A Cset Z z
  have hS := isExtQueryBounded_randSFE2SimOfHCom2 wIn wRand wOut C
  refine ⟨C, hcode, hC, hπ, hneg, ?_, ?_, hdummy, fun ctl => ?_⟩
  · intro AdvQ AdvR A Cset Z κ z bZ tA fuel₁ fuel₂ hZ hA hf₁ hf₂
    have hSA := isExtQueryBounded_compSim_of_bound (hS κ Cset) hA
    have hr := eval_exec_ucTypedPushSystem (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      A Cset Z κ z hZ hA hf₁
    have hi := eval_exec_ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (compSim (randSFE2SimOfHCom2 wIn wRand wOut C) A) Cset Z κ z hZ hSA hf₂
    refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hf₁,
      eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hSA hf₂, ?_, ?_, ?_⟩
    · rw [hr, hi]
      exact hpt A Cset Z κ z
    · intro hiff
      rw [hr, hi]
      simpa only [advantage, hexec] using
        advantage_randSFE2OfHCom2_compSim_le_of_iff wIn wRand wOut C A hiff Z κ z
    · intro hu
      subst hu
      rw [hr, hi]
      exact eval_exec_univ_eq hexec
        (maliciousGMW2CircuitFamilyProtocolOfHCom2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))
        (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C)) A Z κ z
  · intro AdvQ AdvR Resource A Within fuel₁ fuel₂ hsuff
    exact typedPush_call_indist_of_bound hS
      (fun κ _ test _ => hpt A test.corrupted test.env κ test.aux) hsuff
  · obtain ⟨_, _, _, hrt, hppt⟩ := hctl ctl
    exact typedPush_ctl_of_execCut hwOut hC hS hneg hpt (fun _ _ _ h => h) hrt hppt

/-! ### Endpoint 3: two-party randomized polytime SFE over `fHComAndWord` and `fMulOTWord` -/

/-- **Intermediate `UC.TypedPush` lift over ideal `fHComAndWord` and `fMulOTWord`**
(`_of_syncBarrier` stand-ins; see module doc), plus exact equality on equal status. -/
theorem exists_ucTypedPush_randSFE2OfHComAnd_fsfeRandPolyTime_of_syncBarrier
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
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
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort ∧
      Negligible (randSFE2OfHComAndErr wIn wRand wOut C) ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR) (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) (κ : ℕ)
        (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}, (Z κ z).IsQueryBounded bZ →
        (A κ Cset).IsExtQueryBounded tA → ucPullBridgeFuel bZ tA ≤ fuel₁ →
        ucPullBridgeFuel bZ (tA * randSFE2SimExtBound Cset) ≤ fuel₂ →
        let real := ucTypedPushSystem π A Cset Z κ
        let idl := ucTypedPushSystem ideal (compSim D A) Cset Z κ
        (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run idl z fuel₂).eval none = 0 ∧
          Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
            randSFE2OfHComAndErr wIn wRand wOut C κ ∧ (((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
            (TypedPush.exec real z fuel₁).eval = (TypedPush.exec idl z fuel₂).eval)) ∧
      (∀ {AdvQ AdvR : Type} {Resource : Type*}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR) {Within : ℕ → Resource →
          UCTest 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
        {fuel₁ fuel₂ : ℕ → List Bool → ℕ}, (∀ κ r test, Within κ r test →
          ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
            (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
            ucPullBridgeFuel bZ (tA * randSFE2SimExtBound test.corrupted) ≤ fuel₂ κ test.aux) →
        Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
          (ucTypedPushGame ideal (compSim D A) fuel₂)
          Within (fun κ _ => randSFE2OfHComAndErr wIn wRand wOut C κ)) ∧
      Witness (sfeFamilyPartyPort 2) net (randSFE2OfHComAndExecCutSource net)
        (Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧ ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfHComAndExecCutSource ctl
        let tgt := Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        let srcRT := ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0)
        let tgtRT := ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl tgt (fun _ => 0)
        (∀ A, src.Eligible ctl A → ∀ {κ : ℕ} {b : RuntimeBudget} {Cset : Finset (Fin 2)} {Z}
          {draw : Computational.Sampler}, srcRT.tester κ b A Cset Z draw →
          ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z)) →
            (A κ Cset).IsExtQueryBounded tA →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
            (∀ z ∈ (draw κ).eval.support,
              ucPullBridgeFuel (bZ z) (tA * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
            tgtRT.adversary (compSim D A) ∧ tgtRT.tester κ b (compSim D A) Cset Z draw ∧
              Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ)
                (ucTypedPushSampled ideal (compSim D A) Cset Z fuel₂ draw κ) ≤
                randSFE2OfHComAndErr wIn wRand wOut C κ) ∧
        (∀ A, src.Eligible ctl A → tgt.Eligible ctl (compSim D A) ∧ ∀ Cset Z,
          src.Tests (sfeFamilyPartyPort 2) ctl A Cset Z →
          tgt.Tests (sfeFamilyPartyPort 2) ctl (compSim D A) Cset Z ∧
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
            Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z
              (fuel₁ κ z)) (fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z))) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A → ∀ Cset Z,
          Z.IsPPT (sfeFamilyPartyPort 2) ctl → HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFE2SimExtBound Cset) ≤ fuel₂ κ z) →
            IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z
              (fuel₁ κ z)) ∧ IsPPT encBool (fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) := by
  obtain ⟨C, hcode, hC, hπ, hneg, heq, hpt, hdummy, hctl⟩ :=
    exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier hwIn hwRand hwOut hF
  have hS := isExtQueryBounded_randSFE2SimOfHComAnd wIn wRand wOut C
  refine ⟨C, hcode, hC, hπ, hneg, ?_, ?_, hdummy, fun ctl => ?_⟩
  · intro AdvQ AdvR A Cset Z κ z bZ tA fuel₁ fuel₂ hZ hA hf₁ hf₂
    have hSA := isExtQueryBounded_compSim_of_bound (hS κ Cset) hA
    have hr := eval_exec_ucTypedPushSystem (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      A Cset Z κ z hZ hA hf₁
    have hi := eval_exec_ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (compSim (randSFE2SimOfHComAnd wIn wRand wOut C) A) Cset Z κ z hZ hSA hf₂
    refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hf₁,
      eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hSA hf₂, ?_, ?_⟩
    · rw [hr, hi]
      exact hpt A Cset Z κ z
    · intro hiff
      rw [hr, hi]
      exact heq A hiff Z κ z
  · intro AdvQ AdvR Resource A Within fuel₁ fuel₂ hsuff
    exact typedPush_call_indist_of_bound hS
      (fun κ _ test _ => hpt A test.corrupted test.env κ test.aux) hsuff
  · obtain ⟨_, _, _, hrt, hppt⟩ := hctl ctl
    exact typedPush_ctl_of_execCut hwOut hC hS hneg hpt (fun _ _ _ h => h) hrt hppt

/-! ### Zero-tape deterministic recovery in `UC.TypedPush` -/

/-- Exact `ucTypedPushSystem` recovery of deterministic `fsfePolyTime` whenever `wRand κ = 0`,
for every party count `n` (including `n = 0`). -/
theorem eval_exec_ucTypedPushSystem_fsfeRandPolyTime_eq_fsfePolyTime
    {n : ℕ} {wIn wRand wOut : ℕ → ℕ} (F : ℕ × List Bool → List Bool) {κ : ℕ}
    (hwRand : wRand κ = 0) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) {bZ tA fuel : ℕ} (hZ : (Z κ z).IsQueryBounded bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
        A Cset Z κ) z fuel).eval = (TypedPush.exec
      (ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol A Cset Z κ) z fuel).eval := by
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuel,
    eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuel]
  exact eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F hwRand A Cset Z z

/-! ### Closed non-vacuity and separation instances -/

private def xorCoin2 : ℕ × List Bool → List Bool :=
  fun (_, xs) => [xs.getD 0 false ^^ xs.getD 1 false ^^ xs.getD 2 false]

private theorem computableInPolyTime_xorCoin2 :
    ComputableInPolyTime xorCoin2 (encProd encUnary encBits) encBits := by
  unfold xorCoin2
  polytime

/-- Non-vacuity for the bit-OT endpoint at `xorCoin2` (`w = 1`, `Cset = {1}`): exact bounds,
sharpness, carried `ExecCap`, `Close`, both `IsPPT encBool` laws, `4`-step refutation, and
reversed timeout separations (`4` at `Finset.univ` vs. `6` and `7` at `{1}`). -/
private example (z : List Bool) :
    let w : ℕ → ℕ := fun _ => 1
    randSFE2SimExtBound (∅ : Finset (Fin 2)) = 2 ∧ randSFE2SimExtBound ({1} : Finset (Fin 2)) = 6 ∧
      randSFE2SimExtBound (Finset.univ : Finset (Fin 2)) = 0 ∧
      ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
        let π := randSFE2ProtocolOfBitOT w w w C
        let F := (fsfeRandPolyTime 2 w w w xorCoin2).toProtocol
        let D := randSFE2SimOfBitOT w w w C
        let A := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ)
          (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfBitOTNetR)
        let Z : SFE2Env _ _ := fun _ _ => pure true
        let qA : RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ :=
          randSFE2OuterQ (NQ := HComMulOfBitOTRealQ) .abort
        let rE κ z' := TypedPush.exec (ucTypedPushSystem π A {1} Z κ) z' 1
        let iE κ z' := TypedPush.exec (ucTypedPushSystem F (compSim D A) {1} Z κ) z' 1
        let adv Cset f := Game.advantage
          (TypedPush.exec (ucTypedPushSystem π A Cset (pushProbeEnv qA) 0) z f).eval
          (TypedPush.exec (ucTypedPushSystem F D Cset (pushProbeEnv qA) 0) z f).eval
        ¬ (D 0 {1}).IsExtQueryBounded 5 ∧
          (Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) randSFE2OfBitOTRealNetPort
            F).Tests (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort (compSim D A) {1} Z ∧
          Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE ∧
          ¬ Game.IndistinguishableWithin (ucTypedPushGame π A fun _ _ => 4) (ucGame F D)
            (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
          adv Finset.univ 4 = 1 ∧ adv {1} 6 = 1 ∧ adv {1} 7 = 0 := by
  intro w
  let hw : ComputableInPolyTime w encUnary encUnary := .const 1
  obtain ⟨C1, _, _, _, _, _, _, _, hctl1⟩ :=
    exists_ucTypedPush_randSFE2OfBitOT_fsfeRandPolyTime_of_syncBarrier.{0} hw hw hw
      computableInPolyTime_xorCoin2
  let Z0 : SFE2Env (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfBitOTNetR) := fun _ _ => pure true
  have hZq (κ : ℕ) (z' : List Bool) : (Z0 κ z').IsQueryBounded 0 := .pure true 0
  have hDq (κ : ℕ) : (dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfBitOTNetR) κ {1}).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  obtain ⟨_, hwit1, hppt1⟩ := hctl1 randSFE2OfBitOTRealNetPort
  have hD1 : (randSFE2OfBitOTExecCutSource randSFE2OfBitOTRealNetPort).Eligible
      randSFE2OfBitOTRealNetPort (dummyAdversary 2 _ _) :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  have hZ1 : Z0.IsPPT (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort :=
    (ComputableInPolyTime.const true).isOraclePPTOn
  have hb1 : randSFE2SimExtBound ({1} : Finset (Fin 2)) = 6 := by decide
  have hf2 (_ : ℕ) (_ : List Bool) : ucPullBridgeFuel 0 (1 * randSFE2SimExtBound ({1} : Finset
      (Fin 2))) ≤ 1 := hb1 ▸ by decide
  let hcz : HasPolyRequestCost (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort Z0 :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  obtain ⟨hT1, hcl1⟩ := (hwit1 _ hD1).2 {1} Z0 ⟨hZ1, hcz⟩
  obtain ⟨hpr1, hpi1⟩ := hppt1 _ hD1.1 hD1.2.requestCostBounded {1} Z0 hZ1 hcz
    (fuel₁ := fun _ _ => 1) (fuel₂ := fun _ _ => 1) hZq hDq (fun _ _ => by decide) hf2
  let qA : RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ :=
    randSFE2OuterQ (NQ := HComMulOfBitOTRealQ) .abort
  obtain ⟨_, _, hu1⟩ :=
    eval_run_ucTypedPushSystem_randSFE2OfBitOT_univ_probe_threshold w w w C1 xorCoin2 qA 1 0 z
  have hpr : repeatPushProbeEnv (n := 2) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (AdvR := RoutedNetR (SFEOutput (List Bool)) RandSFE2OfBitOTNetR) qA 1 = pushProbeEnv qA := by
    funext _ _
    simp only [repeatPushProbeEnv, pushProbeEnv, bind_pure_comp]
  obtain ⟨_, _, ha1⟩ := eval_run_ucTypedPushSystem_randSFE2OfBitOT_abort_threshold
    w w w C1 xorCoin2 (Cset := {1}) (by decide) (by decide) 0 z
  refine ⟨by decide, hb1, by decide, C1,
    not_isExtQueryBounded_randSFE2SimOfBitOT_five w w w C1 (by decide) (by decide) (by decide),
    hT1, hcl1 (fuel₁ := fun _ _ => 1) (fuel₂ := fun _ _ => 1) hZq hDq (fun _ _ => by decide) hf2,
    hpr1, hpi1, not_ucTypedPushGame_indistinguishableWithin_four _ _ _ (Within := fun _ (_ : Unit)
      _ => True) (ε := fun _ _ => (1 / 2 : ℝ≥0)) (κ := 0) (r := ()) (C := {1}) (q := qA) (z := z)
      trivial (by norm_num), ?_, (ha1 6 6 (by decide)).trans (ite_eq_left (by decide)),
    (ha1 7 7 (by decide)).trans (ite_eq_right (by decide))⟩
  dsimp only
  rw [← hpr]
  exact (hu1 4 4 (by decide)).trans (ite_eq_left (by decide))

/-- Non-vacuity for `OfHCom2` and `OfHComAnd` at `xorCoin2` (`w = 1`, `Cset = {1}`). -/
private example :
    let w : ℕ → ℕ := fun _ => 1
    let F := (fsfeRandPolyTime 2 w w w xorCoin2).toProtocol
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
      ¬ (randSFE2SimOfHCom2 w w w C 0 {1}).IsExtQueryBounded 5 ∧
        (Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) randSFE2OfHCom2RealNetPort F).Tests
          (sfeFamilyPartyPort 2) randSFE2OfHCom2RealNetPort
          (compSim (randSFE2SimOfHCom2 w w w C) (dummyAdversary 2 _ _)) {1}
          (fun _ _ => pure true)) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
      ¬ (randSFE2SimOfHComAnd w w w C 0 {1}).IsExtQueryBounded 5 ∧
        (Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) randSFE2OfHComAndRealNetPort
          F).Tests (sfeFamilyPartyPort 2) randSFE2OfHComAndRealNetPort
          (compSim (randSFE2SimOfHComAnd w w w C) (dummyAdversary 2 _ _)) {1}
          (fun _ _ => pure true)) := by
  intro w F
  let hw : ComputableInPolyTime w encUnary encUnary := .const 1
  obtain ⟨C2, _, _, _, _, _, _, _, hctl2⟩ :=
    exists_ucTypedPush_randSFE2OfHCom2_fsfeRandPolyTime_of_syncBarrier.{0} hw hw hw
      computableInPolyTime_xorCoin2
  obtain ⟨C3, _, _, _, _, _, _, _, hctl3⟩ :=
    exists_ucTypedPush_randSFE2OfHComAnd_fsfeRandPolyTime_of_syncBarrier.{0} hw hw hw
      computableInPolyTime_xorCoin2
  exact ⟨⟨C2, not_isExtQueryBounded_randSFE2SimOfHCom2_five w w w C2 (by decide) (by decide)
      (by decide), (((hctl2 _).2.1 _ ⟨Adversary.isPPT_dummyAdversary 2 _,
      steadyAdversaryAdmissible_dummy 2 _⟩).2 {1} (fun _ _ => pure true)
      ⟨(ComputableInPolyTime.const true).isOraclePPTOn,
        ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩⟩).1⟩,
    ⟨C3, not_isExtQueryBounded_randSFE2SimOfHComAnd_five w w w C3 (by decide) (by decide)
      (by decide), (((hctl3 _).2.1 _ ⟨Adversary.isPPT_dummyAdversary 2 _,
      steadyAdversaryAdmissible_dummy 2 _⟩).2 {1} (fun _ _ => pure true)
      ⟨(ComputableInPolyTime.const true).isOraclePPTOn,
        ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩⟩).1⟩⟩

end Cslib.Crypto.Protocols.UC
