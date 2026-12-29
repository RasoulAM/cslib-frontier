/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Compose
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform circuit-family malicious GMW over Dolev–Strong

Original intermediate step of `#1212`, not an OT-only realization. The authenticated subroutine
runs Dolev–Strong instead of ideal broadcast. Expanding it inside the outer circuit evaluator
leaves local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord` and pairwise `fHComMulWord`;
there is no shared `HybridState.pub` transcript or hardness assumption. The synchronous
`AuthGMWNetQ.finalizeWire` barrier (direct corruption test and implicit input-owner relay) and
`Finset.Nonempty`-gated `AuthGMWNetQ.abort` remain. This single-session, static-corruption,
pull-based word-port model is not interactive Turing machine UC. Neither unrestricted
`Computational.Realizes` nor `Computational.BoundedEmulation` follows.

## Main results

* `maliciousGMWCircuitFamilyOfDolevStrong_emulatesOn_admissible_of_syncBarrier_of_card_le`
  and `maliciousGMWCircuitFamilyOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le`
  target `fsfeCircuitFamily` at fixed `n ≥ 1` and `t` (`#5285`); the strict-PPT constants can be
  exponential in `n * (t + 2)`. Only the input width (unary) and circuit code need uniformity.
  General adversaries must be `SteadyAdversaryAdmissible` (`#5293`). The capped version also
  requires `HasPolyRequestCost` over every reply sequence (`#10521`). Both concrete versions
  preserve the runtime budget of the tester and sampler only, with reply floor zero (`#11047`).
* `advantage_maliciousGMWCircuitFamilyOfDolevStrong_compSim_le` needs no efficiency premises.
  The outer hybrid is exact, so only the authenticated subroutine contributes error. Its bound
  requires at most `t` corruptions or full corruption, unlike the all-sets premise of
  `MaliciousGMWCircuitFamilySteadySpec`. The real cap and closed execution laws need neither this
  threshold nor steadiness. The objectives of `#1212`, `#5285`, `#5293` and `#10521` remain open.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability DolevStrong Turing.MultiTapeTM
open scoped NNReal

/-- Routed SFE port with the outer unit channel and the authenticated Dolev–Strong network. -/
noncomputable abbrev maliciousGMWCircuitFamilyOfDolevStrongRealNetPort (n : ℕ) [NeZero n] :=
  maliciousGMWCircuitFamilyComposeRealNetPort n (authGMWOfDolevStrongRealNetPort n)

section Pointwise

variable (n t : ℕ) (wIn wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  {Q R : Type} (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R)
  (D : Finset (Fin n)) (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
  (κ : ℕ) (z : List Bool)

/-- Circuit evaluation using the synchronous authenticated protocol at the family wire capacity. -/
@[expose] def maliciousGMWCircuitFamilyProtocolOfDolevStrong :=
  maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C (authGMWWordProtocolOfDolevStrong n t)

/-- Straight-line simulator fixed before the corruption set, environment and sampler. -/
@[expose] def maliciousGMWCircuitFamilySimOfDolevStrong :=
  maliciousGMWCircuitFamilyComposeSim n wIn wOut C (authGMWWordSimOfDolevStrong n t)

/-- Expose the local synchronous signature slot under both compositions, even above threshold. -/
theorem eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrong_eq_compose :
    let cap := gmwCircuitFamilyCap n wIn wOut C
    (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C) A D Z κ z).eval =
      (exec (compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
        (composeHetFamily (authGMWHybridWordOfBC n cap)
          (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
            (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
              (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
            (authGMWSubFamilyWord n cap)))) A D Z κ z).eval := by
  dsimp only
  rw [exec_eq_exec_dummy, maliciousGMWCircuitFamilyProtocolOfDolevStrong,
    maliciousGMWCircuitFamilyComposeProtocol, exec_compose_dummy,
    eval_exec_authGMWWordProtocolOfDolevStrong_eq_compose, ← exec_compose_dummy,
    ← exec_eq_exec_dummy]

/-- Synchronous-barrier step of `#1212`: pointwise statistical bound for any circuit family,
adversary and tester, including `n = 0`. Full corruption is allowed even if `t < n`. -/
theorem advantage_maliciousGMWCircuitFamilyOfDolevStrong_compSim_le
    (hD : D.card ≤ t ∨ D = Finset.univ) :
    advantage (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C) A) D Z κ z ≤
      (gmwCircuitFamilyCap n wIn wOut C κ : ℝ≥0) *
        ((D.card * (n - D.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (advantage_compSim ..).trans_le
    ((advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C
      (authGMWWordProtocolOfDolevStrong n t) (authGMWWordSimOfDolevStrong n t) D _ κ z).trans_le
      (advantage_authGMWWordOfDolevStrong_compSim_le t _ (dummyAdversary n _ _) hD _ κ z))

/-- Exact simulation when no honest-corrupt pair exists, in particular for every `n ≤ 1`. -/
theorem eval_exec_maliciousGMWCircuitFamilyOfDolevStrong_eq_of_empty_or_univ
    (hD : D = ∅ ∨ D = Finset.univ) :
    (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C) A D Z κ z).eval =
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C) A) D Z κ z).eval := by
  have h := advantage_maliciousGMWCircuitFamilyOfDolevStrong_compSim_le n t wIn wOut C A D Z κ z
    (hD.imp_left fun h => by simp [h])
  apply Game.advantage_eq_zero_iff.mp
  apply nonpos_iff_eq_zero.mp
  refine h.trans ?_
  rcases hD with rfl | rfl
  · simp
  · simp

/-- Zero- and single-party exactness for all thresholds and corruption sets. -/
theorem eval_exec_maliciousGMWCircuitFamilyOfDolevStrong_eq_of_le_one (hn : n ≤ 1) :
    (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C) A D Z κ z).eval =
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C) A) D Z κ z).eval :=
  eval_exec_maliciousGMWCircuitFamilyOfDolevStrong_eq_of_empty_or_univ n t wIn wOut C A D Z κ z
    ((card_le_pred_or_eq_univ D).imp_left fun h => Finset.card_eq_zero.mp (by omega))

end Pointwise

variable (n t : ℕ) [NeZero n] {Q R : Type} (ctl : WordPort Q R)

/-- Steady real adversaries and static threshold testers, with the full-corruption exception. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfDolevStrongThresholdSource :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R :=
  { maliciousGMWCircuitFamilySteadySource n (authGMWOfDolevStrongRealNetPort n) ctl with
    tester := fun _ D _ => D.card ≤ t ∨ D = Finset.univ }

/-- Strengthen the threshold tester by a total request-cost bound for `Profile.execCut`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource :=
  (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource n t ctl).andTester fun _ _ Z =>
    HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z

/-- The dummy adversary is eligible in both threshold profiles, including at `t = 0`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongThresholdSource_eligible_dummy :
    (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource n t
      (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n)).Eligible
      (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n) (dummyAdversary n _ _) :=
  maliciousGMWCircuitFamilySteadySource_eligible_dummy n (authGMWOfDolevStrongRealNetPort n)

variable {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
include hwIn hC

/-- Uniform strict PPT of the synchronous protocol for fixed party count and threshold. -/
theorem maliciousGMWCircuitFamilyProtocolOfDolevStrong_isPPT :
    (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongRealNetPort n)) :=
  maliciousGMWCircuitFamilyComposeProtocol_isPPT n C hwIn hC
    (authGMWWordProtocolOfDolevStrong_isPPT n t
      (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC))

/-- Uniform strict PPT of the simulator without a corruption threshold premise. -/
theorem maliciousGMWCircuitFamilySimOfDolevStrong_isPPT :
    (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n) :=
  maliciousGMWCircuitFamilyComposeSim_isPPT n C hwIn hC
    (authGMWWordSimOfDolevStrong_isPPT n t (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC))

/-- Uniform strict-PPT compilation of steady adversaries (`#5293`). -/
theorem isPPT_compSim_maliciousGMWCircuitFamilySimOfDolevStrong
    (hA : SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n) ctl A) :
    (compSim (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (maliciousGMWCircuitFamilySimOfDolevStrong_isPPT n t C hwIn hC)

/-- Synchronous threshold step of `#1212`: a fixed simulator at unchanged tester/sampler budget,
with a global bound independent of the environment's number of calls (uncapped, `#10521`). -/
theorem maliciousGMWCircuitFamilyOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    (hA : (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilySimOfDolevStrong n t ctl C hwIn hC hA.2,
    trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ D Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWCircuitFamilyOfDolevStrong_compSim_le n t wIn wOut C A D Z κ z h.1).trans
      (corruptErr_le_authGMWWordErr _ D κ)

/-- Synchronous threshold step of `#1212`: uncapped concrete emulation for steady adversaries. -/
theorem maliciousGMWCircuitFamilyOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    n t ctl C hwIn hC hA⟩

/-- Synchronous threshold step of `#1212` and `#10521`: the same error and budget with ideal
execution caps carried from the request-cost condition. No real or ideal cap is assumed. -/
theorem maliciousGMWCircuitFamilyOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    (hA : (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) (fun _ => 0))
      (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ) := by
  have w := maliciousGMWCircuitFamilyOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    n t ctl C hwIn hC hA
  exact ⟨w.eligible, fun _ _ D _ _ ⟨⟨_, hc⟩, hr⟩ =>
    ⟨execCap_fsfeCircuitFamily_of_cost n C (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
      w.eligible.1 D hc, hr⟩,
    fun κ b D Z draw ⟨⟨hd, _⟩, hr⟩ => w.bound κ b D Z draw ⟨hd, hr⟩⟩

/-- Synchronous threshold step of `#1212`: concrete emulation with request-cost-bounded testers
and an execution-capped ideal target (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) (fun _ => 0))
      (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_,
    maliciousGMWCircuitFamilyOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
      n t ctl C hwIn hC hA⟩

/-- Synchronous threshold step of `#1212`: asymptotic emulation, steady adversaries and uncapped
strict-PPT testers (`#5293`, `#10521`); not unrestricted UC. -/
theorem maliciousGMWCircuitFamilyOfDolevStrong_emulatesOn_admissible_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyTarget n Q R)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  (maliciousGMWCircuitFamilyOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le
    n t ctl C hwIn hC).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-- Synchronous threshold step of `#1212`: steady adversaries, request-cost-bounded testers and
ideal execution caps (`#10521`); not unrestricted UC. -/
theorem maliciousGMWCircuitFamilyOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
    : Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  (maliciousGMWCircuitFamilyOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le
    n t ctl C hwIn hC).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

variable {ctl}
  (hA : A.IsPPT (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n) ctl)
  (hc : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n) ctl A)
  (D : Finset (Fin n)) {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
include hA hc

/-- Real cap for every corruption set, with no steadiness or environment PPT requirement. -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfDolevStrong_of_cost
    (hz : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongRealNetPort n)) ctl
      (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C) A D Z :=
  execCap_sfeFamily_of_cost n (maliciousGMWCircuitFamilyProtocolOfDolevStrong_isPPT n t C hwIn hC)
    hA hc D hz

variable (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
  (hcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
include hZ hcost

/-- Untruncated real output law in `(1^κ, z)` for all corruption sets, without steadiness. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrong_of_cost :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C) A D Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n (maliciousGMWCircuitFamilyProtocolOfDolevStrong_isPPT
    n t C hwIn hC) hA hc D hZ hcost

/-- Untruncated ideal output law in `(1^κ, z)` for all corruption sets, absorbing even a non-steady
adversary into the environment rather than requiring the composed simulator to be strict PPT. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrong_of_cost :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C) A) D Z κ z) :=
  isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost n C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hC
    (maliciousGMWCircuitFamilySimOfDolevStrong_isPPT n t C hwIn hC) hA hc D hZ hcost

end Cslib.Crypto.Protocols.UC

end
