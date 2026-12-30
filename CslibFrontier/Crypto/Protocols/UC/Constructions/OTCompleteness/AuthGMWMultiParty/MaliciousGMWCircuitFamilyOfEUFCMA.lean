/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBCBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW from EUF-CMA Signatures and Bit OT

Library-original construction in the static-corruption word-port UC model (background context:
`#1212` and `#5285`; no external source endpoint is claimed). The protocol
`maliciousGMWCircuitFamilyProtocolOfEUFCMA` emulates `fsfeCircuitFamily` (under the retained
synchronous barriers and corruption threshold below) from local ideal bit OT
`fot Bool` over a synchronous network with per-session round-`0` key registration. It replaces both
ideal broadcasts `fMultiBCWord` of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` by Dolev–Strong
broadcast [DolevStrong1983] over real signatures, `DolevStrong.multiDSWordProtocolOfEUFCMA`, so
neither ideal broadcast nor the ideal signature functionality `fMultiSyncSigWord` remains.

The straight-line simulator is fixed before the adversary. For static corruption sets `D` with
`D.card ≤ t` or `D = Finset.univ`, its error is at most the scaled advantages of two explicit
EUF-CMA forgers (each scaled by `n - D.card`) plus the error left over ideal broadcast. Emulation
holds for the execution-capped `Computational.Profile.execCut` target
`maliciousGMWCircuitFamilyExecCutTarget`.

The authenticated-GMW layer (`authGMWWordProtocolOfEUFCMA`, `authGMWEufCmaErr`, slot ports, and
layer bounds/certificates) lives in `AuthGMWWordOfEUFCMA` and is publicly re-exported here.

## Main definitions and results

* `maliciousGMWCircuitFamilyProtocolOfEUFCMA`, `maliciousGMWCircuitFamilySimOfEUFCMA`: the protocol
  and its simulator, with strict-PPT certificates `maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT`
  and `maliciousGMWCircuitFamilySimOfEUFCMA_isPPT` for fixed `n ≥ 1` and `t`.
* `advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add`,
  `advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma`: concrete pointwise bounds for
  unbounded adversaries and environments (reusing `authGMWEufCmaErr`); the second inserts the
  ideal-broadcast statistical error at `2 * q` whenever `absorbAdversary D A Z κ z` makes at most
  `q` external calls (private coins uncharged), discharging the broadcast simulator's overhead of
  at most two external calls per activation.
* `maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma`,
  `maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma`:
  explicit-simulator witness and emulation into `maliciousGMWCircuitFamilyExecCutTarget` under
  `S.EUFCMA`.
* `execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost`,
  `isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost`,
  `isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost`: real execution cap and strict-PPT
  output laws of the untruncated real and ideal executions, without `S.EUFCMA` or steadiness.

## Model boundary

* The broadcasts of the authenticated layer and of the commitment layer use independent honest keys.
* The synchronous barriers `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort` and `MultiHComNetQ.abort`
  remain, as the suffix `_of_syncBarrier` records.
* Adversaries are `SteadyAdversaryAdmissible` (`#5293`) and environments `HasPolyRequestCost`
  (`#10521`). Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
  equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability DolevStrong
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Protocol, simulator and word port over `fot Bool` -/

/-- Statically routed network port of `maliciousGMWCircuitFamilyProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev maliciousGMWCircuitFamilyOfEUFCMARealNetPort (n : ℕ) [NeZero n] :=
  maliciousGMWCircuitFamilyComposeRealNetPort n (authGMWOfEUFCMARealNetPort n)

section Defs

variable (S : WordSignatureScheme) (n t : ℕ) (wIn wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))

/-- Uniform circuit-family malicious GMW whose only ideal functionality besides the synchronous
network with per-session round-`0` key registration is the local bit OT `fot Bool`. -/
@[expose] def maliciousGMWCircuitFamilyProtocolOfEUFCMA :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) :=
  maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C (authGMWWordProtocolOfEUFCMA S n t)

/-- Adversary against `maliciousGMWCircuitFamilyProtocolOfBCBitOT` simulating both signature-based
broadcasts and forwarding all other network traffic. -/
@[expose] def maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n)
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)) :=
  hybridSim (hetMultiHybridSim
    (authGMWWordSlotSimsOfEUFCMA S n t (gmwCircuitFamilyCap n wIn wOut C)))

/-- Straight-line simulator of `maliciousGMWCircuitFamilyProtocolOfEUFCMA` against
`fsfeCircuitFamily`, fixed before the adversary, corruption set, environment and sampler. -/
@[expose] def maliciousGMWCircuitFamilySimOfEUFCMA :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n) (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)) :=
  compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C)
    (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C)

end Defs

/-! ### Concrete EUF-CMA and statistical bound -/

section Concrete

variable (S : WordSignatureScheme) {n : ℕ} (t : ℕ) {D : Finset (Fin n)}
  (hD : D.card ≤ t ∨ D = Finset.univ) {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  {Q R : Type} (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R)
  (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (κ : ℕ) (z : List Bool)
include hD

omit hD in
private theorem exec_simOfEUFCMA_eq :
    exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C)
          (compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A)) D Z κ z =
      exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z := by
  rw [exec_compSim, absorbAdversary_compSim, exec_compSim, maliciousGMWCircuitFamilySimOfEUFCMA,
    exec_compSim]

/-- Pointwise bound for every `n`, circuit family, unbounded adversary, environment, and
corruption set with `|D| ≤ t` or full corruption `D = Finset.univ`: `authGMWEufCmaErr` (sum of
the success probabilities of two explicit EUF-CMA forgers, each scaled by `n - |D|`) plus the
simulator gap left over ideal broadcast and `fot Bool`. -/
theorem advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add :
    let B := compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z ≤
      authGMWEufCmaErr S t (gmwCircuitFamilyCap n wIn wOut C) D (absorbHybrid D
          (maliciousGMWCircuitFamilyHybrid n wIn wOut C) (absorbAdversary D A Z)) κ z +
        advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
          (fsfeCircuitFamily n wIn wOut C).toProtocol B
          (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) B) D Z κ z := by
  intro B
  refine (advantage_triangle _ (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C) _ _ B _ D
    Z κ z).trans (add_le_add (le_of_eq_of_le ?_ (advantage_authGMWWordProtocolOfEUFCMA_le_eufCma S t
      (gmwCircuitFamilyCap n wIn wOut C) hD _ κ z)) (le_of_eq ?_))
  · rw [advantage, exec_eq_exec_dummy, exec_compSim]
    exact congrArg₂ Game.advantage (congrArg ProbComp.eval (exec_compose_dummy _ _ D _ κ z))
      (eval_exec_compose_hybridSim _ _ _ D _ κ z)
  · rw [advantage, advantage, exec_simOfEUFCMA_eq]

omit hD in
private theorem isQueryBounded_broadcastSim (q)
    (s : (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C κ D).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C κ D).handle q).run s)
      2 := by
  rcases q with p | (u | u)
  · exact (OracleComp.isCostBounded_run_lift_map _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  · exact (OracleComp.isCostBounded_run_lift_map _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  · dsimp only [maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA, hybridSim, hybridSimMachine,
      StateT.run, liftSubNet]
    refine OracleComp.IsCostBounded.interpret ?_
      ((isQueryBounded_authGMWWordSlotSimsOfEUFCMA S t
        (gmwCircuitFamilyCap n wIn wOut C) κ u s).bind fun _ => .pure _ 0)
    rintro (_ | _)
    · exact .query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

omit hD in
private theorem isQueryBounded_absorb_broadcastSim {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary D A Z κ z) q) :
    ProbOracleComp.IsQueryBounded (absorbAdversary D
      (compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A) Z κ z)
      (2 * q) := by
  rw [absorbAdversary_compSim]
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 2) (fun r st => ?_)
        (hq.mul_of_le (c := 2) fun | .inl _ => Nat.zero_le _ | .inr _ => by simp) s)).mono
    (by omega)
  rcases r with pq | nq
  · exact (OracleComp.isCostBounded_run_lift _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  · exact (isQueryBounded_broadcastSim S t C κ nq st).interpret fun
      | .inl _ => .query _
      | .inr _ => .query _

/-- Concrete bound with the statistical error of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` when
`absorbAdversary D A Z κ z` makes at most `q` external calls (private coins uncharged). Each
activation of `maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA` makes at most two external calls, so
the ideal-broadcast statistical error is evaluated at `2 * q`. -/
theorem advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary D A Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z ≤
      authGMWEufCmaErr S t (gmwCircuitFamilyCap n wIn wOut C) D (absorbHybrid D
          (maliciousGMWCircuitFamilyHybrid n wIn wOut C) (absorbAdversary D A Z)) κ z +
        authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
          (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ (2 * q)) :=
  (advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add S t hD C A Z κ z).trans
    (add_le_add_right (advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le n wIn wOut C _ D Z κ
      (2 * q) z (isQueryBounded_absorb_broadcastSim S t C A Z κ z hq)) _)

end Concrete

/-! ### Threshold source profile and uniform emulation -/

/-- Steady adversaries, environments of polynomial request cost over every reply sequence, and
static corruption sets with at most `t` parties or full corruption. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfEUFCMAThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R :=
  (maliciousGMWCircuitFamilySteadyExecCutSource n (authGMWOfEUFCMARealNetPort n) ctl).andTester
    fun _ D _ => D.card ≤ t ∨ D = Finset.univ

section Uniform

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {Q R : Type} {ctl : WordPort Q R}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R}
include hwIn hC

/-- Uniform strict PPT of the protocol, for every signature scheme and fixed `n ≥ 1` and `t`. -/
theorem maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT :
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfEUFCMARealNetPort n)) :=
  maliciousGMWCircuitFamilyComposeProtocol_isPPT n C hwIn hC (authGMWWordProtocolOfEUFCMA_isPPT S n
    t (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC))

private theorem steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA :
    SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n)
      (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) :=
  .hybridSim (sfeFamilyPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (steadyAdversaryAdmissible_hetMultiHybridSim_authGMWWordSlotSimsOfEUFCMA S n t
      (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC))

/-- Uniform strict PPT of the simulator, for every signature scheme and fixed `n ≥ 1` and `t`. -/
theorem maliciousGMWCircuitFamilySimOfEUFCMA_isPPT :
    (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) :=
  (steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t C hwIn
    hC).isPPT_compSim (maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hC)

private theorem absorb_outerHybrid {D : Finset (Fin n)} {Z}
    (hZ : Environment.IsPPT Z (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n))
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) Z) :
    (absorbHybrid D (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z).IsPPT (authGMWPartyPort n)
        (authGMWOfEUFCMARealNetPort n) ∧
      HasPolyRequestCost (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n)
        (absorbHybrid D (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z) := by
  let party := WordPort.computable_partyIndex (n := n) sfeFamilyInputPort
  let unitPort := WordPort.ofDecoder Decoder.unit Decoder.unit
  have hρ := maliciousGMWCircuitFamilyHybrid_isPPT n C hwIn hC
  let ⟨cap, hcap, hreach⟩ := ((hρ.hybridWrap (nq := authGMWOfEUFCMARealNetPort n)).routeCorrupt
    party).replyCapOn_of_cost D Z hcost
  refine ⟨hZ.absorbHybrid_of_reachable party hρ D cap hcap hreach,
    hasPolyRequestCost_link_routeCorrupt D
      (M := fun κ => hybridWrap (maliciousGMWCircuitFamilyHybrid n wIn wOut C κ D))
      (budget := fun p w => (2 * gmwCircuitFamilyCap n wIn wOut C p.secParam + n) *
        (5 * gmwCircuitFamilyCap n wIn wOut C p.secParam + 4 * n + 10) + w.length)
      (by
        have h := (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC).comp
          (encPPTParam_secParam_polyTime n (.fst (encPPTParam n) encBits))
        exact ComputableInPolyTime.polyBounded (by realize_ppt))
      (fun κ q s => by
        refine (isCostBounded_hybridWrap unitPort (authGMWPartyPort n)
          (authGMWOfEUFCMARealNetPort n) _
          (maliciousGMWCircuitFamilyHybrid_isCostBounded n wIn wOut C κ) q s).mono
          (Nat.add_le_add_left ?_ _)
        rcases q with _ | _
        · exact Nat.zero_le _
        · exact le_rfl)
      hcost⟩

variable (ctl) {S t} (eufCma : S.EUFCMA)
include eufCma

/-- Uniform witness under EUF-CMA into `maliciousGMWCircuitFamilyExecCutTarget` (built via
`Computational.Profile.execCut`), with a straight-line simulator fixed before the adversary,
corruption set, environment and sampler. -/
theorem maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma
    (hA : (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) := by
  refine maliciousGMWCircuitFamily_execCut_of_witness n
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    { eligible := ⟨hA.2.isPPT_compSim (maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S n t C hwIn hC),
        trivial⟩
      carry := fun _ _ h => ⟨h.1, trivial⟩
      close := fun D Z hZ => ?_ } fun _ _ h => ⟨h, h.1⟩
  let port := maliciousGMWCircuitFamilyOfEUFCMARealNetPort n
  let B := maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C
  have hZ₁ := hZ.1.absorbAdversary_of_reachable hA.1 D
    ((hA.1.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost D Z hZ.2.1)
  obtain ⟨hE, hEcost⟩ := absorb_outerHybrid n C hwIn hC (D := D) hZ₁
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) port ctl
      hA.2.requestCostBounded D Z hZ.2.1)
  have hbc := close_authGMWWordProtocolOfEUFCMA_of_eufCma n
    (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC) eufCma hZ.2.2 hE hEcost
  have hB : (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl).Eligible ctl (compSim B A) :=
    have h := hA.2.compSim
      (steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t C hwIn hC)
    ⟨⟨h.steady.choose⟩, h⟩
  have hot := (maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier
    n C hwIn hC ctl hB).close D Z ⟨hZ.1, hZ.2.1⟩
  refine (Computational.Close.of_eval_eq fun κ z => ?_).trans (hbc.trans
    ((Computational.Close.of_eval_eq fun κ z => ?_).trans (hot.trans
      (Computational.Close.of_eval_eq fun κ z => ?_))))
  · rw [exec_eq_exec_dummy]
    exact congrArg ProbComp.eval (exec_compose_dummy _ _ D _ κ z)
  · rw [exec_compSim]
    exact (eval_exec_compose_hybridSim _ _ _ D _ κ z).symm
  · rw [exec_simOfEUFCMA_eq]

/-- Uniform strict-PPT emulation under EUF-CMA whose ideal target only admits tests keeping the
untruncated ideal execution within `Computational.ExecCap`. -/
theorem maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol := fun _ hA =>
  ⟨_, maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n C hwIn hC ctl
    eufCma hA⟩

omit eufCma
variable {ctl} (S t) (hA : A.IsPPT (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) ctl)
  (hcost : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) ctl A)
  (D : Finset (Fin n)) {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
include hA hcost

/-- Real execution cap for every signature scheme and corruption set, without `S.EUFCMA`,
`Z.IsPPT`, or steadiness. -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost
    (hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfEUFCMARealNetPort n))
      ctl (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C) A D Z :=
  execCap_sfeFamily_of_cost n (maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t C hwIn hC)
    hA hcost D hZcost

variable (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
  (hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
include hZ hZcost

/-- Strict-PPT output law of the untruncated real execution, without EUF-CMA or steadiness. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C) A D Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t C hwIn hC) hA hcost D hZ hZcost

/-- Strict-PPT output law of the untruncated ideal execution, without EUF-CMA or steadiness. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z) :=
  isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost n C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hC
    (maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S n t C hwIn hC) hA hcost D hZ hZcost

end Uniform

/-! ### Checked witnesses -/

/-- Three parties, threshold one, and circuits of input width `κ`: the dummy adversary is eligible,
the execution-capped emulation holds, and only corruption sets of two parties are excluded. -/
private example (S : WordSignatureScheme) (eufCma : S.EUFCMA) (wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (3 * κ) (3 * wOut κ))
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    let ctl := maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3
    let src := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 ctl
    src.Eligible ctl (dummyAdversary 3 _ _) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl src
        (maliciousGMWCircuitFamilyExecCutTarget 3 (fun κ => κ) wOut C ctl)
        (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 1 (fun κ => κ) wOut C)
        (fsfeCircuitFamily 3 (fun κ => κ) wOut C).toProtocol ∧
      ∀ (D : Finset (Fin 3)) Z, HasPolyRequestCost (sfeFamilyPartyPort 3) ctl Z →
        (src.tester (dummyAdversary 3 _ _) D Z ↔ D ≠ {0, 1} ∧ D ≠ {0, 2} ∧ D ≠ {1, 2}) :=
  ⟨maliciousGMWCircuitFamilySteadySource_eligible_dummy 3 (authGMWOfEUFCMARealNetPort 3),
    maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma 3 C .id' hC _
      eufCma, fun D Z hZ => (and_iff_right hZ).trans (by
      change D.card ≤ 1 ∨ D = Finset.univ ↔ _
      revert D
      decide)⟩

/-- One fully corrupted party: there is no honest key to forge and no pair needs OT, so simulation
is exact for every signature scheme, circuit family, adversary and environment. -/
private example (S : WordSignatureScheme) (t : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ) (1 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ 1) (Unit ⊕ AuthGMWOfEUFCMARealR 1) Q R)
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 1 t wIn wOut C)
      (fsfeCircuitFamily 1 wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S 1 t wIn wOut C) A)
      Finset.univ Z κ z = 0 := by
  refine nonpos_iff_eq_zero.mp ((advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add
    S t (.inr rfl) C A Z κ z).trans (le_of_eq ?_))
  rw [advantage, eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one le_rfl]
  simp [authGMWEufCmaErr, broadcastEufCmaErr]

/-- Echoing one unbounded reply separates call counts from request cost: this two-call environment
violates `HasPolyRequestCost`, so the source rejects it for every corruption set. Independently, two
corruptions out of three exceed the threshold `t = 1`. -/
private example (A) :
    let ctl := WordPort.ofDecoder Decoder.bits Decoder.bits
    let echo : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool)
        (List Bool) := fun _ _ => queryAdv [] >>= fun r => queryAdv (r ++ r) >>= fun _ => pure true
    let src := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 ctl
    (∀ κ z, ProbOracleComp.IsQueryBounded (echo κ z) 2) ∧ (∀ D, ¬ src.tester A D echo) ∧
      ∀ Z, ¬ src.tester A {0, 1} Z := by
  refine ⟨fun κ z => OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_succ 1, fun _ =>
    OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_refl 1, fun _ => .pure _ _⟩⟩,
    fun D ⟨⟨B, _, hB⟩, _⟩ => ?_, fun Z h => absurd h.2 (by
    change ¬(({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ)
    decide)⟩
  have h := OracleComp.IsCostBounded.liftBind_iff.mp (hB 0 [])
  have h := (OracleComp.IsCostBounded.liftBind_iff.mp (h.2 (List.replicate (B (0, [])) true))).1
  change (List.replicate (B (0, [])) true ++ List.replicate (B (0, [])) true).length + 1 ≤ _ at h
  rw [List.length_append, List.length_replicate] at h
  omega

end Cslib.Crypto.Protocols.UC

end
